import FrozenSpec
import Imported
import FrozenRefinement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace RegAdd
open FrozenRefinement
abbrev Registers := LeanRTL.Symbolic.Values
def rtl := FrozenRefinement.cycle spec V2LeanImported.impl
def readC (r : Registers) : Word := BitVec.ofNat 4 (LeanRTL.Env.ofList r "r0")

-- Φ：首沿前没有约束。出现第一个上升沿后，抽象 C 必须等于实际 r0。
def related (q : State) (r : Registers) : Prop :=
  match q with
  | none => True
  | some c => c = readC r

theorem interface_checked : V2LeanImported.impl.cycleValid = true ∧
    V2LeanImported.core.clock = some "clk" ∧
    V2LeanImported.core.regs.map (·.negedge) = [false] ∧
    V2LeanImported.core.inputs.map (fun p => (p.name,p.width)) =
      [("clk",1),("rst",1),("A",4),("B",4)] := by decide +kernel

theorem port_law (r : Registers) (i : Input) (o : Oracle) :
    rtl.out r i o = [("C", SpecIR.Val.bits 4 (readC r).toNat)] := by
  rfl
--证明硬件计算符合规格------------------------------
theorem register_law (r : Registers) (i : Input) (o : Oracle) :
    readC (rtl.step r i o) = next i := by
  rcases i with ⟨rst,a,b⟩
  cases rst
  -- rst=0 时，逐层展开导入的 w0、w1、寄存器写入和寄存器读取。
  · let w0 := BitVec.ofNat 4 a.toNat + BitVec.ofNat 4 b.toNat
    let w1 := BitVec.ofNat 4 w0.toNat
    change BitVec.ofNat 4 (BitVec.ofNat 4 w1.toNat).toNat
        = BitVec.ofNat 4 (a.toNat + b.toNat)
    apply BitVec.eq_of_toNat_eq
    simp [w1, w0, BitVec.toNat_add]
  -- rst=1 时，多路选择器选常量 0。
  · rfl

-- INIT 不假设上电为零；STEP 用实际导入电路证明保持；OBSERVE 检查端口名、位宽和值。
theorem init_relation (o : Oracle) : related spec.machine.init (rtl.initial o) := by
  exact True.intro

theorem step_relation (q : State) (r : Registers) (i : Input) (o : Oracle)
    (_h : related q r) : related (spec.machine.step q i) (rtl.step r i o) := by
  exact (register_law r i o).symm

theorem observe_relation (q : State) (r : Registers) (i : Input) (o : Oracle)
    (h : related q r) : OutputsRefine (spec.machine.out q i) (rtl.out r i o) := by
  rw [port_law]
  cases q with
  | none => exact .cons ⟨rfl, rfl⟩ .nil
  | some c =>
    change c = readC r at h
    subst c
    exact .cons ⟨rfl, rfl, rfl⟩ .nil

def certificate : Certificate spec rtl where
  timebase := rfl
  relation := related
  init := init_relation
  step := step_relation
  observe := observe_relation

-- 框架对输入列表归纳，覆盖任意初值、任意选择、任意有限长度。
theorem rtl_to_cycle : Refines spec (cycle spec V2LeanImported.impl) :=
  certificate.refines

-- 显式观察每个沿后的物理 C，包含输入列表最后一拍的写回。
theorem after_edge (r : Registers) (i : Input) (o : Oracle) (probe : Input) (o' : Oracle) :
    rtl.out (rtl.step r i o) probe o' = [("C", SpecIR.Val.bits 4 (next i).toNat)] := by
  rw [port_law, register_law]

-- 从导入电路读出每笔实际结果。复位仍然改变状态，但不计为加法。
def rtlResults (r : Registers) (choices : Nat → Oracle) (n : Nat) : List Input → List Word
  | [] => []
  | i :: xs =>
    let r' := rtl.step r i (choices n)
    let rest := rtlResults r' choices (n+1) xs
    if i.rst then rest else readC r' :: rest

theorem rtl_to_transaction (r : Registers) (choices : Nat → Oracle) (n : Nat)
    (xs : List Input) : rtlResults r choices n xs = transactions xs := by
  rw [← cycle_to_transaction]
  induction xs generalizing r n with
  | nil => rfl
  | cons i xs ih => simp only [rtlResults, completed, register_law, ih]

#print axioms interface_checked
#print axioms port_law
#print axioms register_law
#print axioms rtl_to_cycle
#print axioms after_edge
#print axioms rtl_to_transaction
end RegAdd
