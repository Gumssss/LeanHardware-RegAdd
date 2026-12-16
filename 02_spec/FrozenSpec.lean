import Diagnosis
import SpecIR.Machine
set_option autoImplicit false
namespace RegAdd

-- 事务级仅定义加法。数值语义用自然数取模描述，独立于电路的位向量加法。
def transaction (a b : Word) : Word := BitVec.ofNat 4 (a.toNat + b.toNat)
def next (i : Input) : Word := if i.rst then 0 else transaction i.a i.b

-- 将 Stage 1 的集合语义交给可执行模型，两种观察时刻都要等价。
theorem handoff (q y : Word) (i : Input) (p : Phase) :
    admits frozen ⟨q,i,p⟩ y = true ↔ y = (match p with
      | .before => q
      | .after => next i) := by
  rcases i with ⟨r,a,b⟩
  cases p <;> cases r <;> simp [admits, predicted, sum, frozen, next, transaction]

-- none 仅用于首沿前。SpecIR 的每一行先输出当前 C，再执行 step。
abbrev State := Option Word
def render (q : State) : List (String × SpecIR.Val) :=
  [("C", match q with | none => .x 4 | some v => .bits 4 v.toNat)]

-- 用SpecIR把spec封装成一个设计，方便后续证明。
def spec : SpecIR.Design State Input where
  name := "reg_add"
  renderIn := fun i => [("rst", .bits 1 i.rst.toNat), ("A", .bits 4 i.a.toNat),
                         ("B", .bits 4 i.b.toNat)]
  machine := { init := none, step := fun _ i => some (next i), out := fun q _ => render q }

theorem reset_wins (a b : Word) : next ⟨true,a,b⟩ = 0 := rfl
theorem add_mod (a b : Word) : (next ⟨false,a,b⟩).toNat = (a.toNat + b.toNat) % 16 := by
  simp [next, transaction, BitVec.toNat_ofNat]
theorem wrap_example : next ⟨false,15,1⟩ = 0 := by decide +kernel

-- 一笔事务对应一个非复位沿。投影仅略去复位事件，保留结果的顺序和个数。
def transactions (xs : List Input) : List Word :=
  (xs.filter (fun i => !i.rst)).map (fun i => transaction i.a i.b)
def completed (result : Input → Word) : List Input → List Word
  | [] => []
  | i :: xs => if i.rst then completed result xs else result i :: completed result xs

theorem cycle_to_transaction (xs : List Input) : completed next xs = transactions xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold transactions at ih ⊢
    cases h : i.rst <;> simp [completed, next, h, ih]

#print axioms reset_wins
#print axioms add_mod
#print axioms handoff
#print axioms cycle_to_transaction
end RegAdd
