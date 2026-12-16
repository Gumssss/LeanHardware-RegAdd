import LeanSpec
set_option autoImplicit false
namespace RegAdd
open LeanSpec

abbrev Word := BitVec 4
structure Input where
  rst : Bool
  a : Word
  b : Word
  deriving Repr, DecidableEq

-- 先在 4 位范围内比较可观察行为。before 表示上升沿前，after 表示更新后。
inductive Phase | before | after deriving Repr, DecidableEq
structure Context where
  old : Word
  i : Input
  phase : Phase
  deriving Repr, DecidableEq

structure Reading where
  registered : Bool := true
  saturate : Bool := false
  clearOnReset : Option Bool := none
  deriving Repr

def sum (c : Reading) (i : Input) : Word :=
  let n := i.a.toNat + i.b.toNat
  if c.saturate && n > 15 then 15 else BitVec.ofNat 4 n

-- none 代表该点暂未规定，允许所有 4 位观测。
def predicted (c : Reading) (x : Context) : Option Word :=
  if c.registered && x.phase == .before then some x.old
  else if x.i.rst then c.clearOnReset.map (fun clear => if clear then 0 else x.old)
  else some (sum c x.i)

def admits (c : Reading) (x : Context) (y : Word) : Bool :=
  match predicted c x with
  | none => true
  | some v => decide (y = v)

def draft : Reading := {}
def combinational : Reading := { registered := false }
def saturated : Reading := { saturate := true }
def frozen : Reading := { clearOnReset := some true }
def timing : Context := ⟨0, ⟨false,3,5⟩, .before⟩
def overflow : Context := ⟨8, ⟨false,15,1⟩, .after⟩
def resetCase : Context := ⟨7, ⟨true,3,5⟩, .after⟩
def probes := [timing, overflow, resetCase]
def observations := (List.range 16).map (BitVec.ofNat 4)

theorem timing_witness : queryDifference (admits draft) (admits combinational)
    observations probes (fun _ => true) = some timing := by decide +kernel
theorem overflow_witness : queryDifference (admits draft) (admits saturated)
    observations probes (fun _ => true) = some overflow := by decide +kernel
theorem reset_hole : queryFreedom (admits draft) observations probes
    (fun _ => true) = some resetCase := by decide +kernel
theorem decided_probes : determinedEverywhere (admits frozen) observations probes
    (fun _ => true) = true := by decide +kernel

def allowed (c : Reading) (x : Context) :=
  (admitSet (admits c) observations x).map BitVec.toNat

#eval ("before 3+5, registered / combinational", allowed draft timing, allowed combinational timing)
#eval ("after 15+1, wrap / saturate", allowed draft overflow, allowed saturated overflow)
#eval ("reset, open / frozen", allowed draft resetCase, allowed frozen resetCase)
end RegAdd
