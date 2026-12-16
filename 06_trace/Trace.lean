import Alignment
open RegAdd
-- 选择一个允许的上电实例 r0=9；第一拍前的数值不参与相等检查。
def chosen : FrozenRefinement.Oracle := fun _ => 9
def value (row : FrozenRefinement.Outputs) : String :=
  match row with
  | [("C", .bits 4 v)] => toString v
  | [("C", .x 4)] => "x"
  | _ => "INVALID"

def main : IO Unit := do
  let lines ← IO.FS.lines "06_trace/inputs.txt"
  let mut q := spec.machine.init
  let mut r := rtl.initial chosen
  for line in lines do
    let [reset, a, b] := (line.splitOn " ").map String.toNat!
      | throw (IO.userError "expected rst A B")
    let i : Input := ⟨reset == 1, BitVec.ofNat 4 a, BitVec.ofNat 4 b⟩
    let q' := spec.machine.step q i
    let r' := rtl.step r i chosen
    IO.println (String.intercalate "," [
      value (spec.machine.out q i), value (rtl.out r i chosen),
      value (spec.machine.out q' i), value (rtl.out r' i chosen)])
    q := q'
    r := r'
