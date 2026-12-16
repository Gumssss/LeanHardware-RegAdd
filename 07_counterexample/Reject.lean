import FrozenSpec
import Imported
import FrozenRefinement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace RegAdd
open FrozenRefinement
-- 在独立的 LEAN_PATH 下，Imported 来自 wrong.v 的 Yosys 导入。
def wrong := cycle spec V2LeanImported.impl
def witness : List Input := [⟨true,0,0⟩, ⟨false,3,5⟩, ⟨false,0,0⟩]
def zero : Oracle := fun _ => 0
def badTrace := wrong.traceFrom (wrong.initial zero) (fun _ => zero) 0 witness
def wanted := specTrace spec spec.machine.init witness
#eval wanted
#eval badTrace

theorem violates : ¬ Refines spec (cycle spec V2LeanImported.impl) := by
  intro h
  have trace := h.2 zero (fun _ => zero) witness
  change All₂ OutputsRefine
    [[("C",.x 4)], [("C",.bits 4 0)], [("C",.bits 4 8)]]
    [[("C",.bits 4 0)], [("C",.bits 4 0)], [("C",.bits 4 14)]] at trace
  have row := (all₂_cons.mp (all₂_cons.mp (all₂_cons.mp trace).2).2).1
  have equal : (8 : Nat) = 14 := (all₂_cons.mp row).1.2.2
  contradiction

#print axioms violates
end RegAdd
