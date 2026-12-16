import LeanRTL.Core.Symbolic
-- Generated deterministically from RTLIL; no original JSON is embedded.
import LeanRTL.Core.Compiler
import LeanRTL.Core.Semantics
import LeanRTL.Core.Check
import LeanRTL.Core.Coverage

open LeanRTL
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace V2LeanImported



def core : Module := {
  name := "reg_add"
  inputs := [{ name := "clk", width := 1 },
    { name := "rst", width := 1 },
    { name := "A", width := 4 },
    { name := "B", width := 4 }]
  wires := [{ name := "w0", width := 4, expr := (.add (.var "A" 4) (.var "B" 4)) },
    { name := "w1", width := 4, expr := (.mux (.var "rst" 1) (.const (BitVec.ofNat 4 0)) (.var "w0" 4)) }]
  outputs := [{ name := "C", width := 4, expr := (.var "r0" 4) }]
  portOrder := ["clk", "rst", "A", "B", "C"]
  portLayouts := []
  regs := [{ name := "r0", width := 4, next := (.var "w1" 4), init := BitVec.ofNat 4 0, emitInit := false, negedge := false }]
  latches := []
  clock := some "clk"
}

def transitionOutputs : List OutPort := [{ name := "v2lean_state_0_CLK", width := 1, expr := (.var "clk" 1) },
    { name := "v2lean_state_0_D", width := 4, expr := (.var "w1" 4) }]


def lintBase : List (String × Nat) := [("r0", 4), ("B", 4), ("A", 4), ("rst", 1), ("clk", 1)]
def lintFull : List (String × Nat) := [("w1", 4), ("w0", 4), ("r0", 4), ("B", 4), ("A", 4), ("rst", 1), ("clk", 1)]
def lintNames : List String := ["w1", "w0", "r0", "B", "A", "rst", "clk"]
theorem lintBase_eq : core.baseNameWidths = lintBase := by rfl
theorem lintFull_eq : core.allNameWidths = lintFull := by rfl
theorem lintNames_eq : lintFull.map (·.1) = lintNames := by rfl
theorem core_checks : core.checkErrors = [] := by
  simp only [Module.checkErrors, lintBase_eq, lintFull_eq, lintNames_eq]
  decide +kernel
def widthBase : List (String × Nat) := [("r0", 4), ("B", 4), ("A", 4), ("rst", 1), ("clk", 1)]
def widthFull : List (String × Nat) := [("w1", 4), ("w0", 4), ("r0", 4), ("B", 4), ("A", 4), ("rst", 1), ("clk", 1)]
theorem widthBase_eq : CheckWidth.setupWidths core = widthBase := by rfl
theorem widthFull_eq : CheckWidth.fullWidths core = widthFull := by rfl
theorem core_width : core.wellWidthedb = true := by
  simp only [Module.wellWidthedb, widthBase_eq, widthFull_eq]
  decide +kernel

example : core.semanticCoverage = .perRegister [.unconstrainedInit] := by decide +kernel
--Leanrtl封装成一个模型-------------------------
def impl : LeanRTL.Symbolic.Module := { core := core, choices := [] }
theorem imported_valid : impl.valid = true := by
  simp only [LeanRTL.Symbolic.Module.valid, impl, core_width, core_checks, List.isEmpty_nil, Bool.true_and]
  decide +kernel
end V2LeanImported
