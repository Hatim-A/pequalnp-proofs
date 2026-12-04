import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141796

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [7, 8]⟩], 9⟩

lemma witness_fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141796

open PEqualNP.Outside.L_meta_141796 in
theorem PEqualNP.Outside.L_meta_141796 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281449206972410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨witness, witness_fan, by decide, ?_⟩
  decide +kernel
