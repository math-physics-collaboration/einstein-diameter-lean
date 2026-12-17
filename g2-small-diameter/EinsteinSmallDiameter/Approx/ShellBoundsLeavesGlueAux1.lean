import EinsteinSmallDiameter.Approx.SolutionParts
import EinsteinSmallDiameter.Approx.ShellSplitAux2

/-!
# Helpers for `ShellBoundsLeavesGlue`: when two cover points have the same image in `M`
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable (I : ConstructionInput)

theorem sblga_bulkMap_eq {p p' : BulkCover I.D} (h : bulkMap I p = bulkMap I p') :
    ∃ g : Pihat, g • p = p' := by
  have h1 : (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D)) p) =
      Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D)) p' :=
    (OpenPartialHomeomorph.glueInl_inj (e := I.glueMap.toOpenPartialHomeomorph)).1 h
  obtain ⟨g, hg⟩ := Quotient.exact h1
  exact ⟨g⁻¹, by rw [inv_smul_eq_iff]; exact hg.symm⟩

theorem sblga_coreMap_eq {F F' : Fam} {q q' : CoreCover I.P I.AH} (h : coreMap I F q = coreMap I F' q') :
    F = F' ∧ ∃ g : coreGroup, g • q = q' := by
  have h1 : I.famCore F (Quotient.mk _ q) = I.famCore F' (Quotient.mk _ q') :=
    (OpenPartialHomeomorph.glueInr_inj (e := I.glueMap.toOpenPartialHomeomorph)).1 h
  have hF : F = F' := by
    cases F <;> cases F' <;> first | rfl | (exfalso; simp [ConstructionInput.famCore] at h1)
  subst hF
  have h2 : (Quotient.mk (MulAction.orbitRel coreGroup (CoreCover I.P I.AH)) q) =
      Quotient.mk (MulAction.orbitRel coreGroup (CoreCover I.P I.AH)) q' := by
    cases F <;> simpa [ConstructionInput.famCore] using h1
  refine ⟨rfl, ?_⟩
  obtain ⟨g, hg⟩ := Quotient.exact h2
  exact ⟨g⁻¹, by rw [inv_smul_eq_iff]; exact hg.symm⟩

theorem sblga_coreMap_eq_bulkMap {F : Fam} {q : CoreCover I.P I.AH} {p : BulkCover I.D}
    (h : coreMap I F q = bulkMap I p) :
    I.P.R < I.P.gs * I.AH.r q.1.2 ∧ I.N.ν F q = Quotient.mk _ p := by
  obtain ⟨hs, he⟩ := (OpenPartialHomeomorph.glueInr_eq_glueInl_iff (e := I.glueMap.toOpenPartialHomeomorph)).1 h
  have hs' : I.P.R < I.P.gs * I.AH.r q.1.2 := by
    have : I.P.R < I.rCU (I.famCore F (Quotient.mk _ q)) := hs
    rwa [I.rCU_famCore] at this
  refine ⟨hs', ?_⟩
  have : I.glueFun (I.famCore F (Quotient.mk _ q)) = Quotient.mk _ p := he
  rwa [I.glueFun_famCore] at this

end Approx
end EinsteinSmallDiameter
