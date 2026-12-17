import EinsteinSmallDiameter.Existence.SolvInstOpsAux5

/-!
# Helpers (6): Leibniz antisymmetry `ι_Z a ∧ b = - ι_Z b ∧ a` for `4`-forms on a `7`-dimensional space
-/

open scoped Manifold ContDiff
open TauCeti

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpF

section Gen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem alt_vanish_gen [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 7) {n : ℕ} (hn : 7 < n)
    (f : E [⋀^Fin n]→L[ℝ] ℝ) (v : Fin n → E) : f v = 0 := by
  apply AlternatingMap.map_linearDependent (f := f.toAlternatingMap)
  intro h
  have := h.fintype_card_le_finrank
  rw [hE] at this
  simp at this
  omega

theorem leib_gen [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 7) {k l : ℕ}
    (hkl : 7 < k + 1 + (l + 1))
    (a : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (b : E [⋀^Fin (l + 1)]→L[ℝ] ℝ) (Z : E) (w : Fin (k + 1 + l) → E) :
    ContinuousAlternatingMap.wedge (a.curryLeft Z) b (w ∘ Fin.cast (show k + (l + 1) = k + 1 + l by omega)) +
      (-1 : ℝ) ^ (k + 1) • ContinuousAlternatingMap.wedge a (b.curryLeft Z) w = 0 := by
  have h := ContinuousAlternatingMap.curryLeft_pairedWedge (ContinuousLinearMap.mul ℝ ℝ) a b Z w
  have h0 : (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a b).curryLeft Z w = 0 := by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
    exact alt_vanish_gen hE hkl _ _
  rw [h0] at h
  exact h.symm

theorem antisym_gen [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 7) {k l : ℕ}
    (hkl : 7 < k + 1 + (l + 1))
    (a : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (b : E [⋀^Fin (l + 1)]→L[ℝ] ℝ) (Z : E) (w : Fin (k + 1 + l) → E) :
    ContinuousAlternatingMap.wedge (a.curryLeft Z) b (w ∘ Fin.cast (show k + (l + 1) = k + 1 + l by omega)) +
      ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ ((k + 1) * l)) •
        ContinuousAlternatingMap.wedge (b.curryLeft Z) a (w ∘ Fin.cast (Nat.add_comm l (k + 1))) = 0 := by
  have h := leib_gen hE hkl a b Z w
  have hc := ContinuousAlternatingMap.wedge_comm a (b.curryLeft Z) w
  rw [hc, smul_smul] at h
  exact h

end Gen

end GrpF
end Existence
end EinsteinSmallDiameter
