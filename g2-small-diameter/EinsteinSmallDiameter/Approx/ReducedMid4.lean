import EinsteinSmallDiameter.Approx.ReducedMid1
import EinsteinSmallDiameter.Approx.ReducedMid2
import EinsteinSmallDiameter.Approx.ReducedMid3
import EinsteinSmallDiameter.Approx.ReducedFarF

/-!
# `kd_mid`, part 4: smoothness of `k_a`, the pointwise differential in the coframe

`rmid_kForm_smooth`: `k_a` is a smooth rough form on the bulk cover.
`rmid_dkappa_pt`: at `x = bulkMap p`, `2R ≤ r_min ≤ L_T/4`, writing `Θ = d(bulkMap^*κ_a)_p = dt ∧ k_a + t d k_a`
(`t = 1 − cutoff`), `|dκ_a|_{φ_app}(x) = ‖Θ ∘ (L⁻¹A'⁻¹)‖`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion RminLip

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `k_a` is a smooth rough form on the bulk cover. -/
theorem rmid_kForm_smooth (I : ConstructionInput) (a : Fin 7) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (fun q : BulkCover I.D => kForm I a q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3) := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by fin_cases a <;> simp
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e : (fun q : BulkCover I.D => kForm I 0 q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3) =
        kTh I.D 0 5 := funext fun q => (bt_kTh_ev I 0 5 q).symm
    rw [e]; exact kTh_smooth _ _ _
  · have e : (fun q : BulkCover I.D => kForm I 1 q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3) =
        kTh I.D 1 3 := funext fun q => (bt_kTh_ev I 1 3 q).symm
    rw [e]; exact kTh_smooth _ _ _
  · have e : (fun q : BulkCover I.D => kForm I 2 q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3) =
        kTh I.D 2 4 := funext fun q => (bt_kTh_ev I 2 4 q).symm
    rw [e]; exact kTh_smooth _ _ _
  · have e : (fun q : BulkCover I.D => kForm I 3 q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3) =
        kE I.D 0 1 2 := funext fun q => (bt_kE_ev I 0 1 2 q).symm
    rw [e]; exact kE_smooth _ _ _ _
  · have e : (fun q : BulkCover I.D => kForm I 4 q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3) =
        kE I.D 0 3 4 := funext fun q => (bt_kE_ev I 0 3 4 q).symm
    rw [e]; exact kE_smooth _ _ _ _
  · have e : (fun q : BulkCover I.D => kForm I 5 q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3) =
        kE I.D 2 3 5 := funext fun q => (bt_kE_ev I 2 3 5 q).symm
    rw [e]; exact kE_smooth _ _ _ _
  · have e : (fun q : BulkCover I.D => kForm I 6 q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3) =
        kE I.D 1 4 5 := funext fun q => (bt_kE_ev I 1 4 5 q).symm
    rw [e]; exact kE_smooth _ _ _ _

/-- The differential of the function `t = 1 − cutoff(r_min/2R)` as a one-form on vectors:
`dt(u) = −s(cofr u)` where `d cutoff = s ∘ cofr`. -/
theorem rmid_dt_apply (I : ConstructionInput) (p : BulkCover I.D)
    (hmd : MDifferentiableAt 𝓘₇ 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) /
      (2 * I.P.R))) p)
    (s : E7 →L[ℝ] ℝ)
    (hs : (mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) /
        (2 * I.P.R))) p : E7 →L[ℝ] ℝ) = s.comp (cofr I p)) (u : E7) :
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (fun q : BulkCover I.D =>
      1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R)))) p ![u] = -(s (cofr I p u)) := by
  refine Eq.trans (TauCeti.mextDeriv_ofFunction_apply (I := 𝓘₇) (fun q : BulkCover I.D =>
    1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))) p u) ?_
  have h1 := (hasMFDerivAt_const (I := 𝓘₇) (I' := 𝓘(ℝ, ℝ)) (c := (1 : ℝ)) (p : BulkCover I.D)).sub hmd.hasMFDerivAt
  have h2 : (fun q : BulkCover I.D => 1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))) =
      (fun _ => (1 : ℝ)) - fun q : BulkCover I.D => cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R)) := rfl
  rw [h2, h1.mfderiv, hs]
  show (0 : ℝ) - s (cofr I p u) = -(s (cofr I p u))
  ring

end Approx
end EinsteinSmallDiameter
