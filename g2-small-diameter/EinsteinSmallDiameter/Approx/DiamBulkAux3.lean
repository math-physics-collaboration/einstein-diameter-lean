import EinsteinSmallDiameter.Approx.DiamPartsAux6
import EinsteinSmallDiameter.Approx.BulkTorsionTheta
import EinsteinSmallDiameter.Approx.BulkTorsionCoframe
import EinsteinSmallDiameter.Approx.BulkTorsion

/-!
# Helpers for the bulk speed bound `bulk_speed_far`

* `dbf_algebra`: if `Σ_F |c_F − 1|‖V_F‖ ≤ δ` then `φ(c) = stdForm c` is positive and `g_{φ(c)} ≤ 4 g_std`;
* `dbf_speed`: on `{r_min ≥ 2r_c}`, where `φ_app = φ_add` (`ApproxSolution.bulk_eq`), `g_app(d bulkMap v) ≤ 4(θ̃(v)² + Σ eⁱ(v)²)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- pointwise algebra: `g_{φ(c)} ≤ 4 g_std` on `u ↦ ‖cofr u‖²` for `c` close to `1`. -/
theorem dbf_algebra (δ : ℝ) (hδ : ∀ w η : Existence.Alt 3, IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ v : E7, Assembly.formInner (w + η) v v ≤ 2 ^ 2 * Assembly.formInner w v v)
    (c : Fin 4 → ℝ) (hc : ∑ F, |c F - 1| * ‖Vs F‖ ≤ δ) :
    IsPositive (stdForm c) ∧ ∀ v : E7, Assembly.formInner (stdForm c) v v ≤ 2 ^ 2 * ‖v‖ ^ 2 := by
  set η : Existence.Alt 3 := ∑ F, (c F - 1) • Vs F with hη
  have hnorm : formNorm stdPhi η ≤ δ := by
    have h1 := formNorm_eq (k := 3) (ContinuousLinearEquiv.refl ℝ E7) η
    have h2 : pullAlt (((ContinuousLinearEquiv.refl ℝ E7 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) stdPhi = stdPhi :=
      pullAlt_id stdPhi
    rw [h2] at h1
    rw [h1]
    have h3 : pullAlt ((((ContinuousLinearEquiv.refl ℝ E7).symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7) η = η :=
      pullAlt_id η
    rw [h3]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun F _ ↦ ?_) hc
    rw [norm_smul, Real.norm_eq_abs]
  obtain ⟨hp, hle⟩ := hδ stdPhi η Assembly.isPositive_stdPhi hnorm
  have hsf : stdForm c = stdPhi + η := rfl
  rw [hsf]
  refine ⟨hp, fun v ↦ (hle v).trans ?_⟩
  have := Assembly.formInner_frame (ContinuousLinearEquiv.refl ℝ E7) v v
  have h2 : pullAlt (((ContinuousLinearEquiv.refl ℝ E7 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) stdPhi = stdPhi :=
    pullAlt_id stdPhi
  rw [h2] at this
  rw [this]
  simp

/-- Speed bound on `{r_min ≥ 2 r_c}` for `c` close to `1`. -/
theorem dbf_speed {I : ConstructionInput} {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K) (δ : ℝ)
    (hδ : ∀ w η : Existence.Alt 3, IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ v : E7, Assembly.formInner (w + η) v v ≤ 2 ^ 2 * Assembly.formInner w v v)
    (p : BulkCover I.D) (hp : 2 * Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p))
    (hc : ∑ F, |cvec I.P (bulkProj I.D p) F - 1| * ‖Vs F‖ ≤ δ) (v : E7) :
    Assembly.formInner (atPoint S.φ (bulkMap I p)) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v)
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v) ≤
      4 * ((atPoint (thetaCover I.D).val p ![v]) ^ 2 + ∑ i : Fin 6, (eC i p ![v]) ^ 2) := by
  obtain ⟨hpos, hle⟩ := dbf_algebra δ hδ _ hc
  have hdl := (bulkMap_localDiffeo I) p
  let B : E7 ≃L[ℝ] E7 := hdl.mfderivToContinuousLinearEquiv (by simp)
  have hB : ∀ u, B u = mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p u := fun u => rfl
  have hpb : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) p =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint S.φ (bulkMap I p)) := by
    ext w
    have := TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₇) (bulkMap I) S.φ p w
    refine this.trans ?_
    rfl
  have hbe : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) p = atPoint (phiAdd I) p := S.bulk_eq p hp
  obtain ⟨C, hC⟩ := bt_cofr_iso I p
  have hφ : atPoint (phiAdd I) p = pullAlt (C : E7 →L[ℝ] E7) (stdForm (cvec I.P (bulkProj I.D p))) := by
    rw [bt_phiAdd_std, hC]
  have hpos0 : IsPositive (atPoint S.φ (bulkMap I p)) := S.positive _
  have e1 : Assembly.formInner (atPoint S.φ (bulkMap I p)) (B v) (B v) =
      Assembly.formInner (pullAlt (B : E7 →L[ℝ] E7) (atPoint S.φ (bulkMap I p))) v v :=
    (Assembly.formInner_pullAlt hpos0 B v v).symm
  rw [← hB v, e1, ← hpb, hbe, hφ, Assembly.formInner_pullAlt hpos C v v]
  refine (hle (C v)).trans ?_
  have hco : ∀ a, E7.coord a (C v) = covAlt I p a ![v] := fun a => by
    have : (C v) = cofr I p v := by rw [← hC]; rfl
    rw [this]; exact coord_cofr I p a v
  rw [E7.norm_sq_eq, Fin.sum_univ_succ]
  simp only [hco, covAlt, Fin.cases_zero, Fin.cases_succ]
  refine le_of_eq ?_
  simp only [sq]
  ring

end Approx
end EinsteinSmallDiameter
