import EinsteinSmallDiameter.Approx.DiamBulkParts
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux

/-!
# Helpers for `VolumeFamily`: the lower half of `bulk_speed_far`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- pointwise algebra, lower half: `½ ‖v‖² ≤ g_{φ(c)}` for `c` close to `1`. -/
theorem vfa_algebra_lower (δ : ℝ) (hδ : ∀ w η : Existence.Alt 3, IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ v : E7, (1 / 2) * Assembly.formInner w v v ≤ Assembly.formInner (w + η) v v)
    (c : Fin 4 → ℝ) (hc : ∑ F, |c F - 1| * ‖Vs F‖ ≤ δ) :
    IsPositive (stdForm c) ∧ ∀ v : E7, (1 / 2) * ‖v‖ ^ 2 ≤ Assembly.formInner (stdForm c) v v := by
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
  refine ⟨hp, fun v ↦ ?_⟩
  refine le_trans (le_of_eq ?_) (hle v)
  have := Assembly.formInner_frame (ContinuousLinearEquiv.refl ℝ E7) v v
  have h2 : pullAlt (((ContinuousLinearEquiv.refl ℝ E7 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) stdPhi = stdPhi :=
    pullAlt_id stdPhi
  rw [h2] at this
  rw [this]
  simp

/-- Lower speed bound on `{r_min ≥ 2 r_c}` for `c` close to `1`. -/
theorem vfa_speed_lower {I : ConstructionInput} {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K) (δ : ℝ)
    (hδ : ∀ w η : Existence.Alt 3, IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ v : E7, (1 / 2) * Assembly.formInner w v v ≤ Assembly.formInner (w + η) v v)
    (p : BulkCover I.D) (hp : 2 * Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p))
    (hc : ∑ F, |cvec I.P (bulkProj I.D p) F - 1| * ‖Vs F‖ ≤ δ) (v : E7) :
    (1 / 2) * ((atPoint (thetaCover I.D).val p ![v]) ^ 2 + ∑ i : Fin 6, (eC i p ![v]) ^ 2) ≤
      Assembly.formInner (atPoint S.φ (bulkMap I p)) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v)
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v) := by
  obtain ⟨hpos, hle⟩ := vfa_algebra_lower δ hδ _ hc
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
  refine le_trans (le_of_eq ?_) (hle (C v))
  have hco : ∀ a, E7.coord a (C v) = covAlt I p a ![v] := fun a => by
    have : (C v) = cofr I p v := by rw [← hC]; rfl
    rw [this]; exact coord_cofr I p a v
  rw [E7.norm_sq_eq, Fin.sum_univ_succ (n := 6)]
  simp only [hco, covAlt, Fin.cases_zero, Fin.cases_succ]
  simp only [sq]

variable {Is : ℕ → ConstructionInput}

/-- `bulk_speed_far_lower` (statement of `VolumeFamily`): `c = 1/2`. -/
theorem vfa_bulk_speed_far_lower (hI : FamilyScales Is) (Sf : SolFamily Is) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ p : BulkCover (Is (k + Sf.N₀)).D,
      2 * Scales.rc (Is (k + Sf.N₀)).P ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
        (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) →
      ∀ v : E7, (1 / 2 : ℝ) * ((atPoint (thetaCover (Is (k + Sf.N₀)).D).val p ![v]) ^ 2 +
          ∑ i : Fin 6, (eC i p ![v]) ^ 2) ≤
        Assembly.formInner (atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p))
          (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) := by
  obtain ⟨δ, hδ0, hδ⟩ := ShellBoundsDiamAux.exists_formInner_add_two_sided
  obtain ⟨C0, hC0⟩ := cF_near_one hI
  set SV : ℝ := ∑ F, ‖Vs F‖ with hSV
  have hε : Tendsto (fun k ↦ Scales.ε (Is (k + Sf.N₀)).P) atTop (nhds 0) :=
    (fam_scales hI Sf).gs_LT
  have htend := dbf_xlog_tendsto (C0 * SV) hε
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 δ hδ0)
  refine ⟨k₀, fun k hk p hp v ↦ ?_⟩
  refine vfa_speed_lower (Sf.S k) δ (fun w η hw hη => ⟨(hδ w η hw hη).1, fun v => (hδ w η hw hη).2 v |>.1⟩)
    p hp ?_ v
  have hrc : Scales.rc (Is (k + Sf.N₀)).P ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) := by
    have : 0 < Scales.rc (Is (k + Sf.N₀)).P := by
      simp only [Scales.rc]; linarith [(Is (k + Sf.N₀)).P.LT_pos]
    linarith
  have hbd : ∀ F : Fin 4, |cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p) F - 1| ≤
      C0 * Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) :=
    fun F ↦ hC0 (k + Sf.N₀) (famOf F) _ hrc
  calc ∑ F, |cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p) F - 1| * ‖Vs F‖
      ≤ ∑ F, (C0 * Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P)) * ‖Vs F‖ :=
        Finset.sum_le_sum fun F _ ↦ mul_le_mul_of_nonneg_right (hbd F) (norm_nonneg _)
    _ = (C0 * SV) * Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) := by
        rw [← Finset.mul_sum, hSV]; ring
    _ ≤ δ := (hk₀ k hk).le

end Approx
end EinsteinSmallDiameter
