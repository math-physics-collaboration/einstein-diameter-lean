import EinsteinSmallDiameter.Existence.PackageSplit2Aux
import EinsteinSmallDiameter.Existence.HolderBall
import EinsteinSmallDiameter.Existence.WeightedNorm
import EinsteinSmallDiameter.Existence.WeakExtDeriv
import EinsteinSmallDiameter.Existence.SpacesWeighted

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric

/-!
# More helpers of `PackageSplit2.lean`

`C^{0,α} ≤ 2 C^{1,α}` on the unit ball, the norm of `d` in the weighted Hölder norms
(`ps2_wnorm_mextDeriv_le`), and the pointwise bound of `formNorm` by the weighted norm.
-/

namespace EinsteinSmallDiameter
namespace Existence

open Models Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem ps2_holder_dform (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ≥0) (B : Set E7) (s : E7 → Alt k),
    holderENormOn 0 α B (extDeriv s) ≤ ENNReal.ofReal C * holderENormOn 1 α B s := by
  set L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E7 ℝ with hLdef
  have hC : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨(k : ℝ) + 1, hC, fun α B s => ?_⟩
  have hL : ∀ p, extDeriv s p = L (fderiv ℝ s p) := fun p =>
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply _).symm
  have hpt : ∀ a : E7 →L[ℝ] Alt k, ‖L a‖ₑ ≤ ENNReal.ofReal ((k : ℝ) + 1) * ‖a‖ₑ := by
    intro a
    have h := ContinuousAlternatingMap.norm_alternatizeUncurryFin_le a
    rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply] at h
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal h
  rw [holderENormOn_zero_eq, holderENormOn_one_eq]
  have h1 : (⨆ x ∈ B, ‖extDeriv s x‖ₑ) ≤ ENNReal.ofReal ((k : ℝ) + 1) * ⨆ x ∈ B, ‖fderiv ℝ s x‖ₑ := by
    rw [ENNReal.mul_iSup]
    refine iSup₂_le fun x hx => ?_
    refine le_trans ?_ (le_iSup (fun x => ENNReal.ofReal ((k : ℝ) + 1) * ⨆ (_ : x ∈ B), ‖fderiv ℝ s x‖ₑ) x)
    rw [ENNReal.mul_iSup]
    refine le_trans ?_ (le_iSup (fun _ : x ∈ B => ENNReal.ofReal ((k : ℝ) + 1) * ‖fderiv ℝ s x‖ₑ) hx)
    rw [hL]; exact hpt _
  have h2 : eHolderNorm α (B.domRestrict (extDeriv s)) ≤
      ENNReal.ofReal ((k : ℝ) + 1) * eHolderNorm α (B.domRestrict (fderiv ℝ s)) := by
    refine eHolderNorm_le_of_edist_le fun x y => ?_
    have hx : edist (B.domRestrict (extDeriv s) x) (B.domRestrict (extDeriv s) y) ≤
        ENNReal.ofReal ((k : ℝ) + 1) * edist (B.domRestrict (fderiv ℝ s) x) (B.domRestrict (fderiv ℝ s) y) := by
      simp only [Set.domRestrict, hL, edist_eq_enorm_sub, ← map_sub]
      exact hpt _
    refine hx.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right (edist_le_eHolderNorm_mul α _ x y) _
  calc _ ≤ ENNReal.ofReal ((k : ℝ) + 1) * (⨆ x ∈ B, ‖fderiv ℝ s x‖ₑ) +
        ENNReal.ofReal ((k : ℝ) + 1) * eHolderNorm α (B.domRestrict (fderiv ℝ s)) := add_le_add h1 h2
    _ = ENNReal.ofReal ((k : ℝ) + 1) * ((⨆ x ∈ B, ‖fderiv ℝ s x‖ₑ) +
        eHolderNorm α (B.domRestrict (fderiv ℝ s))) := (mul_add _ _ _).symm
    _ ≤ _ := mul_le_mul' le_rfl (by rw [add_assoc]; exact le_add_self)

theorem ps2_holder_zero_le_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    (hα : α ≤ 1) {c₀ : ℝ} (hc₀ : c₀ ≤ 1) (f : E7 → F) (hf : DifferentiableOn ℝ f (ball 0 c₀)) :
    holderENormOn 0 α (ball 0 c₀) f ≤ 2 * holderENormOn 1 α (ball 0 c₀) f := by
  rw [holderENormOn_zero_eq, holderENormOn_one_eq]
  have h := eHolderNorm_le_two_mul_sup_fderiv hα hc₀ hf
  calc (⨆ x ∈ ball (0 : E7) c₀, ‖f x‖ₑ) + eHolderNorm α ((ball (0 : E7) c₀).domRestrict f)
      ≤ (⨆ x ∈ ball (0 : E7) c₀, ‖f x‖ₑ) + 2 * ⨆ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ f x‖ₑ := by gcongr
    _ ≤ 2 * ((⨆ x ∈ ball (0 : E7) c₀, ‖f x‖ₑ) + (⨆ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ f x‖ₑ) +
        eHolderNorm α ((ball (0 : E7) c₀).domRestrict (fderiv ℝ f))) := by
        rw [mul_add, mul_add]
        have : (⨆ x ∈ ball (0 : E7) c₀, ‖f x‖ₑ) ≤ 2 * ⨆ x ∈ ball (0 : E7) c₀, ‖f x‖ₑ := by
          exact le_mul_of_one_le_left bot_le (by norm_num)
        refine (add_le_add this le_rfl).trans ?_
        rw [← mul_add]
        exact le_self_add

theorem ps2_formNorm_le_wn {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hc₀ : 0 < c₀) {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (δ : ℝ)
    (hfin : A.weightedNorm 1 δ 0 u ≠ ⊤) (x : D.M) :
    formNorm (D.φ x) (u x) ≤
      (max C₀ 0) ^ ((k : ℝ) / 2) * D.w δ x * (A.weightedNorm 1 δ 0 u).toReal := by
  have hC := A.C₀_pos hc₀ x
  have h1 : formNorm (D.φ x) (u x) ≤ C₀ ^ ((k : ℝ) / 2) *
      ‖(D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u 0‖ := A.formNorm_le_chartReading hc₀ u x
  set f : E7 → Alt k := fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p with hf
  have hmax : max C₀ 0 = C₀ := max_eq_left hC.le
  have hw0 : 0 < D.w δ x := by
    unfold G2Datum.w
    exact Real.rpow_pos_of_pos (div_pos (D.ρ_pos x) (by linarith [D.gs_pos, D.gs_lt, D.LT_lt])) _
  have h2 : ENNReal.ofReal ((D.w δ x)⁻¹ * ‖f 0‖) ≤ A.weightedNorm 1 δ 0 u := by
    unfold ScaleAtlas.weightedNorm
    refine le_trans ?_ (le_iSup _ x)
    rw [Real.rpow_zero, mul_one]
    exact le_trans (by rw [ENNReal.ofReal_mul (inv_nonneg.2 hw0.le)])
      (mul_le_mul' le_rfl (ps2_ofReal_norm_le_holder hc₀ f))
  have h3 : (D.w δ x)⁻¹ * ‖f 0‖ ≤ (A.weightedNorm 1 δ 0 u).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2
  have h4 : ‖f 0‖ ≤ D.w δ x * (A.weightedNorm 1 δ 0 u).toReal := by
    have := mul_le_mul_of_nonneg_left h3 hw0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hw0.ne', one_mul] at this
  have hCk : 0 ≤ C₀ ^ ((k : ℝ) / 2) := Real.rpow_nonneg hC.le _
  rw [hmax]
  calc formNorm (D.φ x) (u x) ≤ C₀ ^ ((k : ℝ) / 2) * ‖f 0‖ := h1
    _ ≤ C₀ ^ ((k : ℝ) / 2) * (D.w δ x * (A.weightedNorm 1 δ 0 u).toReal) := by gcongr
    _ = _ := by ring

theorem ps2_wnorm_zero_le_one {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hα : α ≤ 1) (hc₀1 : c₀ ≤ 1) {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hu : TauCeti.IsSmoothForm 𝓘₇ 1 u) (δ m : ℝ) :
    A.weightedNorm 0 δ m u ≤ 2 * A.weightedNorm 1 δ m u := by
  unfold ScaleAtlas.weightedNorm
  rw [ENNReal.mul_iSup]
  refine iSup_le fun x => ?_
  refine le_trans ?_ (le_iSup _ x)
  have hd : DifferentiableOn ℝ (fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p) (ball 0 c₀) :=
    ((A.contDiff_scaledReading u hu x).differentiable (by norm_num)).differentiableOn
  have h := ps2_holder_zero_le_one hα hc₀1 _ hd
  calc _ ≤ ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ m) *
        (2 * holderENormOn 1 α (ball 0 c₀) (fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p)) := by
        gcongr
    _ = _ := by ring

theorem ps2_wnorm_mextDeriv_le (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
      (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k),
      TauCeti.IsSmoothForm 𝓘₇ 1 u → ∀ δ m : ℝ,
      A.weightedNorm 0 δ (m + 1) (TauCeti.mextDeriv u) ≤ ENNReal.ofReal C * A.weightedNorm 1 δ m u := by
  obtain ⟨C, hC, hd⟩ := ps2_holder_dform k
  refine ⟨C, hC, fun {D c₀ C₀ α} A u hu δ m => ?_⟩
  unfold ScaleAtlas.weightedNorm
  rw [ENNReal.mul_iSup]
  refine iSup_le fun x => ?_
  have hρ := D.ρ_pos x
  set s : E7 → Alt k := fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p with hs
  have hfun : (fun p => (D.ρ x)⁻¹ ^ (k + 1) • chartReading (A.chart x) (TauCeti.mextDeriv u) p) =
      (D.ρ x)⁻¹ • extDeriv s := by
    funext p
    rw [chartReading_mextDeriv (A.chart x) ((A.smooth x).of_le (by simp)) u hu p]
    have hr : chartReading (A.chart x) u = (D.ρ x) ^ k • s := by
      funext q
      simp only [hs, Pi.smul_apply, smul_smul]
      rw [← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, one_smul]
    rw [hr, extDeriv_smul]
    show (D.ρ x)⁻¹ ^ (k + 1) • ((D.ρ x) ^ k • extDeriv s p) = (D.ρ x)⁻¹ • extDeriv s p
    rw [smul_smul]
    congr 1
    calc (D.ρ x)⁻¹ ^ (k + 1) * D.ρ x ^ k = (D.ρ x)⁻¹ * ((D.ρ x)⁻¹ ^ k * D.ρ x ^ k) := by ring
      _ = (D.ρ x)⁻¹ := by rw [← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow, mul_one]
  have hw0 : 0 < D.w δ x := by
    unfold G2Datum.w
    exact Real.rpow_pos_of_pos (div_pos hρ (by linarith [D.gs_pos, D.gs_lt, D.LT_lt])) _
  rw [hfun, holderENormOn_smul_of 0 α _ _ _ (fun i hi p _ => iteratedFDeriv_zero_smul _ _ i hi p (Set.mem_univ p))]
  have hH := hd α (ball 0 c₀) s
  have hw : ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (m + 1)) * ‖(D.ρ x)⁻¹‖ₑ =
      ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ m) := by
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hw0.le) (Real.rpow_nonneg hρ.le _))]
    congr 1
    rw [Real.rpow_add hρ, Real.rpow_one, norm_inv, Real.norm_eq_abs, abs_of_pos hρ]
    field_simp
  calc ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (m + 1)) * (‖(D.ρ x)⁻¹‖ₑ * holderENormOn 0 α (ball 0 c₀) (extDeriv s))
      = (ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (m + 1)) * ‖(D.ρ x)⁻¹‖ₑ) *
        holderENormOn 0 α (ball 0 c₀) (extDeriv s) := by ring
    _ = ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ m) * holderENormOn 0 α (ball 0 c₀) (extDeriv s) := by rw [hw]
    _ ≤ ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ m) * (ENNReal.ofReal C * holderENormOn 1 α (ball 0 c₀) s) := by
        gcongr
    _ = ENNReal.ofReal C * (ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ m) * holderENormOn 1 α (ball 0 c₀) s) := by ring
    _ ≤ _ := le_iSup (fun i => ENNReal.ofReal C * (ENNReal.ofReal ((D.w δ i)⁻¹ * D.ρ i ^ m) *
          holderENormOn 1 α (ball 0 c₀) (fun p => (D.ρ i)⁻¹ ^ k • chartReading (A.chart i) u p))) x

theorem ps2_piK4_le (D : G2Datum) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (a : Fin 7) (Ck Cf : ℝ) (hCk : 0 ≤ Ck) (hCf : 0 ≤ Cf)
    (hκ : ∀ x, formNorm (D.φ x) (κ a x) ≤ Ck) (hf : ∀ x, formNorm (D.φ x) (f x) ≤ Cf) :
    |(D.piK4 κ f) a| ≤ |D.τ₀|⁻¹ * (35 * (Ck * Cf)) := by
  have hm : (normVol D).real Set.univ ≤ 1 := by
    have := D.normVol_univ_le
    unfold Measure.real
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hb : ∀ z : TauCeti.WithMetric (formMetric D), ‖topRatio (D.φ z.ofWithMetric)
      (ContinuousAlternatingMap.wedge (atPoint (κ a) z.ofWithMetric)
        (atPoint (k := 4) f z.ofWithMetric))‖ ≤ 35 * (Ck * Cf) := by
    intro z
    rw [Real.norm_eq_abs]
    refine (sia_topRatio_wedge_le (D.positive z.ofWithMetric) _ _).trans ?_
    have h1 := hκ z.ofWithMetric
    have h2 := hf z.ofWithMetric
    have h3 : 0 ≤ formNorm (D.φ z.ofWithMetric) (κ a z.ofWithMetric) := norm_nonneg _
    have h4 : 0 ≤ formNorm (D.φ z.ofWithMetric) (f z.ofWithMetric) := norm_nonneg _
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h4 hCk) (by norm_num)
  have hI := norm_integral_le_of_norm_le_const (μ := normVol D) (Filter.Eventually.of_forall hb)
  have hτ : 0 ≤ |D.τ₀|⁻¹ := by positivity
  unfold G2Datum.piK4
  simp only [abs_mul, abs_inv, abs_abs]
  refine mul_le_mul_of_nonneg_left ?_ hτ
  rw [← Real.norm_eq_abs]
  refine hI.trans ?_
  nlinarith [mul_nonneg hCk hCf]

end Existence
end EinsteinSmallDiameter
