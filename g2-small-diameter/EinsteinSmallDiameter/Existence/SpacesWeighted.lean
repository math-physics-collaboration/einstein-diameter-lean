import EinsteinSmallDiameter.Existence.WeightedNorm
import EinsteinSmallDiameter.Existence.HolderBall
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph

/-!
# Algebra of the weighted norms (part 1)

The weighted norm `‖u‖_{C^{j,α}_{δ;m}}` of `Data.lean` is a
norm on the forms where it is finite, provided the chart readings are `C^j` (for `j = 0` no
regularity is needed): subadditivity, absolute homogeneity, definiteness.

All proved.
-/

open Metric Set Filter
open scoped NNReal ENNReal Manifold ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

section Readings

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ}

/-- The chart reading is additive in the form. -/
theorem chartReading_add (Φ : E7 → M) (u v : TauCeti.RoughForm 𝓘₇ M ℝ k) (p : E7) :
    chartReading Φ (u + v) p = chartReading Φ u p + chartReading Φ v p := by
  ext w; rfl

/-- The chart reading is homogeneous in the form. -/
theorem chartReading_smul (Φ : E7 → M) (c : ℝ) (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (p : E7) :
    chartReading Φ (c • u) p = c • chartReading Φ u p := by
  ext w; rfl

/-- The chart reading of `0`. -/
theorem chartReading_zero (Φ : E7 → M) (p : E7) :
    chartReading Φ (0 : TauCeti.RoughForm 𝓘₇ M ℝ k) p = 0 := by
  ext w; rfl

/-- The chart reading of a difference. -/
theorem chartReading_sub (Φ : E7 → M) (u v : TauCeti.RoughForm 𝓘₇ M ℝ k) (p : E7) :
    chartReading Φ (u - v) p = chartReading Φ u p - chartReading Φ v p := by
  ext w; rfl

/-- On the model space, the coordinate expression of a form is the form. -/
theorem model_inChartAt_k (v : TauCeti.RoughForm 𝓘₇ E7 ℝ k) (x z : E7) :
    TauCeti.RoughForm.inChartAt v x z = v z := by
  ext w
  rw [TauCeti.RoughForm.inChartAt_apply]
  simp
  rfl

/-- **The chart reading of a `C¹` form by a smooth map is `C¹` on all of `ℝ⁷`.** -/
theorem contDiff_chartReading [IsManifold 𝓘₇ ∞ M] (Φ : E7 → M) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (hu : TauCeti.IsSmoothForm 𝓘₇ 1 u) :
    ContDiff ℝ 1 (chartReading Φ u) := by
  have hpull : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u) :=
    hu.mpullback (hΦ.of_le (by simp))
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u = chartReading Φ u := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have h := hpull.contDiffWithinAt_inChartAt_self z
  rw [hmp] at h
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading Φ u) z = chartReading Φ u := by
    funext w; exact model_inChartAt_k (chartReading Φ u) z w
  rw [this] at h
  simp at h
  exact contDiffWithinAt_univ.1 h

/-- A form vanishing after composition with an invertible map vanishes. -/
theorem alt_eq_zero_of_comp {k : ℕ} (η : Alt k) (B : E7 ≃L[ℝ] E7)
    (h : η.compContinuousLinearMap (B : E7 →L[ℝ] E7) = 0) : η = 0 := by
  ext v
  have := congrArg (fun η : Alt k => η (fun i => B.symm (v i))) h
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
    Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] at this
  simpa using this

end Readings

section Holder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Supremum of a sum over a set. -/
theorem iSup₂_eNorm_add_le (s : Set E7) (f g : E7 → F) :
    (⨆ x ∈ s, ‖f x + g x‖ₑ) ≤ (⨆ x ∈ s, ‖f x‖ₑ) + ⨆ x ∈ s, ‖g x‖ₑ :=
  iSup₂_le fun x hx => (eNorm_add_le _ _).trans
    (add_le_add (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) x hx)
      (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) x hx))

/-- **Subadditivity of `holderENormOn`**, given additivity of the derivatives on `s`. -/
theorem holderENormOn_add_le_of (k : ℕ) (α : ℝ≥0) (s : Set E7) (f g : E7 → F)
    (h : ∀ i ≤ k, ∀ x ∈ s,
      iteratedFDeriv ℝ i (f + g) x = iteratedFDeriv ℝ i f x + iteratedFDeriv ℝ i g x) :
    holderENormOn k α s (f + g) ≤ holderENormOn k α s f + holderENormOn k α s g := by
  unfold holderENormOn
  have hsum : (∑ j ∈ Finset.range (k + 1), ⨆ x ∈ s, ‖iteratedFDeriv ℝ j (f + g) x‖ₑ) ≤
      (∑ j ∈ Finset.range (k + 1), ⨆ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ₑ) +
        ∑ j ∈ Finset.range (k + 1), ⨆ x ∈ s, ‖iteratedFDeriv ℝ j g x‖ₑ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    calc (⨆ x ∈ s, ‖iteratedFDeriv ℝ j (f + g) x‖ₑ)
        = ⨆ x ∈ s, ‖iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x‖ₑ :=
          iSup_congr fun x => iSup_congr fun hx => by rw [h j hj' x hx]
      _ ≤ _ := iSup₂_eNorm_add_le s _ _
  have hH : eHolderNorm α (s.domRestrict (iteratedFDeriv ℝ k (f + g))) ≤
      eHolderNorm α (s.domRestrict (iteratedFDeriv ℝ k f)) +
        eHolderNorm α (s.domRestrict (iteratedFDeriv ℝ k g)) := by
    have e : s.domRestrict (iteratedFDeriv ℝ k (f + g)) =
        s.domRestrict (iteratedFDeriv ℝ k f) + s.domRestrict (iteratedFDeriv ℝ k g) := by
      funext x
      simp only [Set.domRestrict, Pi.add_apply]
      exact h k le_rfl x x.2
    rw [e]
    exact eHolderNorm_add_le
  calc _ ≤ ((∑ j ∈ Finset.range (k + 1), ⨆ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ₑ) +
        ∑ j ∈ Finset.range (k + 1), ⨆ x ∈ s, ‖iteratedFDeriv ℝ j g x‖ₑ) +
        (eHolderNorm α (s.domRestrict (iteratedFDeriv ℝ k f)) +
        eHolderNorm α (s.domRestrict (iteratedFDeriv ℝ k g))) := add_le_add hsum hH
    _ = _ := add_add_add_comm _ _ _ _

/-- **Homogeneity of `holderENormOn`**, given homogeneity of the derivatives on `s`. -/
theorem holderENormOn_smul_of (k : ℕ) (α : ℝ≥0) (s : Set E7) (c : ℝ) (f : E7 → F)
    (h : ∀ i ≤ k, ∀ x ∈ s, iteratedFDeriv ℝ i (c • f) x = c • iteratedFDeriv ℝ i f x) :
    holderENormOn k α s (c • f) = ‖c‖ₑ * holderENormOn k α s f := by
  unfold holderENormOn
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun x => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun hx => ?_
    rw [h j hj' x hx, eNorm_smul]
  · have e : s.domRestrict (iteratedFDeriv ℝ k (c • f)) = c • s.domRestrict (iteratedFDeriv ℝ k f) := by
      funext x
      simp only [Set.domRestrict, Pi.smul_apply]
      exact h k le_rfl x x.2
    rw [e]
    exact eHolderNorm_smul (X := ↥s) (Y := ContinuousMultilinearMap ℝ (fun _ : Fin k => E7) F)
      (r := α) (f := s.domRestrict (iteratedFDeriv ℝ k f)) c

/-- Derivative hypotheses for `j = 0`: always true. -/
theorem iteratedFDeriv_zero_add (f g : E7 → F) :
    ∀ i ≤ 0, ∀ x ∈ (univ : Set E7),
      iteratedFDeriv ℝ i (f + g) x = iteratedFDeriv ℝ i f x + iteratedFDeriv ℝ i g x := by
  intro i hi x _
  obtain rfl : i = 0 := Nat.le_zero.1 hi
  ext m; simp

/-- Derivative hypotheses from `C^j` regularity. -/
theorem iteratedFDeriv_add_of_contDiff {j : ℕ} {f g : E7 → F} (hf : ContDiff ℝ j f)
    (hg : ContDiff ℝ j g) : ∀ i ≤ j, ∀ x ∈ (univ : Set E7),
      iteratedFDeriv ℝ i (f + g) x = iteratedFDeriv ℝ i f x + iteratedFDeriv ℝ i g x :=
  fun i hi x _ => iteratedFDeriv_add_apply ((hf.of_le (by exact_mod_cast hi)).contDiffAt)
    ((hg.of_le (by exact_mod_cast hi)).contDiffAt)

/-- Homogeneity of the derivatives from `C^j` regularity. -/
theorem iteratedFDeriv_smul_of_contDiff {j : ℕ} (c : ℝ) {f : E7 → F} (hf : ContDiff ℝ j f) :
    ∀ i ≤ j, ∀ x ∈ (univ : Set E7), iteratedFDeriv ℝ i (c • f) x = c • iteratedFDeriv ℝ i f x :=
  fun i hi x _ => iteratedFDeriv_const_smul_apply ((hf.of_le (by exact_mod_cast hi)).contDiffAt)

/-- Homogeneity for `j = 0`. -/
theorem iteratedFDeriv_zero_smul (c : ℝ) (f : E7 → F) :
    ∀ i ≤ 0, ∀ x ∈ (univ : Set E7), iteratedFDeriv ℝ i (c • f) x = c • iteratedFDeriv ℝ i f x := by
  intro i hi x _
  obtain rfl : i = 0 := Nat.le_zero.1 hi
  ext m; simp

end Holder

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

/-- The scaled reading `ρ(x)^{-k} Φ_x^*u` measured by the weighted norm. -/
noncomputable def scaledReading {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (x : D.M) :
    E7 → Alt k :=
  fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p

/-- The weight `w_δ(x)⁻¹ ρ(x)^m` of the weighted norm. -/
noncomputable def weight (D : G2Datum) (δ m : ℝ) (x : D.M) : ℝ≥0∞ :=
  ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ m)

theorem weightedNorm_eq {k : ℕ} (j : ℕ) (δ m : ℝ) (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) :
    A.weightedNorm j δ m u = ⨆ x, weight D δ m x * holderENormOn j α (ball 0 c₀)
      (A.scaledReading u x) := rfl

/-- The weight is positive and finite. -/
theorem weight_pos (δ m : ℝ) (x : D.M) : 0 < weight D δ m x := by
  unfold weight
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hρ := D.ρ_pos x
  have hw : 0 < D.w δ x := Real.rpow_pos_of_pos (div_pos hρ hLb) _
  exact ENNReal.ofReal_pos.2 (mul_pos (inv_pos.2 hw) (Real.rpow_pos_of_pos hρ _))

theorem weight_ne_top (δ m : ℝ) (x : D.M) : weight D δ m x ≠ ⊤ := ENNReal.ofReal_ne_top

theorem scaledReading_add {k : ℕ} (u v : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (x : D.M) :
    A.scaledReading (u + v) x = A.scaledReading u x + A.scaledReading v x := by
  funext p; simp [scaledReading, chartReading_add, smul_add]

theorem scaledReading_smul {k : ℕ} (c : ℝ) (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (x : D.M) :
    A.scaledReading (c • u) x = c • A.scaledReading u x := by
  funext p; simp [scaledReading, chartReading_smul, smul_comm c]

theorem scaledReading_sub {k : ℕ} (u v : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (x : D.M) :
    A.scaledReading (u - v) x = A.scaledReading u x - A.scaledReading v x := by
  funext p; simp [scaledReading, chartReading_sub, smul_sub]

/-- Readings of a `C¹` form are `C¹`. -/
theorem contDiff_scaledReading {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hu : TauCeti.IsSmoothForm 𝓘₇ 1 u) (x : D.M) : ContDiff ℝ 1 (A.scaledReading u x) :=
  (contDiff_chartReading (A.chart x) (A.smooth x) u hu).const_smul _

/-- **Subadditivity of the weighted norm**, given additivity of the derivatives of the
readings on the ball (automatic for `j = 0`, and for `C^j` readings). -/
theorem weightedNorm_add_le_of {k : ℕ} (j : ℕ) (δ m : ℝ) (u v : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (h : ∀ x, ∀ i ≤ j, ∀ p ∈ (univ : Set E7),
      iteratedFDeriv ℝ i (A.scaledReading u x + A.scaledReading v x) p =
        iteratedFDeriv ℝ i (A.scaledReading u x) p + iteratedFDeriv ℝ i (A.scaledReading v x) p) :
    A.weightedNorm j δ m (u + v) ≤ A.weightedNorm j δ m u + A.weightedNorm j δ m v := by
  simp only [weightedNorm_eq]
  refine iSup_le fun x => ?_
  rw [scaledReading_add]
  calc weight D δ m x * holderENormOn j α (ball 0 c₀) (A.scaledReading u x + A.scaledReading v x)
      ≤ weight D δ m x * (holderENormOn j α (ball 0 c₀) (A.scaledReading u x) +
          holderENormOn j α (ball 0 c₀) (A.scaledReading v x)) := by
        gcongr
        exact holderENormOn_add_le_of j α _ _ _ fun i hi p _ => h x i hi p (mem_univ p)
    _ = weight D δ m x * holderENormOn j α (ball 0 c₀) (A.scaledReading u x) +
          weight D δ m x * holderENormOn j α (ball 0 c₀) (A.scaledReading v x) := mul_add _ _ _
    _ ≤ _ := add_le_add
        (le_iSup (fun x => weight D δ m x * holderENormOn j α (ball 0 c₀) (A.scaledReading u x)) x)
        (le_iSup (fun x => weight D δ m x * holderENormOn j α (ball 0 c₀) (A.scaledReading v x)) x)

/-- **Homogeneity of the weighted norm**, given homogeneity of the derivatives of the readings. -/
theorem weightedNorm_smul_of {k : ℕ} (j : ℕ) (δ m : ℝ) (c : ℝ) (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (h : ∀ x, ∀ i ≤ j, ∀ p ∈ (univ : Set E7),
      iteratedFDeriv ℝ i (c • A.scaledReading u x) p = c • iteratedFDeriv ℝ i (A.scaledReading u x) p) :
    A.weightedNorm j δ m (c • u) = ENNReal.ofReal |c| * A.weightedNorm j δ m u := by
  simp only [weightedNorm_eq]
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  rw [scaledReading_smul, holderENormOn_smul_of j α _ c _ fun i hi p _ => h x i hi p (mem_univ p),
    ← Real.eNorm_eq_ofReal_abs]
  ring

/-- Subadditivity for `j = 0` (no regularity needed). -/
theorem weightedNorm_zero_add_le {k : ℕ} (δ m : ℝ) (u v : TauCeti.RoughForm 𝓘₇ D.M ℝ k) :
    A.weightedNorm 0 δ m (u + v) ≤ A.weightedNorm 0 δ m u + A.weightedNorm 0 δ m v :=
  A.weightedNorm_add_le_of 0 δ m u v fun _ => iteratedFDeriv_zero_add _ _

/-- Homogeneity for `j = 0`. -/
theorem weightedNorm_zero_smul {k : ℕ} (δ m c : ℝ) (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) :
    A.weightedNorm 0 δ m (c • u) = ENNReal.ofReal |c| * A.weightedNorm 0 δ m u :=
  A.weightedNorm_smul_of 0 δ m c u fun _ => iteratedFDeriv_zero_smul _ _

/-- Subadditivity for `j = 1` on `C¹` forms. -/
theorem weightedNorm_one_add_le {k : ℕ} (δ m : ℝ) (u v : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hu : TauCeti.IsSmoothForm 𝓘₇ 1 u) (hv : TauCeti.IsSmoothForm 𝓘₇ 1 v) :
    A.weightedNorm 1 δ m (u + v) ≤ A.weightedNorm 1 δ m u + A.weightedNorm 1 δ m v :=
  A.weightedNorm_add_le_of 1 δ m u v fun x =>
    iteratedFDeriv_add_of_contDiff (A.contDiff_scaledReading u hu x)
      (A.contDiff_scaledReading v hv x)

/-- Homogeneity for `j = 1` on `C¹` forms. -/
theorem weightedNorm_one_smul {k : ℕ} (δ m c : ℝ) (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hu : TauCeti.IsSmoothForm 𝓘₇ 1 u) :
    A.weightedNorm 1 δ m (c • u) = ENNReal.ofReal |c| * A.weightedNorm 1 δ m u :=
  A.weightedNorm_smul_of 1 δ m c u fun x =>
    iteratedFDeriv_smul_of_contDiff c (A.contDiff_scaledReading u hu x)

/-- The value of the scaled reading at `0` is dominated by the weighted norm term at `x`. -/
theorem enorm_scaledReading_zero_le (hc₀ : 0 < c₀) {k : ℕ} (j : ℕ) (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (x : D.M) (p : E7) (hp : p ∈ ball (0 : E7) c₀) :
    ‖A.scaledReading u x p‖ₑ ≤ holderENormOn j α (ball 0 c₀) (A.scaledReading u x) := by
  unfold holderENormOn
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ⨆ q ∈ ball (0 : E7) c₀,
    ‖iteratedFDeriv ℝ i (A.scaledReading u x) q‖ₑ) (fun _ _ => bot_le)
    (Finset.mem_range.2 (Nat.succ_pos j)))
  refine le_trans ?_ (le_iSup₂ (f := fun q (_ : q ∈ ball (0 : E7) c₀) =>
    ‖iteratedFDeriv ℝ 0 (A.scaledReading u x) q‖ₑ) p hp)
  rw [enorm_iteratedFDeriv_zero']

/-- `weight · ‖reading(p)‖ ≤ weightedNorm` at every point of the ball. -/
theorem weight_mul_enorm_le (hc₀ : 0 < c₀) {k : ℕ} (j : ℕ) (δ m : ℝ)
    (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (x : D.M) (p : E7) (hp : p ∈ ball (0 : E7) c₀) :
    weight D δ m x * ‖A.scaledReading u x p‖ₑ ≤ A.weightedNorm j δ m u := by
  rw [weightedNorm_eq]
  refine le_trans ?_ (le_iSup _ x)
  gcongr
  exact A.enorm_scaledReading_zero_le hc₀ j u x p hp

/-- **Definiteness of the weighted norm.** -/
theorem eq_zero_of_weightedNorm_eq_zero (hc₀ : 0 < c₀) {k : ℕ} (j : ℕ) (δ m : ℝ)
    (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (h : A.weightedNorm j δ m u = 0) : u = 0 := by
  funext x
  have h1 := A.weight_mul_enorm_le hc₀ j δ m u x 0 (mem_ball_self hc₀)
  rw [h, nonpos_iff_eq_zero, mul_eq_zero] at h1
  have h2 : A.scaledReading u x 0 = 0 := by
    rcases h1 with h1 | h1
    · exact absurd h1 (weight_pos δ m x).ne'
    · rw [← ofReal_norm, ENNReal.ofReal_eq_zero] at h1
      exact norm_le_zero_iff.1 h1
  have hρ : (D.ρ x)⁻¹ ^ k ≠ 0 := pow_ne_zero _ (inv_ne_zero (D.ρ_pos x).ne')
  have h3 : chartReading (A.chart x) u 0 = 0 := by
    unfold scaledReading at h2
    exact (smul_eq_zero.1 h2).resolve_left hρ
  obtain ⟨B, hB⟩ := A.isInvertible x 0 (mem_ball_self hc₀)
  unfold chartReading at h3
  rw [A.chart_zero x, ← hB] at h3
  exact alt_eq_zero_of_comp _ B h3

end ScaleAtlas

end Existence
end EinsteinSmallDiameter
