import EinsteinSmallDiameter.Existence.GenericLiouvilleAux2
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Aux for the Liouville theorem: integrability, integration by parts, error term

`u` is locally integrable (bound by `∫ d^δ`), integration by parts against a cut-off supported off
`L`, the weak identity for such test functions, and the `s^{1+δ}` bound of the cut-off error term.
-/

open MeasureTheory Metric Filter Set
open scoped RealInnerProductSpace ContDiff Convolution Topology

namespace EinsteinSmallDiameter.Existence

section Setup

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (𝓕 : Set (AffineSubspace ℝ (Eu n)))

/-- `u` is a.e. strongly measurable when it is continuous off a closed null set. -/
theorem aestronglyMeasurable_of_continuousOn_compl {u : Eu n → V} {L : Set (Eu n)}
    (hL : IsClosed L) (hL0 : volume L = 0) (hu : ContinuousOn u Lᶜ) :
    AEStronglyMeasurable u volume := by
  have h := hu.aestronglyMeasurable (μ := volume) hL.isOpen_compl.measurableSet
  have hae : ∀ᵐ x ∂(volume : Measure (Eu n)), x ∈ Lᶜ := by
    have := measure_eq_zero_iff_ae_notMem.1 hL0
    filter_upwards [this] with x hx using hx
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at h

theorem integrableOn_ball_of_bound (hne : (Lset 𝓕).Nonempty)
    (hcodim : ∀ S ∈ 𝓕, Module.finrank ℝ S.direction + 2 ≤ n) (N₀ : ℕ)
    (hfin : ∀ x : Eu n, {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.Finite ∧
        {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.ncard ≤ N₀)
    {δ C : ℝ} (hδ : -1 < δ) (hδ0 : δ < 0) {u : Eu n → V}
    (hu : ContinuousOn u (Lset 𝓕)ᶜ)
    (hbound : ∀ x ∉ Lset 𝓕, ‖u x‖ ≤ C * infDist x (Lset 𝓕) ^ δ) {R : ℝ} (hR : 0 < R) :
    ∃ B : ℝ, ∀ x0 : Eu n, IntegrableOn u (ball x0 R) ∧ ∫ x in ball x0 R, ‖u x‖ ≤ B := by
  have hcl := isClosed_Lset 𝓕 (fun x => (hfin x).1)
  have hL0 := volume_Lset_eq_zero 𝓕 hcodim N₀ hfin
  have hmeas := aestronglyMeasurable_of_continuousOn_compl hcl hL0 hu
  obtain ⟨B, hB, hBle⟩ := lintegral_dist_rpow_le 𝓕 hne hcodim N₀ hfin hR hδ hδ0
  have hdm : Measurable fun x : Eu n => infDist x (Lset 𝓕) ^ δ :=
    (continuous_infDist_pt _).measurable.pow_const δ
  set C' := max C 0 with hC'
  have hae : ∀ᵐ x ∂(volume : Measure (Eu n)), x ∉ Lset 𝓕 := measure_eq_zero_iff_ae_notMem.1 hL0
  have hnorm : ∀ x0 : Eu n, ∀ᵐ x ∂(volume.restrict (ball x0 R)),
      ‖u x‖ ≤ C' * infDist x (Lset 𝓕) ^ δ := by
    intro x0
    refine ae_restrict_of_ae ?_
    filter_upwards [hae] with x hx
    exact (hbound x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg infDist_nonneg _))
  refine ⟨C' * B.toReal, fun x0 => ?_⟩
  have hfinI : ∫⁻ x in ball x0 R, ENNReal.ofReal (infDist x (Lset 𝓕) ^ δ) ≠ ⊤ :=
    ne_top_of_le_ne_top hB (hBle x0)
  have hgI : IntegrableOn (fun x => infDist x (Lset 𝓕) ^ δ) (ball x0 R) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hdm.aestronglyMeasurable
      (Eventually.of_forall fun x => Real.rpow_nonneg infDist_nonneg _)).1 hfinI
  have hI : IntegrableOn u (ball x0 R) :=
    Integrable.mono' (hgI.const_mul C') hmeas.restrict (hnorm x0)
  refine ⟨hI, ?_⟩
  calc ∫ x in ball x0 R, ‖u x‖ ≤ ∫ x in ball x0 R, C' * infDist x (Lset 𝓕) ^ δ :=
        integral_mono_ae hI.norm (hgI.const_mul C') (hnorm x0)
    _ = C' * ∫ x in ball x0 R, infDist x (Lset 𝓕) ^ δ := integral_const_mul _ _
    _ ≤ C' * B.toReal := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        have h1 : ENNReal.ofReal (∫ x in ball x0 R, infDist x (Lset 𝓕) ^ δ) ≤ B := by
          rw [ofReal_integral_eq_lintegral_ofReal hgI
            (Eventually.of_forall fun x => Real.rpow_nonneg infDist_nonneg _)]
          exact hBle x0
        exact (ENNReal.ofReal_le_iff_le_toReal hB).1 h1


/-- Integration by parts of `u` against a smooth compactly supported `ψ` whose support avoids the
closed set `L`, on which `u` is `C¹`. -/
theorem ibp_cutoff {u : Eu n → V} {L : Set (Eu n)} (hL : IsClosed L)
    (hu : ContDiffOn ℝ 1 u Lᶜ) (hli : LocallyIntegrable u volume)
    {ψ : Eu n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ Lᶜ)
    (v : Eu n) :
    ∫ x, ψ x • fderiv ℝ u x v = - ∫ x, fderiv ℝ ψ x v • u x ∧
      Integrable (fun x => ψ x • fderiv ℝ u x v) := by
  have hopen : IsOpen Lᶜ := hL.isOpen_compl
  have hdiff : ∀ x ∈ tsupport ψ, DifferentiableAt ℝ u x := fun x hx =>
    (hu.differentiableOn (by norm_num) x (hsupp hx)).differentiableAt (hopen.mem_nhds (hsupp hx))
  have hcont : Continuous fun x => ψ x • fderiv ℝ u x v := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hxL : x ∈ Lᶜ := hsupp hx
      have h1 : ContinuousAt (fun x => fderiv ℝ u x) x :=
        (hu.continuousOn_fderiv_of_isOpen hopen (le_refl _)).continuousAt (hopen.mem_nhds hxL)
      exact (hψ.continuous.continuousAt).smul
        (h1.clm_apply continuousAt_const)
    · have : (fun x => ψ x • fderiv ℝ u x v) =ᶠ[nhds x] fun _ => 0 := by
        have : (tsupport ψ)ᶜ ∈ nhds x := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx
        filter_upwards [this] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      refine (continuousAt_const (y := (0 : V))).congr this.symm
  have hcs2 : HasCompactSupport fun x => ψ x • fderiv ℝ u x v :=
    hcs.mono (Function.support_smul_subset_left _ _)
  have hint2 : Integrable (fun x => ψ x • fderiv ℝ u x v) := hcont.integrable_of_hasCompactSupport hcs2
  have hψ1 : Integrable (fun x => fderiv ℝ ψ x v • u x) := by
    have hc : Continuous fun x => fderiv ℝ ψ x v := by
      have := (hψ.continuous_fderiv (by simp))
      exact this.clm_apply continuous_const
    have hc2 : HasCompactSupport fun x => fderiv ℝ ψ x v :=
      (hcs.fderiv ℝ).comp_left (g := fun T : Eu n →L[ℝ] ℝ => T v) (by simp) 
    exact hli.integrable_smul_left_of_hasCompactSupport hc hc2
  have hψ0 : Integrable (fun x => ψ x • u x) :=
    hli.integrable_smul_left_of_hasCompactSupport hψ.continuous hcs
  refine ⟨integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hψ1 hint2 hψ0
    (fun x _ => hψ.differentiable (by simp) x) hdiff, hint2⟩


theorem weak_identity_cutoff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (A : Fin n → V →L[ℝ] W)
    {u : Eu n → V} {L : Set (Eu n)} (hL : IsClosed L)
    (hu : ContDiffOn ℝ 1 u Lᶜ) (hli : LocallyIntegrable u volume)
    (heq : ∀ x ∈ Lᶜ, ∑ i, A i (fderiv ℝ u x (EuclideanSpace.single i 1)) = 0)
    {ψ : Eu n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ Lᶜ) :
    ∑ i, A i (∫ x, fderiv ℝ ψ x (EuclideanSpace.single i 1) • u x) = 0 := by
  have h1 : ∀ i : Fin n, A i (∫ x, fderiv ℝ ψ x (EuclideanSpace.single i 1) • u x) =
      - ∫ x, A i (ψ x • fderiv ℝ u x (EuclideanSpace.single i 1)) := by
    intro i
    obtain ⟨h, hint⟩ := ibp_cutoff hL hu hli hψ hcs hsupp (EuclideanSpace.single i 1)
    have h' : ∫ x, fderiv ℝ ψ x (EuclideanSpace.single i 1) • u x =
        - ∫ x, ψ x • fderiv ℝ u x (EuclideanSpace.single i 1) := by rw [h, neg_neg]
    rw [h', map_neg, ContinuousLinearMap.integral_comp_comm (A i) hint]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_neg_distrib, neg_eq_zero]
  have hint : ∀ i : Fin n, Integrable fun x => A i (ψ x • fderiv ℝ u x (EuclideanSpace.single i 1)) :=
    fun i => (A i).integrable_comp (ibp_cutoff hL hu hli hψ hcs hsupp _).2
  rw [← integral_finsetSum _ fun i _ => hint i]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.zero_apply]
  by_cases hx : x ∈ Lᶜ
  · simp only [map_smul, ← Finset.smul_sum]
    rw [heq x hx, smul_zero]
  · have : ψ x = 0 := by
      by_contra h
      exact hx (hsupp (subset_tsupport ψ h))
    simp [this]


/-- The error term of the cut-off argument: `∫ φ ∂χ u` is of size `s^{1+δ}`. -/
theorem error_term_bound {u : Eu n → V} {L : Set (Eu n)} (hne : L.Nonempty)
    {K Φ C' M R0 s δ : ℝ} (hK : 0 ≤ K) (hΦ : 0 ≤ Φ) (hC' : 0 ≤ C') (hM0 : 0 ≤ M)
    (hs : 0 < s) (hδ0 : δ < 0)
    {χ : Eu n → ℝ} (hχd : ∀ x, ‖fderiv ℝ χ x‖ ≤ K / s)
    (hχz : ∀ x, (infDist x L < s ∨ 3 * s < infDist x L) → fderiv ℝ χ x = 0)
    {φ : Eu n → ℝ} (hφΦ : ∀ x, |φ x| ≤ Φ) (hφs : ∀ x, x ∉ ball (0 : Eu n) R0 → φ x = 0)
    (hM : volume (ball (0 : Eu n) R0 ∩ {x | ∃ y ∈ L, dist x y < 4 * s}) ≤
      ENNReal.ofReal (M * (4 * s) ^ 2))
    (hu : ∀ x ∉ L, ‖u x‖ ≤ C' * infDist x L ^ δ) (hLc : IsClosed L)
    {v : Eu n} (hv : ‖v‖ ≤ 1) :
    ‖∫ x, (φ x * fderiv ℝ χ x v) • u x‖ ≤
      Φ * (K / s) * (C' * s ^ δ) * (M * (4 * s) ^ 2) := by
  set R : Set (Eu n) := ball (0 : Eu n) R0 ∩ {x | s ≤ infDist x L ∧ infDist x L ≤ 3 * s} with hR
  have hRm : MeasurableSet R := by
    refine measurableSet_ball.inter ?_
    exact (isClosed_le continuous_const (continuous_infDist_pt L)).measurableSet.inter
      (isClosed_le (continuous_infDist_pt L) continuous_const).measurableSet
  set c : ℝ := Φ * (K / s) * (C' * s ^ δ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ x, ‖(φ x * fderiv ℝ χ x v) • u x‖ ≤ R.indicator (fun _ => c) x := by
    intro x
    by_cases hx : x ∈ R
    · rw [indicator_of_mem hx]
      obtain ⟨_, h1, h2⟩ := hx
      have hxL : x ∉ L := by
        intro hxL
        have : infDist x L = 0 := infDist_zero_of_mem hxL
        linarith
      have hd : infDist x L ^ δ ≤ s ^ δ :=
        Real.rpow_le_rpow_of_nonpos hs h1 hδ0.le
      rw [norm_smul, norm_mul, Real.norm_eq_abs]
      have h3 : ‖fderiv ℝ χ x v‖ ≤ K / s :=
        ((fderiv ℝ χ x).le_opNorm v).trans
          (by calc ‖fderiv ℝ χ x‖ * ‖v‖ ≤ ‖fderiv ℝ χ x‖ * 1 :=
                  mul_le_mul_of_nonneg_left hv (norm_nonneg _)
                _ ≤ K / s := by rw [mul_one]; exact hχd x)
      have h4 : ‖u x‖ ≤ C' * s ^ δ := (hu x hxL).trans (mul_le_mul_of_nonneg_left hd hC')
      rw [hc]
      exact mul_le_mul (mul_le_mul (hφΦ x) h3 (norm_nonneg _) hΦ) h4 (norm_nonneg _) (by positivity)
    · rw [indicator_of_notMem hx]
      have : φ x * fderiv ℝ χ x v = 0 := by
        by_cases hb : x ∈ ball (0 : Eu n) R0
        · have hd : infDist x L < s ∨ 3 * s < infDist x L := by
            by_contra h
            push Not at h
            exact hx ⟨hb, h.1, h.2⟩
          rw [hχz x hd]; simp
        · rw [hφs x hb, zero_mul]
      rw [this]; simp
  have hib : Integrable (R.indicator fun _ => c) := by
    refine (integrableOn_const ?_).integrable_indicator hRm
    exact (measure_mono (inter_subset_left : R ⊆ ball (0 : Eu n) R0)).trans_lt
      measure_ball_lt_top |>.ne
  refine (norm_integral_le_of_norm_le hib (Eventually.of_forall hpt)).trans ?_
  rw [integral_indicator_const _ hRm, smul_eq_mul, mul_comm (volume.real R)]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans
    (ENNReal.toReal_ofReal (by positivity)).le
  refine le_trans (measure_mono ?_) hM
  rintro x ⟨hb, h1, h2⟩
  refine ⟨hb, ?_⟩
  have : infDist x L < 4 * s := by linarith
  exact (infDist_lt_iff hne).1 this

end Setup

end EinsteinSmallDiameter.Existence
