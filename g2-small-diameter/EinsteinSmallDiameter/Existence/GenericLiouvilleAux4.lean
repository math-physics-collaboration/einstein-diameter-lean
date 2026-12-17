import EinsteinSmallDiameter.Existence.GenericLiouvilleAux3

/-!
# Aux for the Liouville theorem: the weak equation on all of `ℝⁿ`

Removability of `L`: for every test function `φ`, `Σᵢ Aᵢ ∫ ∂ᵢφ • u = 0`. Proof: apply the identity for
the cut-offs `χ_s φ`, let `s → 0`; the error term is `O(s^{1+δ})` by `error_term_bound`.
-/

open MeasureTheory Metric Filter Set
open scoped RealInnerProductSpace ContDiff Convolution Topology

namespace EinsteinSmallDiameter.Existence

theorem weak_identity {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : Fin n → V →L[ℝ] W) (𝓕 : Set (AffineSubspace ℝ (Eu n))) (hne : (Lset 𝓕).Nonempty)
    (hcodim : ∀ S ∈ 𝓕, Module.finrank ℝ S.direction + 2 ≤ n) (N₀ : ℕ)
    (hfin : ∀ x : Eu n, {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.Finite ∧
        {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.ncard ≤ N₀)
    {δ C : ℝ} (hδ : -1 < δ) (hδ0 : δ < 0) {u : Eu n → V}
    (hu : ContDiffOn ℝ 1 u (Lset 𝓕)ᶜ)
    (heq : ∀ x ∉ Lset 𝓕, ∑ i, A i (fderiv ℝ u x (EuclideanSpace.single i 1)) = 0)
    (hbound : ∀ x ∉ Lset 𝓕, ‖u x‖ ≤ C * infDist x (Lset 𝓕) ^ δ)
    {φ : Eu n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∑ i, A i (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • u x) = 0 := by
  set L := Lset 𝓕 with hLdef
  have hcl : IsClosed L := isClosed_Lset 𝓕 (fun x => (hfin x).1)
  have hL0 : volume L = 0 := volume_Lset_eq_zero 𝓕 hcodim N₀ hfin
  have hae : ∀ᵐ x ∂(volume : Measure (Eu n)), x ∉ L := measure_eq_zero_iff_ae_notMem.1 hL0
  -- radius containing the support of φ
  obtain ⟨r0, hr0⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : Eu n)
  set R0 : ℝ := max r0 0 + 1 with hR0
  have hR0pos : 0 < R0 := by positivity
  have hφs : ∀ x, x ∉ ball (0 : Eu n) R0 → φ x = 0 := by
    intro x hx
    by_contra h
    have := hr0 (subset_tsupport φ h)
    rw [mem_closedBall, dist_zero_right] at this
    rw [mem_ball, dist_zero_right] at hx
    have : r0 ≤ max r0 0 := le_max_left _ _
    linarith
  -- integrability
  have hcont : ContinuousOn u Lᶜ := hu.continuousOn
  obtain ⟨B1, hB1⟩ := integrableOn_ball_of_bound 𝓕 hne hcodim N₀ hfin hδ hδ0 hcont hbound one_pos
  have hli : LocallyIntegrable u volume := fun x =>
    ⟨ball x 1, ball_mem_nhds x one_pos, (hB1 x).1⟩
  obtain ⟨K, hK0, hKc⟩ := exists_cutoff n
  obtain ⟨M, hM0, hM⟩ := volume_tube_global 𝓕 hcodim N₀ hfin hR0pos
  obtain ⟨Φ0, hΦ0⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  set Φ := max Φ0 0 with hΦ
  have hΦ0' : 0 ≤ Φ := le_max_right _ _
  set Cu := max C 0 with hCu
  have hCu0 : 0 ≤ Cu := le_max_right _ _
  have hubd : ∀ x ∉ L, ‖u x‖ ≤ Cu * infDist x L ^ δ := fun x hx =>
    (hbound x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg infDist_nonneg _))
  -- the sequence of scales
  set s : ℕ → ℝ := fun k => 1 / (4 * ((k : ℝ) + 1)) with hs
  have hs0 : ∀ k, 0 < s k := fun k => by positivity
  have hs4 : ∀ k, 4 * s k ≤ 1 := fun k => by
    rw [hs]; simp only
    rw [mul_one_div, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hslim : Tendsto s atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := h0.const_mul (1 / 4 : ℝ)
    simp only [mul_zero] at this
    refine this.congr fun k => ?_
    simp only [hs]; field_simp
  choose χ hχ using fun k => hKc L (s k) (hs0 k)
  have hχsm : ∀ k, ContDiff ℝ ∞ (χ k) := fun k => (hχ k).1
  have hχ01 : ∀ k x, 0 ≤ χ k x ∧ χ k x ≤ 1 := fun k => (hχ k).2.1
  have hχz : ∀ k x, infDist x L ≤ s k → χ k x = 0 := fun k => (hχ k).2.2.1
  have hχone : ∀ k x, 3 * s k ≤ infDist x L → χ k x = 1 := fun k => (hχ k).2.2.2.1
  have hχd : ∀ k x, ‖fderiv ℝ (χ k) x‖ ≤ K / s k := fun k => (hχ k).2.2.2.2.1
  have hχdz : ∀ k x, (infDist x L < s k ∨ 3 * s k < infDist x L) → fderiv ℝ (χ k) x = 0 :=
    fun k => (hχ k).2.2.2.2.2
  -- the cut-off test functions
  have hψsupp : ∀ k, tsupport (fun x => χ k x * φ x) ⊆ Lᶜ := by
    intro k
    have h1 : tsupport (fun x => χ k x * φ x) ⊆ {x | s k ≤ infDist x L} := by
      refine closure_minimal ?_ (isClosed_le continuous_const (continuous_infDist_pt L))
      intro x hx
      have hx' : χ k x * φ x ≠ 0 := hx
      by_contra h
      exact hx' (by rw [hχz k x (le_of_lt (not_le.1 h)), zero_mul])
    intro x hx
    have := h1 hx
    intro hxL
    have h0 : infDist x L = 0 := infDist_zero_of_mem hxL
    have : s k ≤ 0 := by simpa [h0] using this
    linarith [hs0 k]
  have hH : ∀ k, ∑ i, A i (∫ x, fderiv ℝ (fun x => χ k x * φ x) x (EuclideanSpace.single i 1) •
      u x) = 0 := fun k =>
    weak_identity_cutoff A hcl hu hli heq ((hχsm k).mul hφ) hφc.mul_left (hψsupp k)
  have hprod : ∀ k x v, fderiv ℝ (fun x => χ k x * φ x) x v =
      χ k x * fderiv ℝ φ x v + φ x * fderiv ℝ (χ k) x v := by
    intro k x v
    have := ((hχsm k).differentiable (by simp) x).hasFDerivAt.mul
      (hφ.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (fun x => χ k x * φ x) _ x := this
    rw [h2.fderiv]
    simp [mul_comm]
  set e : Fin n → Eu n := fun i => EuclideanSpace.single i 1 with he
  have hcφ' : ∀ i, Continuous fun x => fderiv ℝ φ x (e i) :=
    fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcsφ' : ∀ i, HasCompactSupport fun x => fderiv ℝ φ x (e i) :=
    fun i => (hφc.fderiv ℝ).comp_left (g := fun T : Eu n →L[ℝ] ℝ => T (e i)) (by simp)
  have hcχ' : ∀ k i, Continuous fun x => fderiv ℝ (χ k) x (e i) :=
    fun k i => ((hχsm k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hint1 : ∀ k i, Integrable fun x => (χ k x * fderiv ℝ φ x (e i)) • u x := fun k i =>
    hli.integrable_smul_left_of_hasCompactSupport ((hχsm k).continuous.mul (hcφ' i))
      (hcsφ' i).mul_left
  have hint2 : ∀ k i, Integrable fun x => (φ x * fderiv ℝ (χ k) x (e i)) • u x := fun k i =>
    hli.integrable_smul_left_of_hasCompactSupport (hφ.continuous.mul (hcχ' k i)) hφc.mul_right
  have hint0 : ∀ i, Integrable fun x => fderiv ℝ φ x (e i) • u x := fun i =>
    hli.integrable_smul_left_of_hasCompactSupport (hcφ' i) (hcsφ' i)
  have hsplit : ∀ k i, ∫ x, fderiv ℝ (fun x => χ k x * φ x) x (e i) • u x =
      (∫ x, (χ k x * fderiv ℝ φ x (e i)) • u x) + ∫ x, (φ x * fderiv ℝ (χ k) x (e i)) • u x := by
    intro k i
    simp_rw [hprod, add_smul]
    exact integral_add (hint1 k i) (hint2 k i)
  have hlim_w : ∀ i, Tendsto (fun k => ∫ x, (χ k x * fderiv ℝ φ x (e i)) • u x) atTop
      (𝓝 (∫ x, fderiv ℝ φ x (e i) • u x)) := by
    intro i
    refine tendsto_integral_of_dominated_convergence (fun x => ‖fderiv ℝ φ x (e i) • u x‖)
      (fun k => (hint1 k i).aestronglyMeasurable) (hint0 i).norm (fun k => ?_) ?_
    · refine Eventually.of_forall fun x => ?_
      rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg (hχ01 k x).1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (hχ01 k x).2) (norm_nonneg _)
    · filter_upwards [hae] with x hx
      have hd : 0 < infDist x L := (hcl.notMem_iff_infDist_pos hne).1 hx
      have hev : ∀ᶠ k in atTop, s k < infDist x L / 3 :=
        hslim.eventually (gt_mem_nhds (by positivity))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      rw [hχone k x (by linarith)]; simp
  have hlim_e : ∀ i, Tendsto (fun k => ∫ x, (φ x * fderiv ℝ (χ k) x (e i)) • u x) atTop (𝓝 0) := by
    intro i
    have hbd : ∀ k, ‖∫ x, (φ x * fderiv ℝ (χ k) x (e i)) • u x‖ ≤
        (16 * Φ * K * Cu * M) * s k ^ (1 + δ) := by
      intro k
      have h := error_term_bound (u := u) (L := L) hne hK0 hΦ0' hCu0 hM0 (hs0 k) hδ0
        (hχd k) (hχdz k) (φ := φ)
        (fun x => by have := hΦ0 x; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _))
        hφs ((hM 0 (4 * s k) (by have := hs0 k; positivity) (hs4 k)).trans_eq' (by rfl) |>.trans_eq rfl)
        hubd hcl (v := e i) (by simp [he])
      refine h.trans (le_of_eq ?_)
      have hsk := hs0 k
      rw [Real.rpow_add hsk, Real.rpow_one]
      field_simp
      ring
    refine squeeze_zero_norm hbd ?_
    have h1 : Tendsto (fun k => s k ^ (1 + δ)) atTop (𝓝 (0 ^ (1 + δ))) :=
      hslim.rpow_const (Or.inr (by linarith))
    rw [Real.zero_rpow (by linarith)] at h1
    simpa using h1.const_mul (16 * Φ * K * Cu * M)
  have hsum : ∀ k, ∑ i, A i (∫ x, (χ k x * fderiv ℝ φ x (e i)) • u x) +
      ∑ i, A i (∫ x, (φ x * fderiv ℝ (χ k) x (e i)) • u x) = 0 := by
    intro k
    rw [← Finset.sum_add_distrib, ← hH k]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add, hsplit]
  have hT1 : Tendsto (fun k => ∑ i, A i (∫ x, (χ k x * fderiv ℝ φ x (e i)) • u x)) atTop
      (𝓝 (∑ i, A i (∫ x, fderiv ℝ φ x (e i) • u x))) :=
    tendsto_finsetSum _ fun i _ => ((A i).continuous.tendsto _).comp (hlim_w i)
  have hT2 : Tendsto (fun k => ∑ i, A i (∫ x, (φ x * fderiv ℝ (χ k) x (e i)) • u x)) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      ((A i).continuous.tendsto _).comp (hlim_e i)
    simpa using this
  have := hT1.add hT2
  have h0 : Tendsto (fun k => ∑ i, A i (∫ x, (χ k x * fderiv ℝ φ x (e i)) • u x) +
      ∑ i, A i (∫ x, (φ x * fderiv ℝ (χ k) x (e i)) • u x)) atTop (𝓝 0) := by
    simp only [hsum]; exact tendsto_const_nhds
  have := tendsto_nhds_unique this h0
  simpa using this

end EinsteinSmallDiameter.Existence
