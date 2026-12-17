import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux3
import EinsteinSmallDiameter.Approx.Phi1RefReading
import EinsteinSmallDiameter.Approx.AtlasPartsAux3
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux6b

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

/-!
# Helpers for `ShellBoundsLeavesLoc.lean`, part 4: `sblo_pointwise'`

The hypotheses `0 ≤ K`, `0 ≤ e` on `K`, `e` are needed, and
`hi ≤ 2 r_c` is needed for the uniform reference reading `phiProdX_refPhi`.
Proof: reference chart `refChart'` at a small sub-ball viewed as a `CoreAdmB` chart (`sblo_pw_chart`), `sblo_ccs_ball_aux`,
naturality and homogeneity of `formNorm`, and `sblo_formNorm_le` (frame bound; `Alt k = 0` for `k > 7`).
-/


namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- operator norm of the frame inverse from the metric lower bound, and the resulting bound of `formNorm`. -/
theorem sblo_formNorm_le {w : Alt 3} {A : ℝ} (hA : 0 < A)
    (hm : ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2) {k : ℕ} (η : Alt k) :
    formNorm w η ≤ (max 1 (Real.sqrt A)) ^ 7 * ‖η‖ := by
  set c : ℝ := max 1 (Real.sqrt A) with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  by_cases hk : 7 < k
  · have h0 : η = 0 := by
      ext v; exact GrpF.alt_vanish_E7 hk η v
    subst h0
    unfold formNorm
    have : pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (0 : Alt k) = 0 := by ext v; rfl
    rw [this, norm_zero]; positivity
  · have hsymm : ‖(((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)‖ ≤ c := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun u => ?_
      have h1 := hm ((frame w).symm u)
      simp only [ContinuousLinearEquiv.apply_symm_apply] at h1
      have h2 : ‖(frame w).symm u‖ ^ 2 ≤ A * ‖u‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1 hA.le
        rwa [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul] at this
      have h3 : ‖(frame w).symm u‖ ≤ Real.sqrt A * ‖u‖ := by
        rw [← Real.sqrt_sq (norm_nonneg ((frame w).symm u)), ← Real.sqrt_sq (norm_nonneg u),
          ← Real.sqrt_mul hA.le]
        exact Real.sqrt_le_sqrt h2
      calc _ ≤ Real.sqrt A * ‖u‖ := h3
        _ ≤ c * ‖u‖ := by gcongr; exact le_max_right _ _
    unfold formNorm
    have h4 := ContinuousAlternatingMap.norm_compContinuousLinearMap_le η
      (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
    simp only [Fintype.card_fin] at h4
    calc ‖pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η‖
        ≤ ‖η‖ * ‖(((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)‖ ^ k := h4
      _ ≤ ‖η‖ * c ^ k := by gcongr
      _ ≤ ‖η‖ * c ^ 7 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc1 (by omega)) (norm_nonneg _)
      _ = c ^ 7 * ‖η‖ := mul_comm _ _


theorem sblo_mfderiv_congr {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]
    {f₁ f : E7 → M} {x : E7} (h : f₁ =ᶠ[𝓝 x] f) :
    @Eq (E7 →L[ℝ] E7) (mfderiv 𝓘₇ 𝓘₇ f₁ x) (mfderiv 𝓘₇ 𝓘₇ f x) := by
  rw [h.mfderiv_eq]; ext v; rfl

theorem sblo_reading_congr {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]
    {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ M ℝ k) {f₁ f : E7 → M} {x : E7} (h : f₁ =ᶠ[𝓝 x] f) :
    chartReading f₁ om x = chartReading f om x := by
  have e : om (f₁ x) = om (f x) := by rw [h.self_of_nhds]
  unfold chartReading
  exact congrArg₂ pullAlt (sblo_mfderiv_congr h) e

theorem sblo_reading_val_on {Z : Type} [TopologicalSpace Z] [ChartedSpace E7 Z] [IsManifold 𝓘₇ ∞ Z]
    (U₀ : TopologicalSpace.Opens Z) {k : ℕ} (φh : TauCeti.RoughForm 𝓘₇ Z ℝ k) (Φ : E7 → U₀)
    (hΦ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φ (ball 0 1)) {y : E7} (hy : y ∈ ball (0 : E7) 1) :
    chartReading (Subtype.val ∘ Φ) φh y = chartReading Φ (fun q : U₀ ↦ φh q.1) y ∧
    @Eq (E7 →L[ℝ] E7) (mfderiv 𝓘₇ 𝓘₇ (Subtype.val ∘ Φ) y) (mfderiv 𝓘₇ 𝓘₇ Φ y) := by
  have h1 : MDifferentiableAt 𝓘₇ 𝓘₇ (Subtype.val : U₀ → Z) (Φ y) :=
    (contMDiff_subtypeVal (I := 𝓘₇) (n := ∞) (U := U₀)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘₇ 𝓘₇ Φ y :=
    (hΦ.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  have h3 : @Eq (E7 →L[ℝ] E7) (mfderiv 𝓘₇ 𝓘₇ (Subtype.val ∘ Φ) y) (mfderiv 𝓘₇ 𝓘₇ Φ y) := by
    rw [mfderiv_comp y h1 h2]
    ext v
    exact TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘₇) (Φ y) _
  refine ⟨?_, h3⟩
  unfold chartReading
  rw [h3]
  rfl


/-- A dilated, globally smooth copy of a chart that is smooth only on the unit ball. -/
theorem sblo_dil_chart2 {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]
    (Φ : E7 → M) (hΦ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φ (ball 0 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ Φt : E7 → M, ContMDiff 𝓘₇ 𝓘₇ ∞ Φt ∧ (∀ p ∈ ball (0 : E7) 1, Φt p = Φ (t • p)) ∧
      (∀ p ∈ ball (0 : E7) 1, @Eq (E7 →L[ℝ] E7) (mfderiv 𝓘₇ 𝓘₇ Φt p)
        ((mfderiv 𝓘₇ 𝓘₇ Φ (t • p)).comp (t • ContinuousLinearMap.id ℝ E7))) ∧
      ∀ {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ M ℝ k), ∀ p ∈ ball (0 : E7) 1,
        chartReading Φt om p = t ^ k • chartReading Φ om (t • p) := by
  have hR1 : 1 < (1 + t⁻¹) / 2 := by
    have : 1 < t⁻¹ := (one_lt_inv₀ ht0).2 ht1
    linarith
  have htR : t * ((1 + t⁻¹) / 2) < 1 := by
    have : t * ((1 + t⁻¹) / 2) = (t + 1) / 2 := by field_simp
    rw [this]; linarith
  let β : ContDiffBump (0 : E7) := ⟨1, (1 + t⁻¹) / 2, one_pos, hR1⟩
  set σ : E7 → E7 := fun v => (t * β v) • v with hσ
  have hσs : ContDiff ℝ ∞ σ := (contDiff_const.mul β.contDiff).smul contDiff_id
  have hσb : ∀ v, σ v ∈ ball (0 : E7) 1 := by
    intro v
    rw [mem_ball_zero_iff]
    show ‖(t * β v) • v‖ < 1
    by_cases hv : ‖v‖ < (1 + t⁻¹) / 2
    · rw [norm_smul, Real.norm_of_nonneg (by have := β.nonneg (x := v); positivity)]
      calc t * β v * ‖v‖ ≤ t * 1 * ‖v‖ := by
            have := β.le_one (x := v); have := β.nonneg (x := v); gcongr
        _ ≤ t * 1 * ((1 + t⁻¹) / 2) := by gcongr
        _ < 1 := by simpa using htR
    · have : β v = 0 := β.zero_of_le_dist (by simpa [dist_zero_right] using not_lt.1 hv)
      simp [hσ, this]
  have hσeq : ∀ p ∈ ball (0 : E7) 1, σ =ᶠ[𝓝 p] fun v => t • v := by
    intro p hp
    have := β.eventuallyEq_one_of_mem_ball (by simpa using hp)
    filter_upwards [this] with v hv
    simp [hσ, hv]
  refine ⟨Φ ∘ σ, ?_, ?_, ?_, ?_⟩
  · exact hΦ.comp_contMDiff (contMDiff_iff_contDiff.2 hσs) hσb
  · intro p hp
    simp [Function.comp, (hσeq p hp).self_of_nhds]
  · intro p hp
    have hσp : σ p = t • p := (hσeq p hp).self_of_nhds
    have hmem : t • p ∈ ball (0 : E7) 1 := by rw [← hσp]; exact hσb p
    have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (σ p) := by
      rw [hσp]
      exact (hΦ.contMDiffAt (isOpen_ball.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hσd : MDifferentiableAt 𝓘₇ 𝓘₇ σ p := (contMDiff_iff_contDiff.2 hσs).mdifferentiableAt (by simp)
    have hc := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) p hΦd hσd
    have hfd : fderiv ℝ σ p = t • ContinuousLinearMap.id ℝ E7 := by
      rw [(hσeq p hp).fderiv_eq]
      exact ((hasFDerivAt_id p).const_smul t).fderiv
    have hmf : mfderiv 𝓘₇ 𝓘₇ σ p = t • ContinuousLinearMap.id ℝ E7 := by
      rw [mfderiv_eq_fderiv]; exact hfd
    have h1 : @Eq (E7 →L[ℝ] E7) (mfderiv 𝓘₇ 𝓘₇ (Φ ∘ σ) p)
        ((mfderiv 𝓘₇ 𝓘₇ Φ (σ p)).comp (mfderiv 𝓘₇ 𝓘₇ σ p)) := hc
    have h2 : @Eq (E7 →L[ℝ] E7) ((mfderiv 𝓘₇ 𝓘₇ Φ (σ p)).comp (mfderiv 𝓘₇ 𝓘₇ σ p))
        ((mfderiv 𝓘₇ 𝓘₇ Φ (t • p)).comp (t • ContinuousLinearMap.id ℝ E7)) := by
      rw [hmf]
      exact congrArg (fun L : E7 →L[ℝ] E7 => L.comp (t • ContinuousLinearMap.id ℝ E7))
        (mfderiv_congr_point hσp)
    exact h1.trans h2
  · intro k om p hp
    have hσp : σ p = t • p := (hσeq p hp).self_of_nhds
    have hmem : t • p ∈ ball (0 : E7) 1 := by rw [← hσp]; exact hσb p
    have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (σ p) := by
      rw [hσp]
      exact (hΦ.contMDiffAt (isOpen_ball.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hσd : MDifferentiableAt 𝓘₇ 𝓘₇ σ p := (contMDiff_iff_contDiff.2 hσs).mdifferentiableAt (by simp)
    have hc := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) p hΦd hσd
    have hfd : fderiv ℝ σ p = t • ContinuousLinearMap.id ℝ E7 := by
      rw [(hσeq p hp).fderiv_eq]
      exact ((hasFDerivAt_id p).const_smul t).fderiv
    have hmf : mfderiv 𝓘₇ 𝓘₇ σ p = t • ContinuousLinearMap.id ℝ E7 := by
      rw [mfderiv_eq_fderiv]; exact hfd
    unfold chartReading
    rw [hc, hmf]
    simp only [Function.comp]
    rw [hσp]
    exact sblo_pullAlt_comp_smul _ _ _



open Classical in
/-- A reference chart `Ψ` (smooth on the unit ball, `Ψ 0 = q`) restricted to a small sub-ball and viewed as a chart of the
core cover: a `CoreAdmB` chart at scale `t s₀`, whose readings at `0` are `t^k` times the readings through `Ψ`. -/
theorem sblo_pw_chart (I : ConstructionInput) {lo hi : ℝ} (hhi : hi ≤ I.P.r1)
    (Ψ : E7 → E3 × I.AH.Y) (hΨ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1)) (q : CoreCover I.P I.AH)
    (h0 : Ψ 0 = q.1) (hlo : lo < I.P.gs * I.AH.r q.1.2) (hhq : I.P.gs * I.AH.r q.1.2 < hi)
    {s0 A₀ : ℝ} (hs0 : 0 < s0) (hs0q : s0 ≤ max I.P.gs (I.P.gs * I.AH.r q.1.2))
    (href : RefPhi (phiProdX I.P I.AH) Ψ s0 A₀) :
    ∃ (Φ : E7 → CoreCover I.P I.AH) (t : ℝ), 0 < t ∧ CoreAdmB I lo hi Φ (t * s0) A₀ ∧
      ∃ D : E7 →L[ℝ] E7, (D : E7 →L[ℝ] E7) = @id (E7 →L[ℝ] E7) (mfderiv 𝓘₇ 𝓘₇ Ψ 0) ∧
        ∀ {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ k),
          chartReading Φ om 0 = t ^ k • pullAlt D (om q) := by
  set U : Set (E3 × I.AH.Y) := {x | lo < I.P.gs * I.AH.r x.2 ∧ I.P.gs * I.AH.r x.2 < hi ∧
    s0 / 2 < max I.P.gs (I.P.gs * I.AH.r x.2)} with hU
  have hrc : Continuous fun x : E3 × I.AH.Y => I.P.gs * I.AH.r x.2 :=
    continuous_const.mul (I.AH.r_continuous.comp continuous_snd)
  have hUo : IsOpen U := by
    refine (isOpen_lt continuous_const hrc).inter ((isOpen_lt hrc continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.max hrc)))
  have hqU : q.1 ∈ U := ⟨hlo, hhq, by linarith [lt_of_lt_of_le (half_lt_self hs0) hs0q]⟩
  have hcov : ∀ x ∈ U, x ∈ (coreCoverOpens I.P I.AH : Set (E3 × I.AH.Y)) := fun x hx =>
    lt_of_lt_of_le hx.2.1 hhi
  have hcont : ContinuousAt Ψ 0 := hΨ.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hnhds : Ψ ⁻¹' U ∈ 𝓝 (0 : E7) := hcont.preimage_mem_nhds (hUo.mem_nhds (h0 ▸ hqU))
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hnhds
  set t : ℝ := min ε 1 / 2 with ht
  have ht0 : 0 < t := by positivity
  have ht12 : t ≤ 1 / 2 := by
    have : min ε 1 ≤ 1 := min_le_right _ _
    rw [ht]; linarith
  have ht1 : t < 1 := by linarith
  have hteps : t < ε := by
    have : min ε 1 ≤ ε := min_le_left _ _
    have : 0 < min ε 1 := lt_min hε one_pos
    rw [ht]; linarith
  have hmemU : ∀ p ∈ ball (0 : E7) 1, Ψ (t • p) ∈ U := by
    intro p hp
    apply hεU
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    nlinarith
  obtain ⟨Ψt, hΨt, hΨteq, hΨtd, hΨtr⟩ := sblo_dil_chart2 Ψ hΨ ht0 ht1
  set Φ : E7 → CoreCover I.P I.AH := fun v =>
    if h : Ψt v ∈ (coreCoverOpens I.P I.AH : Set (E3 × I.AH.Y)) then ⟨Ψt v, h⟩ else q with hΦ
  have hΦval : ∀ p ∈ ball (0 : E7) 1, (Φ p : E3 × I.AH.Y) = Ψt p := by
    intro p hp
    have : Ψt p ∈ (coreCoverOpens I.P I.AH : Set (E3 × I.AH.Y)) := by
      rw [hΨteq p hp]; exact hcov _ (hmemU p hp)
    simp only [hΦ, dif_pos this]
  have hΦsm : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φ (ball 0 1) := by
    rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff (coreCoverOpens I.P I.AH) Φ]
    exact hΨt.contMDiffOn.congr (fun p hp => hΦval p hp)
  have hgerm : ∀ p ∈ ball (0 : E7) 1, (Subtype.val ∘ Φ) =ᶠ[𝓝 p] Ψt := by
    intro p hp
    filter_upwards [isOpen_ball.mem_nhds hp] with v hv
    exact hΦval v hv
  -- readings of forms of the ambient space in `Φ`
  have hread : ∀ {k : ℕ} (om' : TauCeti.RoughForm 𝓘₇ (E3 × I.AH.Y) ℝ k), ∀ p ∈ ball (0 : E7) 1,
      chartReading Φ (fun q' : CoreCover I.P I.AH ↦ om' q'.1) p = t ^ k • chartReading Ψ om' (t • p) := by
    intro k om' p hp
    rw [← (sblo_reading_val_on (coreCoverOpens I.P I.AH) om' Φ hΦsm hp).1,
      sblo_reading_congr om' (hgerm p hp), hΨtr om' p hp]
  have h0mem : (0 : E7) ∈ ball (0 : E7) 1 := mem_ball_self one_pos
  have hφeq : phiProd I.P I.AH = fun q' : CoreCover I.P I.AH ↦ phiProdX I.P I.AH q'.1 :=
    funext fun q' => phiProd_eq_X I.P I.AH q'
  obtain ⟨hcd, hhol, hpm⟩ := href
  have hscale : ∀ {k : ℕ} (X : Alt k), (t * s0)⁻¹ ^ k • t ^ k • X = s0⁻¹ ^ k • X := by
    intro k X
    rw [smul_smul]; congr 1
    rw [mul_inv, mul_pow, mul_comm, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, one_mul]
  have hrd : ∀ p ∈ ball (0 : E7) 1, (t * s0)⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p =
      s0⁻¹ ^ 3 • chartReading Ψ (phiProdX I.P I.AH) (t • p) := by
    intro p hp
    rw [hφeq, hread (phiProdX I.P I.AH) p hp, hscale]
  have hmemb : ∀ p ∈ ball (0 : E7) 1, t • p ∈ ball (0 : E7) 1 := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    nlinarith
  refine ⟨Φ, t, ht0, ⟨mul_pos ht0 hs0, hΦsm, ?_, ?_, ?_, ?_⟩, mfderiv 𝓘₇ 𝓘₇ Ψ 0, rfl, ?_⟩
  · intro p hp
    obtain ⟨a, b, c⟩ := hmemU p hp
    rw [hΦval p hp, hΨteq p hp]
    exact ⟨a.le, b.le, le_trans (by nlinarith) c.le⟩
  · have e : holderENormOn 3 0 (ball 0 1) (fun p ↦ (t * s0)⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) =
        holderENormOn 3 0 (ball 0 1) (fun p ↦ (fun y ↦ s0⁻¹ ^ 3 • chartReading Ψ (phiProdX I.P I.AH) y) (t • p)) :=
      sblo_holder_congr isOpen_ball (fun p hp => hrd p hp) 3
    rw [e]
    have h1 := sblo_holder_dil_le (F := Alt 3) (fun y ↦ s0⁻¹ ^ 3 • chartReading Ψ (phiProdX I.P I.AH) y) 3 ht0 ht1.le
    exact h1.trans hhol
  · intro p hp v
    rw [hrd p hp]
    exact (hpm (t • p) (hmemb p hp)).2 v
  · intro p hp
    rw [hrd p hp]
    exact (hpm (t • p) (hmemb p hp)).1
  · intro k om
    have hΦ0 : Φ 0 = q := by
      apply Subtype.ext
      rw [hΦval 0 h0mem, hΨteq 0 h0mem, smul_zero, h0]
    have hmf1 := (sblo_reading_val_on (coreCoverOpens I.P I.AH) (phiProdX I.P I.AH) Φ hΦsm h0mem).2
    have hmf2 := sblo_mfderiv_congr (hgerm 0 h0mem)
    have hmf3 := hΨtd 0 h0mem
    have hmf4 : @Eq (E7 →L[ℝ] E7) (mfderiv 𝓘₇ 𝓘₇ Φ 0)
        ((mfderiv 𝓘₇ 𝓘₇ Ψ 0).comp (t • ContinuousLinearMap.id ℝ E7)) := by
      rw [← hmf1, hmf2, hmf3]
      exact congrArg (fun L : E7 →L[ℝ] E7 => L.comp (t • ContinuousLinearMap.id ℝ E7))
        (mfderiv_congr_point (smul_zero t))
    have e : om (Φ 0) = om q := by rw [hΦ0]
    show pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ 0) (om (Φ 0)) = t ^ k • pullAlt (mfderiv 𝓘₇ 𝓘₇ Ψ 0) (om q)
    rw [e, hmf4]
    exact sblo_pullAlt_comp_smul _ _ _


theorem sblo_pw_core (I : ConstructionInput) (hr1 : I.P.r1 = 2 * Scales.rc I.P) {A₀ : ℝ} (hA0 : 0 < A₀)
    (hφ : ∀ (q : E3 × I.AH.Y) (s : ℝ), ShellPt I q s →
      RefPhi (phiProdX I.P I.AH) (refChart' I.P I.AH q s) s A₀)
    {K : ℝ → ℝ} {lo hi : ℝ} {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ k) {j : ℕ} {e : ℝ}
    (hK : ∀ A, 0 ≤ K A) (he : 0 ≤ e) (hhi : hi ≤ 2 * Scales.rc I.P) (hccs : CoreChartSmall I K lo hi om j e)
    (q : CoreCover I.P I.AH) (hlo : lo < I.P.gs * I.AH.r q.1.2) (hhq : I.P.gs * I.AH.r q.1.2 < hi) :
    formNorm (atPoint (phiProd I.P I.AH) q) (atPoint om q) ≤ (max 1 (Real.sqrt A₀)) ^ 7 * (K A₀ * e) := by
  set s0 := max I.P.gs (I.P.gs * I.AH.r q.1.2) with hs0def
  have hs0 : 0 < s0 := lt_max_of_lt_left I.P.gs_pos
  have hsp : ShellPt I q.1 s0 := ⟨hs0, by linarith, le_rfl⟩
  have hRP := hφ q.1 s0 hsp
  obtain ⟨h0, hΨ, hinv⟩ := refChart'_props I.P I.AH q.1 hs0 (le_refl s0)
  obtain ⟨Φ, t, ht0, hadm, D, hD, hrd⟩ := sblo_pw_chart I (lo := lo) (hi := hi) (by linarith) _ hΨ q h0 hlo hhq
    hs0 (le_refl s0) hRP
  have hb := sblo_ccs_ball_aux I hccs Φ (t * s0) A₀ hadm
  have h00 : (0 : E7) ∈ ball (0 : E7) 1 := mem_ball_self one_pos
  have hnorm : ‖(t * s0)⁻¹ ^ k • chartReading Φ om 0‖ ≤ K A₀ * e := by
    have h1 := apa_enorm_le_holder j 0 (s := ball 0 1) (fun p => (t * s0)⁻¹ ^ k • chartReading Φ om p) h00
    have h2 := h1.trans hb
    rwa [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hK _) he)] at h2
  obtain ⟨eL0, heL0⟩ := hinv
  let eL : E7 ≃L[ℝ] E7 := eL0
  have heL : (eL : E7 →L[ℝ] E7) = @id (E7 →L[ℝ] E7) (mfderiv 𝓘₇ 𝓘₇ (refChart' I.P I.AH q.1 s0) 0) := heL0
  have hDe : D = (eL : E7 →L[ℝ] E7) := by rw [hD]; exact heL.symm
  have hscale : ∀ {m : ℕ} (X : Alt m), (t * s0)⁻¹ ^ m • t ^ m • X = s0⁻¹ ^ m • X := by
    intro m X
    rw [smul_smul]; congr 1
    rw [mul_inv, mul_pow, mul_comm, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, one_mul]
  -- the form `η₀`
  have hη : (t * s0)⁻¹ ^ k • chartReading Φ om 0 = s0⁻¹ ^ k • pullAlt (eL : E7 →L[ℝ] E7) (om q) := by
    rw [hrd om, hDe, hscale]
  rw [hη] at hnorm
  -- the reading of `φ_prod`
  obtain ⟨-, -, hpm⟩ := hRP
  obtain ⟨hw0, hm0⟩ := hpm 0 h00
  have hφq : phiProd I.P I.AH q = phiProdX I.P I.AH q.1 := phiProd_eq_X I.P I.AH q
  have heL' : @Eq (E7 →L[ℝ] E7) (mfderiv 𝓘₇ 𝓘₇ (refChart' I.P I.AH q.1 s0) 0) (eL : E7 →L[ℝ] E7) := heL.symm
  have hread0 : chartReading (refChart' I.P I.AH q.1 s0) (phiProdX I.P I.AH) 0 =
      pullAlt (eL : E7 →L[ℝ] E7) (phiProd I.P I.AH q) := by
    have e1 : phiProdX I.P I.AH (refChart' I.P I.AH q.1 s0 0) = phiProd I.P I.AH q := by
      rw [h0, hφq]
    exact congrArg₂ pullAlt heL' e1
  have hw0' : IsPositive (s0⁻¹ ^ 3 • pullAlt (eL : E7 →L[ℝ] E7) (phiProd I.P I.AH q)) := by
    rw [← hread0]; exact hw0
  have hm0' : ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
      ‖frame (s0⁻¹ ^ 3 • pullAlt (eL : E7 →L[ℝ] E7) (phiProd I.P I.AH q)) v‖ ^ 2 := by
    intro v; rw [← hread0]; exact hm0 v
  have hpos := apa_phiProd_pos I.P I.AH q
  have e1 : formNorm (phiProd I.P I.AH q) (om q) =
      formNorm (pullAlt (eL : E7 →L[ℝ] E7) (phiProd I.P I.AH q)) (pullAlt (eL : E7 →L[ℝ] E7) (om q)) :=
    (bfA_formNorm_natural hpos eL (om q)).symm
  have e2 : pullAlt (eL : E7 →L[ℝ] E7) (phiProd I.P I.AH q) =
      s0 ^ 3 • (s0⁻¹ ^ 3 • pullAlt (eL : E7 →L[ℝ] E7) (phiProd I.P I.AH q)) := by
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow, one_smul]
  have e3 : pullAlt (eL : E7 →L[ℝ] E7) (om q) =
      s0 ^ k • (s0⁻¹ ^ k • pullAlt (eL : E7 →L[ℝ] E7) (om q)) := by
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow, one_smul]
  have e4 : formNorm (s0 ^ 3 • (s0⁻¹ ^ 3 • pullAlt (eL : E7 →L[ℝ] E7) (phiProd I.P I.AH q)))
      (s0 ^ k • (s0⁻¹ ^ k • pullAlt (eL : E7 →L[ℝ] E7) (om q))) =
      formNorm (s0⁻¹ ^ 3 • pullAlt (eL : E7 →L[ℝ] E7) (phiProd I.P I.AH q))
        (s0⁻¹ ^ k • pullAlt (eL : E7 →L[ℝ] E7) (om q)) := by
    rw [bfA_formNorm_smul_right, bfA_formNorm_scale hw0' hs0, abs_of_pos (pow_pos hs0 k), ← mul_assoc,
      ← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow, one_mul]
  have e5 : formNorm (phiProd I.P I.AH q) (om q) =
      formNorm (s0⁻¹ ^ 3 • pullAlt (eL : E7 →L[ℝ] E7) (phiProd I.P I.AH q))
        (s0⁻¹ ^ k • pullAlt (eL : E7 →L[ℝ] E7) (om q)) := by
    rw [e1]
    conv_lhs => rw [e2, e3]
    exact e4
  show formNorm (phiProd I.P I.AH q) (om q) ≤ _
  rw [e5]
  exact (sblo_formNorm_le hA0 hm0' _).trans (mul_le_mul_of_nonneg_left hnorm (by positivity))

theorem sblo_pointwise' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (A₀ C₀ N₀ : ℝ), 0 ≤ C₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ {K : ℝ → ℝ} {lo hi : ℝ} {k : ℕ}
      (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover (Is N).P (Is N).AH) ℝ k) {j : ℕ} {e : ℝ},
      (∀ A, 0 ≤ K A) → 0 ≤ e → hi ≤ 2 * Scales.rc (Is N).P →
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om → CoreChartSmall (Is N) K lo hi om j e →
      ∀ q : CoreCover (Is N).P (Is N).AH, lo < (Is N).P.gs * (Is N).AH.r q.1.2 →
        (Is N).P.gs * (Is N).AH.r q.1.2 < hi →
        formNorm (atPoint (phiProd (Is N).P (Is N).AH) q) (atPoint om q) ≤ C₀ * (K A₀ * e) := by
  obtain ⟨A₀, hA0, hφ⟩ := phiProdX_refPhi hI hY
  refine ⟨A₀, (max 1 (Real.sqrt A₀)) ^ 7, 0, by positivity, fun N _ K lo hi k om j e hK he hhi _ hccs q hlo hhq => ?_⟩
  have hr1 : (Is N).P.r1 = 2 * Scales.rc (Is N).P := by rw [hI.r1_eq N]; unfold Scales.rc; ring
  exact sblo_pw_core (Is N) hr1 hA0 (fun q' s hs => hφ N q' s hs) om hK he hhi hccs q hlo hhq

end Approx
end EinsteinSmallDiameter
