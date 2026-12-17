import EinsteinSmallDiameter.Existence.BlowupReadingsK
import EinsteinSmallDiameter.Existence.BlowupCoreStepsAux2
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Core blow-up, split 1: the core charts and the intrinsic forms

The core limit is built PER CHART. Notation: `c_{t₀,y} = coreChart chartY t₀ y : ℝ⁷ → ℝ³ × Y`,
`q ↦ (t₀ + tProj q, chartY y (wProj q))`; the centred chart at `q ∈ ℝ³ × Y` is `c_{q.1,q.2}`
(`c_{q.1,q.2} 0 = q` by `chartY_zero`). Readings `coreRdK S η n t₀ y = w(x_n)⁻¹ρ(x_n)⁻ᵏ (Ψ_n ∘ c_{t₀,y})^*η_n`.
`coreFormK S η n` is the `k`-form on `ℝ³ × Y` whose value at `q` is the reading in the centred chart at
`0`, transported by the inverse differential: by `bcs1_natural` its reading in EVERY core chart is the
rescaled reading (eventually in `n`, for a fixed chart). Only the fields of `CoreModel` are used about
`chartY` (smooth, `chartY y 0 = y`, invertible differential at `0`); no uniformity in `y`.

Lemmas (all with plans): `bcs1_chartY_smooth`, `bcs1_chartY_inv`, `bcs1_centred_open`,
`bcs1_transition`, `bcs1_cover`, `bcs1_eventually_inside`, `bcs1_natural`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- The rescaled reading of the `k`-form `η n` in the core chart `(t₀, y)` of the `n`-th member. -/
noncomputable def coreRdK {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x)
    {k : ℕ} (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (n : ℕ)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y) : E7 → Alt k :=
  rescReadK (D (i n)) δ (x n) k (fun q => S.Ψ n (t₀ + tProj q) (H.models.chartY y (wProj q))) (η n)

/-- The intrinsic rescaled form on `ℝ³ × Y`: at `q`, the reading in the centred chart at `0`,
composed with the inverse of the differential of that chart at `0` (`ContinuousLinearMap.inverse`;
the differential is invertible by `bcs1_chartY_inv`). -/
noncomputable def coreFormK {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) {k : ℕ} (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (n : ℕ) :
    TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ k := fun q =>
  (coreRdK S η n q.1 q.2 0).compContinuousLinearMap
    (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) 0).inverse

/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_chartY_smooth {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (y : H.Yc.ah.Y) :
    ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (H.models.chartY y) := by
  have := (S.m 0).chartY_smooth y
  rwa [S.hY 0] at this

/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_chartY_inv {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (y : H.Yc.ah.Y) :
    H.models.chartY y 0 = y ∧
      (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (H.models.chartY y) 0).IsInvertible := by
  have h1 := (S.m 0).chartY_zero y
  have h2 := (S.m 0).chartY_inv y
  rw [S.hY 0] at h1 h2
  exact ⟨h1, h2⟩

/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_eventually_inside (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y) :
    ∀ᶠ n in atTop, ‖t₀‖ ≤ H.models.R (i n) ∧ H.Yc.ah.r y ≤ H.models.R (i n) ∧
      ∀ p ∈ ball (0 : E7) (1 / 2),
        ‖(coreChart H.models.chartY t₀ y p).1‖ ≤ H.models.R (i n) ∧
          H.Yc.ah.r (coreChart H.models.chartY t₀ y p).2 ≤ H.models.R (i n) := by
  have hR : Tendsto (fun n => H.models.R (i n)) atTop atTop := H.models.hR.comp hi
  have hcont : Continuous (fun p : E7 => H.Yc.ah.r (H.models.chartY y (wProj p))) :=
    H.Yc.ah.r_continuous.comp
      (((bcs1a_chartY_smooth S y).continuous).comp wProj.continuous)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E7) 1).exists_bound_of_continuousOn
    hcont.continuousOn
  filter_upwards [hR.eventually_ge_atTop (‖t₀‖ + ‖(tProj : E7 →L[ℝ] E3)‖), hR.eventually_ge_atTop (H.Yc.ah.r y),
    hR.eventually_ge_atTop C] with n h1 h2 h3
  refine ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h1, h2, fun p hp => ?_⟩
  have hp1 : ‖p‖ < 1 / 2 := by simpa using hp
  refine ⟨?_, ?_⟩
  · calc ‖(coreChart H.models.chartY t₀ y p).1‖ = ‖t₀ + tProj p‖ := rfl
      _ ≤ ‖t₀‖ + ‖tProj p‖ := norm_add_le _ _
      _ ≤ ‖t₀‖ + ‖(tProj : E7 →L[ℝ] E3)‖ := by
        have h := (tProj : E7 →L[ℝ] E3).le_opNorm p
        have : ‖(tProj : E7 →L[ℝ] E3)‖ * ‖p‖ ≤ ‖(tProj : E7 →L[ℝ] E3)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) (by linarith)
        linarith
      _ ≤ _ := h1
  · have := hC p (by simp; linarith)
    have h4 : ‖H.Yc.ah.r (H.models.chartY y (wProj p))‖ ≤ C := this
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h4).trans h3)


/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_isLocalDiffeo {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    {Φ : E7 → N} (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {p : E7} (hp : (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible) :
    IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ Φ p := by
  obtain ⟨e, he⟩ := hp
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := univ) hΦ.contMDiffOn isOpen_univ
    (mem_univ p) BoundarylessManifold.isInteriorPoint (by simp) (e := e) he

/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_inv_nhds {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    {Φ : E7 → N} (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {p : E7} (hp : (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible) :
    ∃ r > 0, ∀ p' ∈ ball p r, (mfderiv 𝓘₇ 𝓘₇ Φ p').IsInvertible := by
  have h := (bcs1a_isLocalDiffeo hΦ hp).eventually
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  exact ⟨r, hr, fun p' hp' => (hb p' hp').isInvertible_mfderiv (by simp)⟩


/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_exists_chart {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    (q : N) : ∃ Φ : E7 → N, ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧ Φ 0 = q ∧ (mfderiv 𝓘₇ 𝓘₇ Φ 0).IsInvertible := by
  set c := extChartAt 𝓘₇ q q with hc
  have hopen : IsOpen (extChartAt 𝓘₇ q).target := isOpen_extChartAt_target q
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen c (mem_extChartAt_target q)
  set h : E7 → ℝ := fun v => (1 + ‖v‖ ^ 2)⁻¹ with hh
  have hhs : ContDiff ℝ ∞ h :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).inv (fun v => by positivity)
  set ψ : E7 → E7 := fun v => c + (ε / 2) • (h v • v) with hψ
  have hψs : ContDiff ℝ ∞ ψ :=
    contDiff_const.add ((hhs.smul contDiff_id).const_smul (ε / 2))
  have hψ0 : ψ 0 = c := by simp [hψ]
  have hψd : HasFDerivAt ψ ((ε / 2) • (ContinuousLinearMap.id ℝ E7)) 0 := by
    have h1 : HasFDerivAt h (fderiv ℝ h 0) 0 := (hhs.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 := (h1.smul (hasFDerivAt_id (0 : E7)))
    have h3 := (h2.const_smul (ε / 2)).const_add c
    have h0 : h 0 = 1 := by simp [hh]
    have h3' : HasFDerivAt ψ _ 0 := h3
    refine h3'.congr_fderiv ?_
    ext v
    simp [h0]
  have hψinv : (mfderiv 𝓘₇ 𝓘₇ ψ 0).IsInvertible := by
    rw [mfderiv_eq_fderiv, hψd.fderiv]
    have hne : (ε / 2) ≠ 0 := by positivity
    exact ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 (ε / 2) hne), by ext x; rfl⟩
  have hψm : ContMDiff 𝓘₇ 𝓘₇ ∞ ψ := hψs.contMDiff
  have hmem : ∀ v, ψ v ∈ (extChartAt 𝓘₇ q).target := by
    intro v
    apply hball
    rw [mem_ball_iff_norm]
    have : ψ v - c = (ε / 2) • (h v • v) := by simp [hψ]
    rw [this, norm_smul, norm_smul]
    have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
    have hn : ‖h v‖ * ‖v‖ ≤ 1 := by
      rw [hh]; simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
      rw [inv_mul_le_iff₀ hpos]; nlinarith [sq_nonneg (‖v‖ - 1)]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε / 2)]
    nlinarith
  have hsm : ContMDiff 𝓘₇ 𝓘₇ ∞ ((extChartAt 𝓘₇ q).symm ∘ ψ) :=
    (contMDiffOn_extChartAt_symm q).comp_contMDiff hψm hmem
  have h0 : ((extChartAt 𝓘₇ q).symm ∘ ψ) 0 = q := by
    simp only [Function.comp, hψ0, hc]
    exact (extChartAt 𝓘₇ q).left_inv (mem_extChartAt_source q)
  have h1 : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ ψ 0 := bcs1a_isLocalDiffeo hψm hψinv
  have hz : c ∈ interior (extChartAt 𝓘₇ q).target := by
    rw [hopen.interior_eq]; exact mem_extChartAt_target q
  have h2 : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (extChartAt 𝓘₇ q).symm c :=
    TauCeti.isLocalDiffeomorphAt_extChartAt_symm (n := ∞) hz
  rw [← hψ0] at h2
  have h3 : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ ((extChartAt 𝓘₇ q).symm ∘ ψ) 0 := IsLocalDiffeomorphAt.comp (hf := h1) (hg := h2)
  have h4 := h3.isInvertible_mfderiv (n := ∞) (by simp)
  exact ⟨_, hsm, h0, h4⟩


/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_coreChart_smooth' {AH : AtiyahHitchinData} (chartY : AH.Y → E4 → AH.Y)
    (hs : ∀ y, ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (chartY y))
    (t₀ : EuclideanSpace ℝ (Fin 3)) (y : AH.Y) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (coreChart chartY t₀ y) := by
  intro p
  have hsm := hs y (wProj p)
  have hcont : ContinuousAt (coreChart chartY t₀ y) p := by
    have h1 : Continuous (chartY y) := (hs y).continuous
    have : Continuous (coreChart chartY t₀ y) :=
      Continuous.prodMk (continuous_const.add tProj.continuous) (h1.comp wProj.continuous)
    exact this.continuousAt
  have hMd : ContDiffAt ℝ ∞ (fun v : E4 => chartAt E4 (chartY y (wProj p)) (chartY y v)) (wProj p) := by
    have h := (contMDiffAt_iff.1 hsm).2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, extChartAt, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id_eq, ModelWithCorners.range_eq_univ,
      contDiffWithinAt_univ] at h
    exact h
  have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × AH.Y) (H := E7)
    (coreChart chartY t₀ y p)
  have hw : ∀ z : E7, writtenInExtChartAt 𝓘₇ 𝓘₇ p (coreChart chartY t₀ y) z =
      e37 (t₀ + tProj z, chartAt E4 (chartY y (wProj p)) (chartY y (wProj z))) := by
    intro z
    simp only [writtenInExtChartAt, Function.comp]
    rw [hq]
    simp [coreChart, chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace,
      extChartAt_model_space_eq_id]
  refine contMDiffAt_iff.2 ⟨hcont, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have : writtenInExtChartAt 𝓘₇ 𝓘₇ p (coreChart chartY t₀ y) =
      fun z : E7 => e37 (t₀ + tProj z, chartAt E4 (chartY y (wProj p)) (chartY y (wProj z))) :=
    funext hw
  change ContDiffAt ℝ ∞ (writtenInExtChartAt 𝓘₇ 𝓘₇ p (coreChart chartY t₀ y)) _
  rw [this]
  have h1 : ContDiffAt ℝ ∞ (fun z : E7 => (t₀ + tProj z,
      chartAt E4 (chartY y (wProj p)) (chartY y (wProj z)))) (extChartAt 𝓘₇ p p) := by
    have : extChartAt 𝓘₇ p p = p := by simp [extChartAt_model_space_eq_id]
    rw [this]
    exact (contDiffAt_const.add tProj.contDiff.contDiffAt).prodMk (hMd.comp p wProj.contDiff.contDiffAt)
  exact (e37.contDiff.contDiffAt).comp _ h1


/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_proj_inj (w : E7) (h1 : tProj w = 0) (h2 : wProj w = 0) : w = 0 := by
  have ht : ∀ j : Fin 3, E7.coord (![1, 2, 3] j) w = 0 := fun j => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h1
    simpa [tProj] using this
  have hw : ∀ j : Fin 4, E7.coord (![0, 4, 5, 6] j) w = 0 := fun j => by
    have e : (wProj w).ofLp j = E7.coord (![0, 4, 5, 6] j) w := rfl
    have : (wProj w).ofLp j = 0 := by rw [h2]; rfl
    rwa [e] at this
  ext i
  fin_cases i
  · simpa using hw 0
  · simpa using ht 0
  · simpa using ht 1
  · simpa using ht 2
  · simpa using hw 1
  · simpa using hw 2
  · simpa using hw 3


/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_coreChart_zero {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y)
    (hz : H.models.chartY y 0 = y)
    (hinv : (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (H.models.chartY y) 0).IsInvertible) :
    coreChart H.models.chartY t₀ y 0 = (t₀, y) ∧
      (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY t₀ y) 0).IsInvertible := by
  refine ⟨by simp [coreChart, hz], ?_⟩
  have hD : ∀ w, mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY t₀ y) 0 w =
      e37 (tProj w, (show E4 →L[ℝ] E4 from mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (H.models.chartY y) 0) (wProj w)) := by
    intro w
    have := bcsb_mfderiv_coreChart H.Yc (S.m 0) t₀ y 0 w
    rw [S.hY 0, map_zero] at this
    exact this
  obtain ⟨eM, heM⟩ := hinv
  have hinj : Function.Injective (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY t₀ y) 0 :
      E7 →L[ℝ] E7) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [hD] at hw
    have h0 := e37.injective (hw.trans (map_zero e37).symm)
    have h1 : tProj w = 0 := congrArg Prod.fst h0
    have h2 : (show E4 →L[ℝ] E4 from mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (H.models.chartY y) 0) (wProj w) = 0 :=
      congrArg Prod.snd h0
    rw [← heM] at h2
    have h3 : wProj w = 0 := eM.injective (h2.trans (map_zero eM).symm)
    exact bcs1a_proj_inj w h1 h3
  refine ⟨(LinearMap.linearEquivOfInjective (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY t₀ y) 0 :
      E7 →L[ℝ] E7).toLinearMap hinj rfl).toContinuousLinearEquiv, ?_⟩
  ext w
  exact LinearMap.linearEquivOfInjective_apply hinj rfl w



/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_coreChart_smooth {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (coreChart H.models.chartY t₀ y) :=
  bcs1a_coreChart_smooth' H.models.chartY (fun y => bcs1a_chartY_smooth S y) t₀ y

/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_coreChart_zero2 {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y) :
    coreChart H.models.chartY t₀ y 0 = (t₀, y) ∧
      (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY t₀ y) 0).IsInvertible :=
  bcs1a_coreChart_zero S t₀ y (bcs1a_chartY_inv S y).1 (bcs1a_chartY_inv S y).2

/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_centred_open {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (q : E3 × H.Yc.ah.Y) :
    ∃ r₀ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀,
      {q' | ∃ p ∈ ball (0 : E7) r, coreChart H.models.chartY q.1 q.2 p = q' ∧
        (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) p).IsInvertible} ∈ 𝓝 q := by
  have hsm := bcs1a_coreChart_smooth S q.1 q.2
  obtain ⟨hz, hinv⟩ := bcs1a_coreChart_zero2 S q.1 q.2
  have hld := bcs1a_isLocalDiffeo hsm hinv
  obtain ⟨r1, hr1, hb1⟩ := bcs1a_inv_nhds hsm hinv
  obtain ⟨Φ, hx, hΦ⟩ := hld
  obtain ⟨r2, hr2, hb2⟩ := Metric.isOpen_iff.1 Φ.open_source 0 hx
  refine ⟨min r1 r2, lt_min hr1 hr2, fun r hr => ?_⟩
  have hr1' : r ≤ r1 := hr.2.trans (min_le_left _ _)
  have hr2' : r ≤ r2 := hr.2.trans (min_le_right _ _)
  have hsub : ball (0 : E7) r ⊆ Φ.source := (ball_subset_ball hr2').trans hb2
  have hset : {q' | ∃ p ∈ ball (0 : E7) r, coreChart H.models.chartY q.1 q.2 p = q' ∧
        (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) p).IsInvertible} =
      Φ '' ball (0 : E7) r := by
    ext q'
    constructor
    · rintro ⟨p, hp, rfl, -⟩
      exact ⟨p, hp, (hΦ (hsub hp)).symm⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p, hp, hΦ (hsub hp), ?_⟩
      have := hb1 p (by
        have : p ∈ ball (0 : E7) r1 := ball_subset_ball hr1' hp
        simpa using this)
      exact this
  rw [hset]
  have hopen : IsOpen (Φ '' ball (0 : E7) r) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball hsub
  refine hopen.mem_nhds ⟨0, mem_ball_self hr.1, ?_⟩
  rw [← hΦ hx]
  simpa using hz

/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_cover {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) :
    ∃ (cq : ℕ → E3 × H.Yc.ah.Y) (r : ℕ → ℝ), (∀ j, 0 < r j ∧ r j ≤ 1 / 8) ∧
      ∀ q' : E3 × H.Yc.ah.Y, ∃ j, ∃ p ∈ ball (0 : E7) (r j),
        coreChart H.models.chartY (cq j).1 (cq j).2 p = q' ∧
          (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY (cq j).1 (cq j).2) p).IsInvertible := by
  choose r₀ hr₀ hV using fun q => bcs1a_centred_open S q
  set V : (E3 × H.Yc.ah.Y) → Set (E3 × H.Yc.ah.Y) := fun q =>
    {q' | ∃ p ∈ ball (0 : E7) (min (r₀ q) (1 / 8)), coreChart H.models.chartY q.1 q.2 p = q' ∧
        (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) p).IsInvertible} with hVdef
  have hVn : ∀ q, V q ∈ 𝓝 q := fun q =>
    hV q _ ⟨lt_min (hr₀ q) (by norm_num), min_le_left _ _⟩
  obtain ⟨t, ht, hcov⟩ := TopologicalSpace.countable_cover_nhds hVn
  have hne : t.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    have q : E3 × H.Yc.ah.Y := (0, Classical.choice (inferInstance : Nonempty H.Yc.ah.Y))
    simpa using hcov.ge (mem_univ q)
  obtain ⟨cq, hcq⟩ := ht.exists_eq_range hne
  refine ⟨cq, fun j => min (r₀ (cq j)) (1 / 8), fun j => ⟨lt_min (hr₀ _) (by norm_num),
    min_le_right _ _⟩, fun q' => ?_⟩
  have := hcov.ge (mem_univ q')
  simp only [mem_iUnion] at this
  obtain ⟨z, hz, hq'⟩ := this
  rw [hcq] at hz
  obtain ⟨j, rfl⟩ := hz
  exact ⟨j, hq'⟩

/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_transition {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y) (p : E7) :
    ∃ ρ > 0, ∃ τ : E7 → E7, τ p = 0 ∧ ContDiffOn ℝ 2 τ (ball p ρ) ∧
      ∀ p' ∈ ball p ρ,
        coreChart H.models.chartY (coreChart H.models.chartY t₀ y p).1
          (coreChart H.models.chartY t₀ y p).2 (τ p') = coreChart H.models.chartY t₀ y p' := by
  set c := coreChart H.models.chartY t₀ y with hc
  set q := c p with hq
  have hsm := bcs1a_coreChart_smooth S q.1 q.2
  obtain ⟨hz, hinv⟩ := bcs1a_coreChart_zero2 S q.1 q.2
  have hld := bcs1a_isLocalDiffeo hsm hinv
  have hcs : ContMDiff 𝓘₇ 𝓘₇ ∞ c := bcs1a_coreChart_smooth S t₀ y
  have hz' : coreChart H.models.chartY q.1 q.2 0 = c p := hz
  have hpm : c p ∈ hld.localInverse.source := by
    rw [← hz']; exact hld.localInverse_mem_source
  have hcomp : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (hld.localInverse ∘ c) (c ⁻¹' hld.localInverse.source) :=
    hld.contMDiffOn_localInverse.comp hcs.contMDiffOn (fun p' hp' => hp')
  have hopen : IsOpen (c ⁻¹' hld.localInverse.source) :=
    hld.localInverse_open_source.preimage hcs.continuous
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen p hpm
  refine ⟨ρ, hρ, hld.localInverse ∘ c, ?_, ?_, ?_⟩
  · show hld.localInverse (c p) = 0
    rw [← hz']
    exact hld.localInverse_left_inv (by simpa using hld.localInverse_mem_target)
  · have := (hcomp.mono hball)
    exact (contMDiffOn_iff_contDiffOn.1 this).of_le (by simp)
  · intro p' hp'
    exact hld.localInverse_right_inv (hball hp')

/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_chart_smooth_n {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (n : ℕ) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y)
    (ht : ‖t₀‖ ≤ H.models.R (i n)) (hy : H.Yc.ah.r y ≤ H.models.R (i n)) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (fun p : E7 => S.Ψ n (t₀ + tProj p) (H.models.chartY y (wProj p))) := by
  rw [← S.hY n]
  exact ((S.charts n).2.2 t₀ ht y hy).1

/-- Helper of `BlowupCoreSplit1`. -/
theorem bcs1a_natural (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (t₀ : EuclideanSpace ℝ (Fin 3))
    (y : H.Yc.ah.Y) :
    ∀ᶠ n in atTop, ∀ p ∈ ball (0 : E7) (1 / 4),
      coreRdK S η n t₀ y p = chartReading (coreChart H.models.chartY t₀ y) (coreFormK S η n) p := by
  filter_upwards [bcs1a_eventually_inside H hi S t₀ y] with n hn p hp
  obtain ⟨ht, hy, hin⟩ := hn
  have hp2 : p ∈ ball (0 : E7) (1 / 2) := ball_subset_ball (by norm_num) hp
  obtain ⟨hq1, hq2⟩ := hin p hp2
  set c := coreChart H.models.chartY t₀ y with hc
  set q := c p with hq
  have hcs : ContMDiff 𝓘₇ 𝓘₇ ∞ c := bcs1a_coreChart_smooth S t₀ y
  have hcqs : ContMDiff 𝓘₇ 𝓘₇ ∞ (coreChart H.models.chartY q.1 q.2) := bcs1a_coreChart_smooth S q.1 q.2
  obtain ⟨hz, hinv⟩ := bcs1a_coreChart_zero2 S q.1 q.2
  have hΨw : ContMDiff 𝓘₇ 𝓘₇ ∞
      (fun z : E7 => S.Ψ n (q.1 + tProj z) (H.models.chartY q.2 (wProj z))) :=
    bcs1a_chart_smooth_n S n q.1 q.2 hq1 hq2
  obtain ⟨ρ, hρ, τ, hτ0, hτ2, hτeq⟩ := bcs1a_transition S t₀ y p
  have hpb : p ∈ ball p ρ := mem_ball_self hρ
  have hΨ : ∀ q' ∈ ball p ρ, S.Ψ n (q.1 + tProj (τ q')) (H.models.chartY q.2 (wProj (τ q'))) =
      S.Ψ n (t₀ + tProj q') (H.models.chartY y (wProj q')) := by
    intro q' hq'
    have := hτeq q' hq'
    have h1 := congrArg Prod.fst this
    have h2 := congrArg Prod.snd this
    exact (congrArg₂ (S.Ψ n) h1 h2)
  have hread := brc_read_comp (D (i n)) δ (x n) k hΨw (η n) hτ2 hΨ hpb
  rw [hτ0] at hread
  -- derivative of τ at p
  have hτd : DifferentiableAt ℝ τ p :=
    ((hτ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero p hpb).differentiableAt
      (isOpen_ball.mem_nhds hpb)
  -- chain rule for the chart
  have hev : c =ᶠ[nhds p] (coreChart H.models.chartY q.1 q.2) ∘ τ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hpb) fun p' hp' => (hτeq p' hp').symm
  have hmd1 : MDifferentiableAt 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) (τ p) :=
    (hcqs.mdifferentiable (by simp)) _
  have hmd2 : MDifferentiableAt 𝓘₇ 𝓘₇ τ p := hτd.mdifferentiableAt
  have hcirc : ∀ u : E7, mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) (τ p) u =
      mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) 0 u := by
    rw [hτ0]; intro u; rfl
  have hDc : ∀ w : E7, mfderiv 𝓘₇ 𝓘₇ c p w =
      mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) 0 (fderiv ℝ τ p w) := by
    intro w
    have h1 : mfderiv 𝓘₇ 𝓘₇ c p w = mfderiv 𝓘₇ 𝓘₇ ((coreChart H.models.chartY q.1 q.2) ∘ τ) p w := by
      rw [hev.mfderiv_eq]; rfl
    rw [h1, mfderiv_comp p hmd1 hmd2, mfderiv_eq_fderiv]
    exact hcirc _
  obtain ⟨e, he⟩ := hinv
  have hinvapp : ∀ w, (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) 0).inverse
      ((mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) 0) w) = w := by
    intro w
    rw [← he, ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply w
  unfold chartReading
  have hfq : coreFormK S η n (c p) = (coreRdK S η n q.1 q.2 0).compContinuousLinearMap
      (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) 0).inverse := rfl
  rw [hfq]
  have hL : coreRdK S η n t₀ y p = (coreRdK S η n q.1 q.2 0).compContinuousLinearMap (fderiv ℝ τ p) :=
    hread
  rw [hL]
  ext v
  show (coreRdK S η n q.1 q.2 0) (fun j => fderiv ℝ τ p (v j)) = _
  show _ = (coreRdK S η n q.1 q.2 0) (fun j => (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) 0).inverse
      (mfderiv 𝓘₇ 𝓘₇ c p (v j)))
  simp only [hDc]
  congr 1
  funext j
  exact (hinvapp _).symm

/-- **Lemma.** The common atlas consists of smooth maps. Proof: `S.hY 0 ▸ (S.m 0).chartY_smooth y`. -/
theorem bcs1_chartY_smooth {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (y : H.Yc.ah.Y) :
    ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (H.models.chartY y) := by
  exact bcs1a_chartY_smooth S y

/-- **Lemma.** `chartY y 0 = y` and the differential at `0` is invertible. Proof: `S.hY 0`,
`CoreModel.chartY_zero`, `CoreModel.chartY_inv` of `S.m 0`. -/
theorem bcs1_chartY_inv {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (y : H.Yc.ah.Y) :
    H.models.chartY y 0 = y ∧
      (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (H.models.chartY y) 0).IsInvertible := by
  exact bcs1a_chartY_inv S y

/-- **Lemma (centred charts are local diffeomorphisms at `0`).** For every `q ∈ ℝ³ × Y` there is
`r₀ > 0` such that for every `r ∈ (0, r₀]` the image under the centred chart `c_q` of the points of
`B(0, r)` where its differential is invertible is a neighbourhood of `q`.
Proof: `chartY q.2` is a `C^∞` local diffeomorphism at `0`: Tau Ceti's manifold inverse function
theorem `isLocalDiffeomorphAt_of_mfderiv_eq` (`TauCeti/Geometry/Manifold/LocalDiffeomorph/Basic.lean`,
`s = univ`, `IsInteriorPoint` trivial for a boundaryless model, `e` from `bcs1_chartY_inv`
(`IsInvertible` = `∃ e, ↑e = _`)), hence so is `c_q = (t ↦ q.1 + t) × chartY q.2` after the linear
identification `p ↦ (tProj p, wProj p)` (`ContinuousLinearEquiv` from the two coordinate projections;
compose local diffeomorphisms, `IsLocalDiffeomorphAt.comp`/`prodMap` or work with the
`PartialDiffeomorph` directly). A local diffeomorphism at `0` is open near `0` (its target is open) and
has invertible differential on its source (`IsLocalDiffeomorphAt` gives `mfderiv` as a continuous linear
equivalence at every source point: `IsLocalDiffeomorphOn`/`PartialDiffeomorph.mfderiv…` lemmas, or
the chain rule with the inverse). Take `r₀` with `B(0, r₀) ⊆ source`; for `r ≤ r₀` the image of
`B(0, r)` is open and contains `q`. -/
theorem bcs1_centred_open {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (q : E3 × H.Yc.ah.Y) :
    ∃ r₀ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀,
      {q' | ∃ p ∈ ball (0 : E7) r, coreChart H.models.chartY q.1 q.2 p = q' ∧
        (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) p).IsInvertible} ∈ 𝓝 q := by
  exact bcs1a_centred_open S q

/-- **Lemma (transition to the centred chart).** For a core chart `c = c_{t₀,y}` and `p : E7`,
with `q = c p`: there is a `C²` map `τ` on a ball around `p` with `τ p = 0` and `c_q ∘ τ = c` there.
Proof: let `g` be the local inverse of `chartY q.2` at `0` (from the local diffeomorphism of
`bcs1_centred_open`'s proof; reprove or factor out a helper `bcs1_chartY_localDiffeo`), defined on an
open neighbourhood `V` of `q.2 = chartY y (wProj p)`, smooth there (`ContMDiffOn` into the model space
`E4` = `ContDiffOn` after `extChartAt`, here the identity of `E4`). `chartY y` is continuous, so
`chartY y (wProj p') ∈ V` for `p'` near `p`; put
`τ p' := ι(t₀ + tProj p' − q.1, g (chartY y (wProj p')))`, `ι : E3 × E4 → E7` the inverse of
`p ↦ (tProj p, wProj p)`. Then `τ p = ι(0, g (q.2)) = 0` (`g (chartY q.2 0) = 0`), and
`c_q (τ p') = (q.1 + (t₀ + tProj p' − q.1), chartY q.2 (g (chartY y (wProj p')))) = c p'`.
`C²`: composition of smooth maps (`ContMDiff.comp`, `contMDiffOn_iff_contDiffOn` on model spaces). -/
theorem bcs1_transition {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y) (p : E7) :
    ∃ ρ > 0, ∃ τ : E7 → E7, τ p = 0 ∧ ContDiffOn ℝ 2 τ (ball p ρ) ∧
      ∀ p' ∈ ball p ρ,
        coreChart H.models.chartY (coreChart H.models.chartY t₀ y p).1
          (coreChart H.models.chartY t₀ y p).2 (τ p') = coreChart H.models.chartY t₀ y p' := by
  exact bcs1a_transition S t₀ y p

/-- **Lemma (a countable family of centred charts).** There are centres `cq j` and radii
`r j ∈ (0, 1/8]` such that every point of `ℝ³ × Y` is `c_{cq j}(p)` for some `j` and some `p ∈ B(0, r j)`
at which the differential of `c_{cq j}` is invertible.
Proof: for each `q`, `bcs1_centred_open` with `r = min r₀ (1/8)` gives a neighbourhood `V q`;
`TopologicalSpace.countable_cover_nhds` (`E3 × Y` is second countable: `H.Yc.ah.secondCountable`)
gives a countable `s` with `⋃ q ∈ s, V q = univ`; `s` is nonempty (`E3 × Y` nonempty), enumerate it
(`Set.Countable.exists_eq_range`). -/
theorem bcs1_cover {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) :
    ∃ (cq : ℕ → E3 × H.Yc.ah.Y) (r : ℕ → ℝ), (∀ j, 0 < r j ∧ r j ≤ 1 / 8) ∧
      ∀ q' : E3 × H.Yc.ah.Y, ∃ j, ∃ p ∈ ball (0 : E7) (r j),
        coreChart H.models.chartY (cq j).1 (cq j).2 p = q' ∧
          (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY (cq j).1 (cq j).2) p).IsInvertible := by
  exact bcs1a_cover S

/-- **Lemma (a fixed chart is eventually inside the domain of the models).** For a fixed chart
`(t₀, y)`, eventually `‖t₀‖ ≤ R_n`, `r(y) ≤ R_n`, and for every `p ∈ B(0, 1/2)` the centre
`q = c_{t₀,y}(p)` of the centred chart satisfies `‖q.1‖ ≤ R_n`, `r(q.2) ≤ R_n` (so `S.charts` applies to
the chart `(t₀, y)` and to every centred chart `c_q`, `q = c_{t₀,y}(p)`).
Proof: `‖t₀ + tProj p‖ ≤ ‖t₀‖ + 1`; `r ∘ chartY y` is continuous, hence bounded on the compact
`closedBall 0 1` (`IsCompact.exists_bound_of_continuousOn`; `‖wProj p‖ ≤ ‖p‖`: `bcsa_wProj_norm_le`);
`R_{i n} → ∞` (`H.models.hR.comp hi`). -/
theorem bcs1_eventually_inside (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y) :
    ∀ᶠ n in atTop, ‖t₀‖ ≤ H.models.R (i n) ∧ H.Yc.ah.r y ≤ H.models.R (i n) ∧
      ∀ p ∈ ball (0 : E7) (1 / 2),
        ‖(coreChart H.models.chartY t₀ y p).1‖ ≤ H.models.R (i n) ∧
          H.Yc.ah.r (coreChart H.models.chartY t₀ y p).2 ≤ H.models.R (i n) := by
  exact bcs1a_eventually_inside H hi S t₀ y

/-- **Lemma (naturality: every core reading is the reading of the intrinsic form).** For a fixed
chart `(t₀, y)`, eventually in `n`, for `p ∈ B(0, 1/4)`:
`coreRdK S η n t₀ y p = chartReading (c_{t₀,y}) (coreFormK S η n) p`.
Proof: `q := c_{t₀,y} p`; `bcs1_eventually_inside` makes `Φ_q := Ψ_n ∘ c_q` and `Φ := Ψ_n ∘ c_{t₀,y}`
smooth (`S.charts`, after `S.hY`); `bcs1_transition` gives `τ`, `τ p = 0`, `c_q ∘ τ = c_{t₀,y}` near
`p`, hence `Φ_q ∘ τ = Φ` near `p`; `brc_read_comp` / `brc_chartReading_comp` (`BlowupReadingsAuxC2/C5`):
`coreRdK … t₀ y p = (coreRdK … q.1 q.2 0) ∘ Dτ(p)`. On the other side
`chartReading c (coreFormK) p = (coreRdK … q.1 q.2 0) ∘ (Dc_q 0)⁻¹ ∘ Dc(p)` and, by the chain rule for
`mfderiv` (`c =ᶠ c_q ∘ τ` near `p`: `Filter.EventuallyEq.mfderiv_eq`, `mfderiv_comp`),
`Dc(p) = Dc_q(0) ∘ Dτ(p)`; `(Dc_q 0)⁻¹ ∘ Dc_q 0 = id` (`ContinuousLinearMap.IsInvertible`,
`ContinuousLinearMap.inverse_comp_self`-type lemma via the equivalence). Caution: the point `c_q 0`
is `q` only propositionally (`chartY_zero`); the tangent spaces are all `E7`. -/
theorem bcs1_natural (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (t₀ : EuclideanSpace ℝ (Fin 3))
    (y : H.Yc.ah.Y) :
    ∀ᶠ n in atTop, ∀ p ∈ ball (0 : E7) (1 / 4),
      coreRdK S η n t₀ y p = chartReading (coreChart H.models.chartY t₀ y) (coreFormK S η n) p := by
  exact bcs1a_natural H hi S η t₀ y

/-- **Lemma (core charts are smooth).** Proof: as in `bcsb_mfderiv_coreChart`
(`BlowupCoreStepsAux2.lean`), which computes `writtenInExtChartAt` of `coreChart` explicitly in the
chart `e37` of `E3 × E4` and `chartAt` of `Y`: it is `z ↦ e37 (t₀ + tProj z, chartAt _ (chartY y (wProj z)))`,
smooth near every point (`bcs1_chartY_smooth`); use `contMDiff_iff` (continuity + smooth chart
representatives) or `ContMDiff.prodMk` for the product structure `chartedSpace_E34`. -/
theorem bcs1_coreChart_smooth {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (coreChart H.models.chartY t₀ y) := by
  exact bcs1a_coreChart_smooth S t₀ y

/-- **Lemma.** `c_{t₀,y}(0) = (t₀, y)` and its differential at `0` is invertible.
Proof: `map_zero`, `chartY_zero` (`bcs1_chartY_inv`); `bcsb_mfderiv_coreChart` gives
`mfderiv c 0 w = e37 (tProj w, M (wProj w))` with `M` invertible (`bcs1_chartY_inv`), a composition of
continuous linear equivalences (`p ↦ (tProj p, wProj p)` is one: coordinates `![1,2,3]`, `![0,4,5,6]`). -/
theorem bcs1_coreChart_zero {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y) :
    coreChart H.models.chartY t₀ y 0 = (t₀, y) ∧
      (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY t₀ y) 0).IsInvertible := by
  exact bcs1a_coreChart_zero2 S t₀ y

/-- **Lemma (generic).** A smooth map `Φ : ℝ⁷ → N` with invertible differential at `p`
has invertible differential on a ball around `p`. Proof: Tau Ceti's
`isLocalDiffeomorphAt_of_mfderiv_eq` (manifold inverse function theorem) gives
`IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ Φ p`; a local diffeomorphism at `p` is one at every point of a
neighbourhood (`IsLocalDiffeomorphAt.eventually`, Tau Ceti `LocalDiffeomorph/Basic.lean`), and its
differential there is invertible (Mathlib `IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv`). -/
theorem bcs1_inv_nhds {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    {Φ : E7 → N} (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {p : E7} (hp : (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible) :
    ∃ r > 0, ∀ p' ∈ ball p r, (mfderiv 𝓘₇ 𝓘₇ Φ p').IsInvertible := by
  exact bcs1a_inv_nhds hΦ hp

/-- **Lemma (generic).** Every point of a boundaryless manifold modelled on `E7` is the
image of `0` under a globally smooth map `ℝ⁷ → N` with invertible differential at `0`.
Proof: `Φ := (extChartAt 𝓘₇ q).symm ∘ (v ↦ c + ε • (1 + ‖v‖²)^{-1/2} • v)` with `c = extChartAt q q`
and `ε > 0` such that `closedBall c ε ⊆ (extChartAt q).target` (open target, `isOpen_extChartAt_target`);
the inner map is smooth with image in `ball c ε` and differential `ε • id` at `0`;
`contMDiffOn_extChartAt_symm`, chain rule, `mfderiv` of `extChartAt.symm` invertible on the target. -/
theorem bcs1_exists_chart {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    (q : N) : ∃ Φ : E7 → N, ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧ Φ 0 = q ∧ (mfderiv 𝓘₇ 𝓘₇ Φ 0).IsInvertible := by
  exact bcs1a_exists_chart q

end Existence
end EinsteinSmallDiameter
