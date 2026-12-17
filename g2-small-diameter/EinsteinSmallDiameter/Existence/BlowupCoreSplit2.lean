import EinsteinSmallDiameter.Existence.BlowupCoreSplit1
import EinsteinSmallDiameter.Existence.BlowupCoreStepsAux1
import EinsteinSmallDiameter.Existence.BlowupReadingsAux
import EinsteinSmallDiameter.Existence.BlowupCoreSplit2Aux1

/-!
# Core blow-up, split 2: the limit form, per chart

Argument (no uniformity in the chart centre is used):
1. `bcs2_bounded_one`: for ONE chart `(t₀, y)`, uniform-in-`n` `C^{1,α}` bounds on `B(0,1/4)` (the
   weight ratio is bounded because `r ∘ chartY y` is bounded on the compact `closedBall 0 (1/4)`).
2. `bcs2_diag`: along one subsequence the readings in the countably many centred charts of
   `bcs1_cover` converge pointwise on `B(0,1/4)` (Arzelà–Ascoli `blowupReadings_local`, diagonal
   `blowupReadings_diag`).
3. `bcs2_pointwise`: hence the intrinsic forms `coreFormK` converge at every point of `ℝ³ × Y`
   (`bcs1_natural` in the chart of the cover containing the point); `ζ := lim coreFormK`.
4. `bcs2_C1_of_pointwise` (generic): pointwise convergence + uniform `C^{1,α}` bounds give `C¹`
   convergence on compacts of the ball; applied to every chart (`bcs1_natural` again identifies the
   pointwise limit with the reading of `ζ`).
5. `bcs2_isSmoothForm_of_charts` (generic): `ζ` is `C¹`.
Assemblies (lemmas with plans): `core_readings_limit_k'`, `core_limit_holder'`;
`core_readings_limit'` (instance `k = 3`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Lemma (single-chart `C^{1,α}` bounds).** For a FIXED chart `(t₀, y)` the readings of `η n`
are eventually `C¹` on `B(0,1/4)` with value, derivative and `α`-Hölder constant of the derivative
bounded by one `C`.
Proof: `B := sup` of `r ∘ chartY y` on `closedBall 0 (1/4)` (continuous on a compact set,
`bcs1_chartY_smooth`); then copy the proof of `bcsa_core_local` (`BlowupCoreStepsAux1.lean`) with the
single `y` (its hypothesis `hB` is used only at the given `y`), degree `k` instead of `3`
(`brc_reading_local` is degree-general; the weight factor becomes `t^δ · t^k`), and `T := max ‖t₀‖ (r y)`;
then `brcData_patch` as in `core_readings_bounded'`. `ContDiffOn`: `rescReadK_contDiff` with the
smoothness of `Ψ_n ∘ c_{t₀,y}` from `S.charts` (after `S.hY`), eventually (`bcs1_eventually_inside`). -/
theorem bcs2_bounded_one (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (hη1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n))
    (hηb : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y) :
    ∃ C : ℝ≥0, ∀ᶠ n in atTop, ContDiffOn ℝ 1 (coreRdK S η n t₀ y) (ball 0 (1 / 4)) ∧
      (∀ p ∈ ball (0 : E7) (1 / 4), ‖coreRdK S η n t₀ y p‖ ≤ C ∧
        ‖fderiv ℝ (coreRdK S η n t₀ y) p‖ ≤ C) ∧
      HolderOnWith C α (fderiv ℝ (coreRdK S η n t₀ y)) (ball 0 (1 / 4)) := by
  have hcont : ContinuousOn (fun w : E4 => H.Yc.ah.r (H.models.chartY y w)) (closedBall 0 (1 / 4)) :=
    (H.Yc.ah.r_continuous.comp (bcs1_chartY_smooth S y).continuous).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E4) (1 / 4)).exists_bound_of_continuousOn hcont
  have hBw : ∀ w ∈ ball (0 : E4) (1 / 4), H.Yc.ah.r (H.models.chartY y w) ≤ B := by
    intro w hw
    have := hB w (ball_subset_closedBall hw)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  set T : ℝ := max ‖t₀‖ (H.Yc.ah.r y) with hT
  obtain ⟨ρ'', X, hρ, -, hX, hev⟩ := bcs2a_core_local H hi S η hη1 hηb T B t₀ (le_max_left _ _) y
    (le_max_right _ _) hBw
  refine ⟨(X + 2 * X * ρ'' ^ (-(α : ℝ))).toNNReal, ?_⟩
  have hin := bcs1_eventually_inside H hi S t₀ y
  filter_upwards [hev, hin] with n hn hin'
  have hsm : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun q => S.Ψ n (t₀ + tProj q) (H.models.chartY y (wProj q))) := by
    have := ((S.charts n).2.2 t₀ hin'.1 y hin'.2.1).1
    rwa [S.hY n] at this
  have hpatch := brcData_patch hρ hX (fun q hq => hn q hq)
  have hc : ContDiffOn ℝ 1 (coreRdK S η n t₀ y) (ball 0 (1 / 4)) :=
    (rescReadK_contDiff (D (i n)) δ (x n) k hsm (hη1 n)).contDiffOn
  exact ⟨hc, hpatch⟩

/-- **Lemma (generic: pointwise limit + uniform `C^{1,α}` bounds ⇒ `C¹` convergence).**
If `g n` are eventually `C¹` on the open `B` with uniform bounds of value, derivative and `α`-Hölder
constant of the derivative, and `g n p → v p` for every `p ∈ B`, then `v` is `C¹` on `B` and
`g n → v`, `D g n → D v` uniformly on every compact `K ⊆ B`.
Proof: by contradiction: otherwise there are `K`, `ε` and a subsequence along which the uniform
distance on `K` (value or derivative) stays `> ε`; `blowupReadings_local` (`BlowupReadingsAux.lean`)
gives a further subsequence converging in `C¹` on compacts to a `C¹` function `v'`; `v' = v` on `B`
(pointwise limits, `tendsto_nhds_unique`), so `fderiv v' = fderiv v` on the open `B`
(`Filter.EventuallyEq.fderiv_eq`), contradiction. `ContDiffOn ℝ 1 v B` from `v'` by `ContDiffOn.congr`. -/
theorem bcs2_C1_of_pointwise {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {B : Set E7} (hB : IsOpen B) (hα : 0 < α) (g : ℕ → E7 → F)
    (v : E7 → F)
    (hg : ∃ C : ℝ≥0, ∀ᶠ n in atTop, ContDiffOn ℝ 1 (g n) B ∧
      (∀ p ∈ B, ‖g n p‖ ≤ C ∧ ‖fderiv ℝ (g n) p‖ ≤ C) ∧ HolderOnWith C α (fderiv ℝ (g n)) B)
    (hpt : ∀ p ∈ B, Tendsto (fun n => g n p) atTop (𝓝 (v p))) :
    ContDiffOn ℝ 1 v B ∧ ∀ K ⊆ B, IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ K,
      ‖g n p - v p‖ ≤ ε ∧ ‖fderiv ℝ (g n) p - fderiv ℝ v p‖ ≤ ε := by
  have key : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ContDiffOn ℝ 1 v B ∧
      ∀ K ⊆ B, IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ K,
        ‖g (φ (ψ n)) p - v p‖ ≤ ε ∧ ‖fderiv ℝ (g (φ (ψ n))) p - fderiv ℝ v p‖ ≤ ε := by
    intro φ hφ
    obtain ⟨ψ, hψ, v', hv', hl⟩ := blowupReadings_local hB hα g hg φ hφ
    have heq : ∀ p ∈ B, v' p = v p := by
      intro p hp
      have h1 : Tendsto (fun n => g (φ (ψ n)) p) atTop (𝓝 (v' p)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hl {p} (by simpa using hp) isCompact_singleton (ε / 2) (half_pos hε)] with n hn
        rw [dist_eq_norm]
        exact lt_of_le_of_lt (hn p rfl).1 (half_lt_self hε)
      exact tendsto_nhds_unique h1 ((hpt p hp).comp ((hφ.comp hψ).tendsto_atTop))
    have hvv : EqOn v' v B := heq
    have hfd : ∀ p ∈ B, fderiv ℝ v' p = fderiv ℝ v p := fun p hp =>
      (Filter.eventuallyEq_of_mem (hB.mem_nhds hp) hvv).fderiv_eq
    refine ⟨ψ, hψ, hv'.congr (fun x hx => (hvv hx).symm), fun K hKB hK ε hε => ?_⟩
    filter_upwards [hl K hKB hK ε hε] with n hn p hp
    rw [← heq p (hKB hp), ← hfd p (hKB hp)]
    exact hn p hp
  obtain ⟨ψ0, -, hv, -⟩ := key id strictMono_id
  refine ⟨hv, fun K hKB hK ε hε => ?_⟩
  by_contra hcon
  have hfreq : ∃ᶠ n in atTop, ¬ ∀ p ∈ K, ‖g n p - v p‖ ≤ ε ∧ ‖fderiv ℝ (g n) p - fderiv ℝ v p‖ ≤ ε :=
    not_eventually.1 hcon
  obtain ⟨φ, hφ, hφb⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, hψ, -, hl⟩ := key φ hφ
  obtain ⟨n, hn⟩ := (hl K hKB hK ε hε).exists
  exact hφb (ψ n) hn

/-- **Lemma (diagonal subsequence over countably many charts).** Given centres `cq j` and a
subsequence `φ0`, there is a further subsequence `ψ` along which, for every `j`, the readings in the
centred chart `cq j` converge at every point of `B(0, 1/4)`.
Proof: `blowupReadings_diag` with `P j φ := ∃ v, ∀ p ∈ ball 0 (1/4), Tendsto (n ↦ coreRdK S η (φ0 (φ n))
(cq j).1 (cq j).2 p) atTop (𝓝 (v p))` (stable under subsequences: `Tendsto.comp` with
`StrictMono.tendsto_atTop`; under shifts: `Filter.tendsto_add_atTop_iff_nat`); existence from
`blowupReadings_local` applied to `g n := coreRdK S η (φ0 n) (cq j).1 (cq j).2` with the bounds of
`bcs2_bounded_one` (composed with `φ0`: `hφ0.tendsto_atTop.eventually`), `K = {p}`. -/
theorem bcs2_diag (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (hη1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n))
    (hηb : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1) (cq : ℕ → E3 × H.Yc.ah.Y)
    {φ0 : ℕ → ℕ} (hφ0 : StrictMono φ0) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, ∃ v : E7 → Alt k, ∀ p ∈ ball (0 : E7) (1 / 4),
      Tendsto (fun n => coreRdK S η (φ0 (ψ n)) (cq j).1 (cq j).2 p) atTop (𝓝 (v p)) := by
  refine blowupReadings_diag
    (fun j φ => ∃ v : E7 → Alt k, ∀ p ∈ ball (0 : E7) (1 / 4),
      Tendsto (fun n => coreRdK S η (φ0 (φ n)) (cq j).1 (cq j).2 p) atTop (𝓝 (v p)))
    ?_ ?_ ?_
  · rintro j φ ⟨v, hv⟩ ψ hψ
    exact ⟨v, fun p hp => (hv p hp).comp hψ.tendsto_atTop⟩
  · rintro j φ N ⟨v, hv⟩
    exact ⟨v, fun p hp => (tendsto_add_atTop_iff_nat (f := fun n => coreRdK S η (φ0 (φ n)) (cq j).1 (cq j).2 p) N).1 (hv p hp)⟩
  · intro j φ hφ
    obtain ⟨C, hC⟩ := bcs2_bounded_one H hi S η hη1 hηb (cq j).1 (cq j).2
    obtain ⟨ψ, hψ, v, hv, hl⟩ := blowupReadings_local isOpen_ball H.hα
      (fun n => coreRdK S η (φ0 n) (cq j).1 (cq j).2) ⟨C, hφ0.tendsto_atTop.eventually hC⟩ φ hφ
    refine ⟨ψ, hψ, v, fun p hp => ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hl {p} (by simpa using hp) isCompact_singleton (ε / 2) (half_pos hε)] with n hn
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hn p rfl).1 (half_lt_self hε)

/-- **Lemma (the intrinsic forms converge everywhere).** If the readings in the charts of a
cover as in `bcs1_cover` converge pointwise on `B(0,1/4)` along `φs`, then `coreFormK S η (φs n) q`
converges for every `q`.
Proof: `q = c_j p` with `p ∈ B(0, r j) ⊆ B(0, 1/4)` and `Dc_j(p)` invertible; by `bcs1_natural` (chart
`cq j`, composed with `φs`) eventually `coreRdK … (cq j) p = (coreFormK … q) ∘ Dc_j(p)`, so
`coreFormK … q = (coreRdK … (cq j) p) ∘ (Dc_j p)⁻¹` eventually (`ContinuousAlternatingMap.compContinuousLinearMap`
with the inverse equivalence; `compContinuousLinearMap` is continuous in the form), which converges. -/
theorem bcs2_pointwise (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) {φs : ℕ → ℕ} (hφs : StrictMono φs)
    (cq : ℕ → E3 × H.Yc.ah.Y) (r : ℕ → ℝ) (hr : ∀ j, 0 < r j ∧ r j ≤ 1 / 8)
    (hcov : ∀ q' : E3 × H.Yc.ah.Y, ∃ j, ∃ p ∈ ball (0 : E7) (r j),
      coreChart H.models.chartY (cq j).1 (cq j).2 p = q' ∧
        (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY (cq j).1 (cq j).2) p).IsInvertible)
    (hconv : ∀ j, ∃ v : E7 → Alt k, ∀ p ∈ ball (0 : E7) (1 / 4),
      Tendsto (fun n => coreRdK S η (φs n) (cq j).1 (cq j).2 p) atTop (𝓝 (v p))) :
    ∀ q : E3 × H.Yc.ah.Y, ∃ L, Tendsto (fun n => coreFormK S η (φs n) q) atTop (𝓝 L) := by
  intro q
  obtain ⟨j, p, hp, hq, hinv⟩ := hcov q
  obtain ⟨v, hv⟩ := hconv j
  have hp4 : p ∈ ball (0 : E7) (1 / 4) := by
    refine ball_subset_ball ((hr j).2.trans (by norm_num)) hp
  have hnat := (hφs.tendsto_atTop.eventually
    (bcs1_natural H hi S η (cq j).1 (cq j).2))
  subst hq
  refine ⟨(v p).compContinuousLinearMap
    (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY (cq j).1 (cq j).2) p).inverse, ?_⟩
  have hlim : Tendsto (fun n => (coreRdK S η (φs n) (cq j).1 (cq j).2 p).compContinuousLinearMap
      (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY (cq j).1 (cq j).2) p).inverse) atTop
      (𝓝 ((v p).compContinuousLinearMap
    (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY (cq j).1 (cq j).2) p).inverse)) :=
    (((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY (cq j).1 (cq j).2) p).inverse).continuous.tendsto _).comp
      (hv p hp4))
  refine hlim.congr' ?_
  filter_upwards [hnat] with n hn
  rw [hn p hp4]
  unfold chartReading
  ext w
  exact congrArg (⇑(coreFormK S η (φs n) _)) (funext fun l => hinv.self_apply_inverse (w l))

/-- **Lemma (generic: a form with `C^m` readings in local-diffeomorphism charts is `C^m`).**
Proof: copy `isSmoothForm_of_chartReading` (`Regularity.lean`), which does this for the charts of a
scale atlas: `TauCeti.isSmoothForm_def`; at `q` take `Φ`, a local diffeomorphism at `0`
(`isLocalDiffeomorphAt_of_mfderiv_eq`), pull the reading back by the local inverse
(`TauCeti.mpullback`, `IsSmoothForm` is local). Used with `m = 1` (the core limit) and `m = ∞`
(`core_kernel_smooth'`). -/
theorem bcs2_isSmoothForm_of_charts {N : Type} [TopologicalSpace N] [ChartedSpace E7 N]
    [IsManifold 𝓘₇ ∞ N] {k : ℕ} (m : ℕ∞) (ζ : TauCeti.RoughForm 𝓘₇ N ℝ k)
    (h : ∀ q : N, ∃ Φ : E7 → N, ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧ Φ 0 = q ∧
      (mfderiv 𝓘₇ 𝓘₇ Φ 0).IsInvertible ∧ ∃ r > 0, ContDiffOn ℝ m (chartReading Φ ζ) (ball 0 r)) :
    TauCeti.IsSmoothForm 𝓘₇ m ζ := by
  rw [TauCeti.isSmoothForm_def]
  intro x
  obtain ⟨Φ, hΦ, h0, hinv, r, hr, hcd⟩ := h x
  have hloc : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ Φ 0 := by
    obtain ⟨e, he⟩ := hinv
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := univ) hΦ.contMDiffOn
      isOpen_univ (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) (e := e) he
  rw [← h0]
  refine (hloc.contMDiffAt_mpullback_form_iff (m := m) ?_).mp ?_
  · exact_mod_cast le_top (a := m + 1)
  refine TauCeti.contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ Φ ζ = chartReading Φ ζ := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  rw [hmp]
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading Φ ζ) 0 = chartReading Φ ζ := by
    funext z; exact bcs2_model_inChartAt k (chartReading Φ ζ) 0 z
  rw [this]
  exact (hcd.contDiffAt (ball_mem_nhds _ hr)).contDiffWithinAt

/-- **Lemma (assembly: the core limit in degree `k`).** Same statement as
`core_readings_limit_k` (`BlowupReadingsK.lean`). Proof: `core_base_point` gives `φ0`, `κl ∈ [t,1]`, `yl`;
`bcs1_cover` gives `cq, r`; `bcs2_diag` gives `ψ`; `φs := φ0 ∘ ψ` (the base-point limits survive:
`Tendsto.comp`); `bcs2_pointwise` gives limits; `ζ q := limUnder atTop (n ↦ coreFormK S η (φs n) q)`
(`tendsto_nhds_limUnder`). For a chart `(t₀, y)` and `p ∈ B(0,1/4)`: `bcs1_natural` (composed with
`φs`) + continuity of `L ↦ L.compContinuousLinearMap (mfderiv c p)` give
`coreRdK S η (φs n) t₀ y p → chartReading c ζ p`; `bcs2_C1_of_pointwise` with the bounds of
`bcs2_bounded_one` (along `φs`) and `K = closedBall 0 (1/8)` gives the `C¹` clause of `CoreReadConvK`
and `ContDiffOn ℝ 1 (chartReading c ζ) (ball 0 (1/4))`. `IsSmoothForm 1 ζ`:
`bcs2_isSmoothForm_of_charts` with `Φ = c_q` (`bcs1_coreChart_smooth`, `bcs1_coreChart_zero`), `r = 1/4`.
Unfold `coreRdK` to match `CoreReadConvK` (`rescReadK`, definitional). -/
theorem core_readings_limit_k' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (hη1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n))
    (hηb : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1) :
    ∃ (φs : ℕ → ℕ) (κl : ℝ) (yl : H.Yc.ah.Y) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ k),
      StrictMono φs ∧ S.t ≤ κl ∧ κl ≤ 1 ∧ TauCeti.IsSmoothForm 𝓘₇ 1 ζ ∧
      CoreReadConvK S η φs ζ κl yl := by
  obtain ⟨φ0, κl, yl, hφ0, hκ1, hκ2, hκ, hy⟩ := core_base_point H hi S
  obtain ⟨cq, r, hr, hcov⟩ := bcs1_cover S
  obtain ⟨ψ, hψ, hdiag⟩ := bcs2_diag H hi S η hη1 hηb cq hφ0
  have hφs : StrictMono (fun n => φ0 (ψ n)) := hφ0.comp hψ
  have hlim := bcs2_pointwise H hi S η hφs cq r hr hcov hdiag
  choose ζ hζ using hlim
  have hpt : ∀ (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y), ∀ p ∈ ball (0 : E7) (1 / 4),
      Tendsto (fun n => coreRdK S η (φ0 (ψ n)) t₀ y p) atTop
        (𝓝 (chartReading (coreChart H.models.chartY t₀ y) ζ p)) := by
    intro t₀ y p hp
    have hnat := hφs.tendsto_atTop.eventually (bcs1_natural H hi S η t₀ y)
    refine Tendsto.congr' ?_ (((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY t₀ y) p)).continuous.tendsto _).comp
      (hζ (coreChart H.models.chartY t₀ y p)))
    filter_upwards [hnat] with n hn
    rw [hn p hp]
    rfl
  have hchart : ∀ (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y),
      ContDiffOn ℝ 1 (chartReading (coreChart H.models.chartY t₀ y) ζ) (ball 0 (1 / 4)) ∧
      ∀ K ⊆ ball (0 : E7) (1 / 4), IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ K,
        ‖coreRdK S η (φ0 (ψ n)) t₀ y p - chartReading (coreChart H.models.chartY t₀ y) ζ p‖ ≤ ε ∧
        ‖fderiv ℝ (coreRdK S η (φ0 (ψ n)) t₀ y) p -
          fderiv ℝ (chartReading (coreChart H.models.chartY t₀ y) ζ) p‖ ≤ ε := by
    intro t₀ y
    obtain ⟨C, hC⟩ := bcs2_bounded_one H hi S η hη1 hηb t₀ y
    exact bcs2_C1_of_pointwise isOpen_ball H.hα (fun n => coreRdK S η (φ0 (ψ n)) t₀ y)
      (chartReading (coreChart H.models.chartY t₀ y) ζ)
      ⟨C, hφs.tendsto_atTop.eventually hC⟩ (hpt t₀ y)
  refine ⟨fun n => φ0 (ψ n), κl, yl, ζ, hφs, hκ1, hκ2, ?_, ?_, ?_, ?_⟩
  · refine bcs2_isSmoothForm_of_charts 1 ζ fun q => ?_
    obtain ⟨h0, hinv⟩ := bcs1_coreChart_zero S q.1 q.2
    exact ⟨coreChart H.models.chartY q.1 q.2, bcs1_coreChart_smooth S q.1 q.2, h0, hinv, 1 / 4,
      by norm_num, by exact_mod_cast (hchart q.1 q.2).1⟩
  · exact hκ.comp hψ.tendsto_atTop
  · exact hy.comp hψ.tendsto_atTop
  · intro t₀ y ε hε
    exact (hchart t₀ y).2 (closedBall 0 (1 / 8)) (closedBall_subset_ball (by norm_num))
      (isCompact_closedBall _ _) ε hε

/-- **`core_readings_limit`, from the degree-`k` version (same statement).** -/
theorem core_readings_limit' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (F : ContraForms H i x) :
    ∃ (φs : ℕ → ℕ) (κl : ℝ) (yl : H.Yc.ah.Y) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 3),
      StrictMono φs ∧ S.t ≤ κl ∧ κl ≤ 1 ∧ TauCeti.IsSmoothForm 𝓘₇ 1 ζ ∧
      CoreReadConv S F φs ζ κl yl :=
  core_readings_limit_k' H hi S F.η F.smooth F.bound

/-- **Lemma (assembly).** Same statement as `core_limit_holder` (`BlowupCoreSteps.lean`).
Proof: for `q`, `Φ := c_q` (`bcs1_coreChart_smooth`, `bcs1_coreChart_zero`, `c_q 0 = q`); `r = 1/8`;
`ContDiffOn`: `contDiff_chartReading`-pattern (`SpacesWeighted.lean`, it is stated for a manifold `M`
modelled on `E7`: applies to `E3 × Y`) with `hζ`; Hölder with the constant `C` of `bcs2_bounded_one`
(applied to `F.η`, chart `(q.1, q.2)`, along `φs`): for `p, p' ∈ ball 0 (1/8)`,
`‖Df_n p − Df_n p'‖ ≤ C ‖p − p'‖^α` eventually and `Df_n → D(chartReading c_q ζ)` at `p`, `p'`
(`hconv`, chart `(q.1, q.2)`), so the inequality passes to the limit (`le_of_tendsto`;
`HolderOnWith` via `HolderOnWith.of_dist_le`-type constructor `holderOnWith_of_dist_le'`). -/
theorem core_limit_holder' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} {yl : H.Yc.ah.Y}
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 3} (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ)
    (hconv : CoreReadConv S F φs ζ κl yl) : LocC1Holder α ζ := by
  intro q
  obtain ⟨h0, hinv⟩ := bcs1_coreChart_zero S q.1 q.2
  obtain ⟨C, hC⟩ := bcs2_bounded_one H hi S F.η F.smooth F.bound q.1 q.2
  have hCφ := hφs.tendsto_atTop.eventually hC
  refine ⟨coreChart H.models.chartY q.1 q.2, bcs1_coreChart_smooth S q.1 q.2, h0, hinv, 1 / 8,
    by norm_num, C, (contDiff_chartReading _ (bcs1_coreChart_smooth S q.1 q.2) ζ hζ).contDiffOn, ?_⟩
  refine brc_holderOnWith_of_dist_le fun p hp p' hp' => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn, hn2⟩ := ((hconv.2.2 q.1 q.2 (ε / 2) (half_pos hε)).and hCφ).exists
  set f := fderiv ℝ (coreRdK S F.η (φs n) q.1 q.2) with hf
  set g := fderiv ℝ (chartReading (coreChart H.models.chartY q.1 q.2) ζ) with hg
  have e1 : dist (f p) (g p) ≤ ε / 2 := by
    have := (hn p (ball_subset_closedBall hp)).2
    exact (dist_eq_norm (f p) (g p)).le.trans this
  have e2 : dist (f p') (g p') ≤ ε / 2 := by
    have := (hn p' (ball_subset_closedBall hp')).2
    exact (dist_eq_norm (f p') (g p')).le.trans this
  have hH := brc_holderOnWith_dist_le (hn2.2.2.mono (ball_subset_ball (by norm_num))) hp hp'
  have := dist_triangle4 (g p) (f p) (f p') (g p')
  rw [dist_comm (g p) (f p)] at this
  linarith

end Existence
end EinsteinSmallDiameter
