import EinsteinSmallDiameter.Existence.BlowupCoreSplit4
import EinsteinSmallDiameter.Existence.ChartSystem
import EinsteinSmallDiameter.Existence.RegularityStep
import EinsteinSmallDiameter.Existence.BlowupCoreSplit5Aux1
import EinsteinSmallDiameter.Existence.BlowupCoreSplit5Aux2
import EinsteinSmallDiameter.Existence.BlowupCoreSplit5Aux3
import EinsteinSmallDiameter.Existence.PackageFieldsAux
import EinsteinSmallDiameter.Existence.BlowupFlatAuxA1

/-!
# Core blow-up, split 5: regularity and rescaling of the core kernel

* `core_kernel_smooth'` (same statement as `core_kernel_smooth`): in a chart `Φ` from `LocC1Holder`,
  the reading is `C^{1,α}` and (naturality `bcs4_dT_chart`) solves the LINEAR system
  `dTComponents (Φ^*phiNκ, Φ^*ζ) = 0` with a smooth positive background; `model_linear_system` +
  `quasilinear_regularity` (zero perturbation) make it `C^∞` near `0` (`bcs5_linear_regularity`), and
  `bcs2_isSmoothForm_of_charts` (with `m = ∞`) concludes.
* `core_kernel_rescale'` (same statement as `core_kernel_rescale`): `g(t, y) = (κt, y)`,
  `g^*(κ⁻³ phiNκ κ) = phiN` (`bcs5_phiN_pullback`); `IsKernelDT0` is invariant under `φ ↦ λ³φ`
  (`bcs5_kernel_smul`) and under pull-back by local diffeomorphisms (`bcs5_kernel_pullback`, from the
  generic `bcs4_*`); norms: `bcs5_formNorm_smul`, `bfA_formNorm_natural`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "V35" => EuclideanSpace ℝ (Fin 35)
local notation "W63" => EuclideanSpace ℝ (Fin 63)
local notation "R7" => EuclideanSpace ℝ (Fin 7)

variable {α : ℝ≥0}

/-- **Lemma (generic).** The reading of a smooth form in a smooth map is smooth. Proof: copy
`csAux_chartReading_contDiff_top` (`ChartSystem.lean`), which is the case of a scale chart; it only
uses `ContMDiff Φ` (`TauCeti.IsSmoothForm.mpullback`, `TauCeti.mpullback_apply`). -/
theorem bcs5_chartReading_smooth {N : Type} [TopologicalSpace N] [ChartedSpace E7 N]
    [IsManifold 𝓘₇ ∞ N] {k : ℕ} {Φ : E7 → N} (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    {u : TauCeti.RoughForm 𝓘₇ N ℝ k} (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) :
    ContDiff ℝ ∞ (chartReading Φ u) := by
  have hpull : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u) :=
    hu.mpullback hΦ
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u = chartReading Φ u := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have h := hpull.contDiffWithinAt_inChartAt_self z
  rw [hmp] at h
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading Φ u) z = chartReading Φ u := by
    funext w; exact chartSystem_model_inChartAt k (chartReading Φ u) z w
  rw [this] at h
  simp at h
  exact contDiffWithinAt_univ.1 h

/-- **Lemma (a smooth positive background is admissible on a small ball).** If `bg` is `C^∞` on
`B(0, r)` and positive at `0` (and `α ≤ 1`), then for some `c₀ ∈ (0, r]` and `C₀` it is an
`AdmissibleBg c₀ C₀ α` (`ChartSystem.lean`). Proof: positivity is an open condition
(`bfA_equiv_of_pos`/frame transport of `Assembly.exists_frame_bound`) and `bg` is continuous: positive
on `closedBall 0 (2c₀)`; `C^{2,α}` norm on `B(0,c₀)`: `bg` is `C³` on the compact `closedBall 0 (2c₀)`,
so `D²bg` is Lipschitz there, hence `α`-Hölder (`α ≤ 1`, bounded set), and the sup terms are finite;
metric bounds: `ω ↦ ‖frame ω v‖²` is the metric `g_ω(v,v)`, continuous in positive `ω`
(`formNorm_eq`-type frame-independence plus a local smooth frame `bfA_localFrame`), so bounded above and
below on the compact image. -/
theorem bcs5_admissible (hα1 : α ≤ 1) (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) {r : ℝ} (hr : 0 < r)
    (hsm : ContDiffOn ℝ ∞ (fun p : E7 => atPoint (k := 3) bg p) (ball 0 r))
    (hpos : IsPositive (atPoint (k := 3) bg 0)) :
    ∃ c₀ > 0, c₀ ≤ r ∧ ∃ C₀ : ℝ, AdmissibleBg c₀ C₀ α bg := by
  have hcont : ContinuousAt (fun p : E7 => atPoint (k := 3) bg p) 0 :=
    hsm.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  obtain ⟨δ, hδ, M, hM, hδp⟩ := bcs5a_metric_local hcont hpos
  set c₀ : ℝ := min (δ / 2) (r / 2) with hc₀
  have hc₀0 : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀r : c₀ ≤ r := (min_le_right _ _).trans (by linarith)
  have hc₀lt : c₀ < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hc₀δ : c₀ ≤ δ := (min_le_left _ _).trans (by linarith)
  have hne := bcs5a_holder2_ne_top (F := Alt 3) hα1 hc₀0 hc₀lt hsm
  set C₀ : ℝ := max M (holderENormOn 2 α (ball 0 c₀) (fun p : E7 => atPoint (k := 3) bg p)).toReal
    with hC₀
  have hMC : M ≤ C₀ := le_max_left _ _
  refine ⟨c₀, hc₀0, hc₀r, C₀, ⟨hsm.mono (ball_subset_ball hc₀r),
    fun p hp => (hδp p (ball_subset_ball hc₀δ hp)).1, ?_, fun p hp v => ?_⟩⟩
  · calc holderENormOn 2 α (ball 0 c₀) (fun p : E7 => atPoint (k := 3) bg p)
        = ENNReal.ofReal (holderENormOn 2 α (ball 0 c₀) (fun p : E7 => atPoint (k := 3) bg p)).toReal :=
          (ENNReal.ofReal_toReal hne).symm
      _ ≤ ENNReal.ofReal C₀ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · obtain ⟨h1, h2⟩ := (hδp p (ball_subset_ball hc₀δ hp)).2 v
    refine ⟨le_trans ?_ h1, le_trans h2 ?_⟩
    · gcongr
    · gcongr

/-- **Lemma (linear elliptic regularity of `𝒟_{𝖳,bg}`).** For an admissible background and a
`C^{1,α}` form `ζ` on `B(0, c₀)` with `dTComponents bg ζ = 0` there, `ζ` is `C^∞` near `0`.
Proof: `model_linear_system` (`ChartSystem.lean`, with `τ = 0`) gives a first-order system
`∑ⱼ Aⱼ∂ⱼu + Bu = cg(dTComponents bg ζ) = 0` for `u = cf ∘ ζ` with smooth `A`, `B`
(`Ah j p = symA (bg p) j`, `symA` smooth on positive forms) and Dirac factor `K`, `g`
(`DiracStruct`); on `U = ball 0 (c₀/2)` `u` is `HC α 1` (bounded with bounded `α`-Hölder derivative:
the Hölder bound `hH` and the bound of `Du` at one point give sup bounds on the bounded ball);
`quasilinear_regularity` (`RegularityStep.lean`) with `Eh = 0`, `Bh p w = B p`, `fh = 0`, `O = univ`
gives `ContDiffOn ℝ ∞ u U`; compose with `cf.symm`. -/
theorem bcs5_linear_regularity (hα : 0 < α) (hα1 : α < 1) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    {bg ζ : TauCeti.RoughForm 𝓘₇ E7 ℝ 3} (hbg : AdmissibleBg c₀ C₀ α bg)
    (hζ : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) ζ p) (ball 0 c₀)) {C : ℝ≥0}
    (hH : HolderOnWith C α (fderiv ℝ (fun p : E7 => atPoint (k := 3) ζ p)) (ball 0 c₀))
    (heq : ∀ p ∈ ball (0 : E7) c₀, dTComponents bg ζ p = 0) :
    ∃ r > 0, ContDiffOn ℝ ∞ (fun p : E7 => atPoint (k := 3) ζ p) (ball 0 r) := by
  obtain ⟨cf, cg, symA, symK, symG, symB, hA, hK, hG, hB, hfac, hsymm, hbd, hmain⟩ :=
    chart_symbol_system
  obtain ⟨Λ, hΛ, hbdΛ⟩ := hbd C₀
  let U : Set R7 := ball 0 c₀
  have hU : IsOpen U := isOpen_ball
  let bgf : R7 → Alt 3 := fun p => atPoint (k := 3) bg (show E7 from p)
  have hpos : ∀ p ∈ U, IsPositive (bgf p) := fun p hp => hbg.pos p hp
  have hbgs : ContDiffOn ℝ ∞ bgf U := hbg.smooth
  have hmaps : MapsTo bgf U {w : Alt 3 | IsPositive w} := fun p hp => hpos p hp
  let Ah : Fin 7 → R7 → (V35 →L[ℝ] W63) := fun j p => symA (bgf p) j
  let Kh : Fin 7 → R7 → (W63 →L[ℝ] V35) := fun j p => symK (bgf p) j
  let gh : R7 → Matrix (Fin 7) (Fin 7) ℝ := fun p => symG (bgf p)
  have hS : DiracStruct Λ⁻¹ Λ Ah Kh gh U := by
    refine ⟨hU, fun j => (hA j).comp hbgs hmaps, fun j => (hK j).comp hbgs hmaps, ?_, ?_, ?_, ?_⟩
    · intro x hx j
      exact ((hbdΛ (bgf x) (hpos x hx) (hbg.metric x hx)).1 j)
    · intro x hx i j
      exact hfac (bgf x) (hpos x hx) i j
    · intro x hx i j
      exact hsymm (bgf x) (hpos x hx) i j
    · intro x hx ξ
      exact (hbdΛ (bgf x) (hpos x hx) (hbg.metric x hx)).2 ξ
  -- the coordinates of `ζ`
  let u : R7 → V35 := fun q => cf (atPoint (k := 3) ζ (show E7 from q))
  have hζ' : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) ζ p) U := hζ
  have hu1 : ContDiffOn ℝ 1 u U := cf.contDiff.comp_contDiffOn hζ'
  -- derivative of `u`
  have hfd : ∀ p ∈ U, fderiv ℝ u p = (cf : Alt 3 →L[ℝ] V35).comp
      (fderiv ℝ (fun q : E7 => atPoint (k := 3) ζ q) p) := by
    intro p hp
    exact ContinuousLinearEquiv.comp_fderiv (iso := cf) (f := fun q : E7 => atPoint (k := 3) ζ q) (x := p)
  -- Hölder derivative
  have hHu : HolderOnWith (‖(cf : Alt 3 →L[ℝ] V35)‖₊ * C) α (fderiv ℝ u) U := by
    refine SchauderAux.holderOnWith_of_dist_le fun x hx y hy => ?_
    rw [dist_eq_norm, hfd x hx, hfd y hy]
    have h1 := hH.dist_le hx hy
    rw [dist_eq_norm] at h1
    have h2 : ∀ L1 L2 : E7 →L[ℝ] Alt 3, ‖(cf : Alt 3 →L[ℝ] V35).comp L1 - (cf : Alt 3 →L[ℝ] V35).comp L2‖ ≤
        ‖(cf : Alt 3 →L[ℝ] V35)‖ * ‖L1 - L2‖ := by
      intro L1 L2
      rw [← ContinuousLinearMap.comp_sub]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    refine (h2 _ _).trans ?_
    calc ‖(cf : Alt 3 →L[ℝ] V35)‖ * ‖fderiv ℝ (fun q : E7 => atPoint (k := 3) ζ q) (show E7 from x) -
          fderiv ℝ (fun q : E7 => atPoint (k := 3) ζ q) (show E7 from y)‖
        ≤ ‖(cf : Alt 3 →L[ℝ] V35)‖ * (C * dist x y ^ (α : ℝ)) := by gcongr; exact h1
      _ = ((‖(cf : Alt 3 →L[ℝ] V35)‖₊ * C : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        push_cast; ring
  have hHC : HC α 1 U u := by
    refine HC_succ_iff.2 ⟨hu1.differentiableOn (by norm_num), fun j => HC_zero_iff.2 ⟨?_, fun y hy => ?_⟩⟩
    · exact (hu1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    · obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU y hy
      exact ⟨r, hr, hrU, _, (holderOnWith_pd_of_fderiv hHu j).mono hrU⟩
  let Bm : R7 → (V35 →L[ℝ] W63) := fun p =>
    symB (atPoint (k := 3) bg (show E7 from p)) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p)
  have hfdbg : ContDiffOn ℝ ∞ (fun p : E7 => fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) U :=
    hbgs.fderiv_of_isOpen hU (by simp)
  have hBm : ContDiffOn ℝ ∞ Bm U := by
    have h1 : ContDiffOn ℝ ∞ (fun p : E7 => (atPoint (k := 3) bg p,
        fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p)) U := hbgs.prodMk hfdbg
    exact hB.comp h1 (fun p hp => ⟨hpos p hp, mem_univ _⟩)
  obtain ⟨ε₀, hε₀, Hq⟩ := quasilinear_regularity (N := 35) (R := 63) hα hα1 (lam := Λ⁻¹) (Lam := Λ)
    (inv_pos.2 hΛ)
  have key : ContDiffOn ℝ ∞ u U := by
    refine Hq (U := U) (O := univ) (A := Ah) (K := Kh) (g := gh)
      (Eh := fun j p w => (0 : V35 →L[ℝ] W63)) (Bh := fun p w => Bm p) (fh := fun p w => (0 : W63))
      (u := u) hS isOpen_univ ?_ ?_ ?_ hHC (fun p _ => mem_univ _) ?_ ?_
    · intro j; exact contDiffOn_const
    · exact hBm.comp contDiffOn_fst (fun q hq => hq.1)
    · exact contDiffOn_const
    · intro p _ j; simpa using hε₀.le
    · intro p hp
      have hm := hmain U bg ζ hU (hbg.smooth.of_le (by simp)) hpos hζ' p hp
      have h0 : dTComponents bg ζ p = 0 := heq p hp
      rw [h0, map_zero] at hm
      simpa using hm.symm
  refine ⟨c₀, hc₀, ?_⟩
  have : (fun p : E7 => atPoint (k := 3) ζ p) = fun p => cf.symm (u p) := by
    funext p; simp [u]
  rw [this]
  exact cf.symm.contDiff.comp_contDiffOn key

/-- **Lemma (assembly: regularity of the core kernel).** Same statement as
`core_kernel_smooth` (`BlowupCore.lean`). Proof: `bcs2_isSmoothForm_of_charts` with `m = ∞`; at `q`
take `Φ, r, C` from `hH`; shrink `r` so that `mfderiv Φ` is invertible on `B(0, r)` (`bcs1_inv_nhds`);
`(bcs4_isKernel_iff_dT _ _ (bcs3_phiNκ_positive …)).2 hker` gives `dTComponents (phiNκ κ) ζ = 0`
everywhere, hence by `bcs4_dT_chart` (`V = B(0,r)`, `hc := hΦ.contMDiffOn`) `dTComponents (Φ^*phiNκ,
Φ^*ζ) = 0` on `B(0, r)`; the background `Φ^*phiNκ` is `C^∞` (`bcs5_chartReading_smooth`,
`bcs3_phiNκ_smooth`) and positive at `0` (`bcs3_reading_pos`); `bcs5_admissible` gives `c₀ ≤ r`;
`bcs5_linear_regularity` on `B(0, c₀)` (restrict `hH` and `ContDiffOn` to the smaller ball). -/
theorem core_kernel_smooth' (Y : CoreY) {κ : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hα1 : α < 1)
    (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (h1 : TauCeti.IsSmoothForm 𝓘₇ 1 ζ)
    (hH : LocC1Holder α ζ)
    (hker : IsKernelDT0 (phiNκ Y κ) ζ) : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ := by
  refine bcs2_isSmoothForm_of_charts (⊤ : ℕ∞) ζ fun q => ?_
  obtain ⟨Φ, hΦ, h0, hinv, r, hr, C, hcd, hHold⟩ := hH q
  obtain ⟨r1, hr1, hinv1⟩ := bcs1_inv_nhds hΦ hinv
  set r' := min r r1 with hr'
  have hr'pos : 0 < r' := lt_min hr hr1
  have hsub : ball (0 : E7) r' ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hinvb : ∀ p ∈ ball (0 : E7) r', (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible := fun p hp =>
    hinv1 p (by
      have := ball_subset_ball (min_le_right r r1) hp
      simpa using this)
  have hpos := bcs3_phiNκ_positive Y hκ.ne'
  have hdT := (bcs4_isKernel_iff_dT (phiNκ Y κ) ζ hpos).2 hker
  have hsm1 := bcs3_phiNκ_smooth Y κ
  have hbgsm : ContDiff ℝ ∞ (chartReading Φ (phiNκ Y κ)) := bcs5_chartReading_smooth hΦ hsm1
  have hchart := bcs4_dT_chart (phiNκ Y κ) ζ hsm1 hpos h1 (c := Φ) (V := ball 0 r') isOpen_ball
    hΦ.contMDiffOn hinvb
  have hbgpos : IsPositive (atPoint (k := 3) (chartReading Φ (phiNκ Y κ)) 0) :=
    bcs3_reading_pos Y hκ.ne' hinv
  obtain ⟨c₀, hc₀, hc₀r, C₀, hadm⟩ := bcs5_admissible hα1.le (chartReading Φ (phiNκ Y κ)) hr'pos
    (hbgsm.contDiffOn) hbgpos
  have hcb : ball (0 : E7) c₀ ⊆ ball 0 r' := ball_subset_ball hc₀r
  have heq : ∀ p ∈ ball (0 : E7) c₀, dTComponents (chartReading Φ (phiNκ Y κ)) (chartReading Φ ζ) p = 0 := by
    intro p hp
    rw [hchart p (hcb hp), hdT (Φ p)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext v; rfl)
  obtain ⟨r2, hr2, hsm⟩ := bcs5_linear_regularity hα hα1 hc₀ hadm
    (hcd.mono (hcb.trans hsub)) (hHold.mono (hcb.trans hsub)) heq
  refine ⟨Φ, hΦ, h0, hinv, min r2 r', lt_min hr2 hr'pos, ?_⟩
  exact hsm.mono (ball_subset_ball (min_le_left _ _))

/-- **Lemma (scaling of the pointwise norm).** For positive `w` and `λ > 0`:
`|η|_{λ³w} = λ^{-k} |η|_w` for a `k`-form `η`. Proof: `w = A^*φ₀` gives `λ³w = (λA)^*φ₀`; `formNorm` does
not depend on the chosen frame (`formNorm_eq`, as used in `bfA_continuousOn_formNorm`); then
`pullAlt ((λA)⁻¹) η = λ^{-k} • pullAlt (A⁻¹) η` (multilinearity) and `norm_smul`. -/
theorem bcs5_formNorm_smul {k : ℕ} {w : Alt 3} (hw : IsPositive w) {lam : ℝ} (hlam : 0 < lam)
    (η : Alt k) : formNorm (lam ^ 3 • w) η = (lam ^ k)⁻¹ * formNorm w η := by
  obtain ⟨A, rfl⟩ := hw
  let L : E7 ≃L[ℝ] E7 := (LinearEquiv.smulOfNeZero ℝ E7 lam hlam.ne').toContinuousLinearEquiv
  let e : E7 ≃L[ℝ] E7 := A.trans L
  have he : (e : E7 →L[ℝ] E7) = lam • (A : E7 →L[ℝ] E7) := by
    ext v; simp [e, L]
  have hes : ((e.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      lam⁻¹ • ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    ext v
    simp [e, L, Units.smul_def, map_smul]
  have h1 : lam ^ 3 • pullAlt (A : E7 →L[ℝ] E7) stdPhi = pullAlt (e : E7 →L[ℝ] E7) stdPhi := by
    rw [he, csAux_pullAlt_smul]
  rw [h1, formNorm_eq, formNorm_eq, hes, csAux_pullAlt_smul, norm_smul]
  simp [inv_pow, abs_of_pos hlam]

/-- **Lemma (scale invariance of the kernel equation).** For a smooth background positive
everywhere and `λ > 0`, `IsKernelDT0 φ ζ → IsKernelDT0 (λ³φ) ζ`.
Proof: pointwise homogeneity at positive `w` (all three operators are built from the frame of `w`,
and `frame (λ³w)` may be taken `λ·frame w` up to `G₂`, under which the standard operators are
invariant: `csn_stab_symm`, `csn_opT_stab`, `csn_starφ_pullAlt`): `opSφ (λ³w) = opSφ w`,
`opTφ (λ³w) = opTφ w`, `starφ (λ³w)` on `k`-forms `= λ^{7-2k} starφ w`, `inner2φ (λ³w) = λ⁻⁴ inner2φ w`,
`inner3φ (λ³w) = λ⁻⁶ inner3φ w`; hence `d(∗𝖲ζ)` scales by `λ`, `codiff3` by `λ⁻²`, and both terms of
`gaugeFun` by `λ⁻³`; `mextDeriv (λ³φ) = λ³ mextDeriv φ` (linearity). -/
theorem bcs5_kernel_smul {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    (φ ζ : TauCeti.RoughForm 𝓘₇ N ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hpos : ∀ q, IsPositive (φ q)) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) {lam : ℝ} (hlam : 0 < lam)
    (hker : IsKernelDT0 φ ζ) : IsKernelDT0 (fun q => lam ^ 3 • φ q) ζ := by
  have hpos' : ∀ q, IsPositive (lam ^ 3 • φ q) := fun q => csAux_isPositive_smul (hpos q) hlam.ne'
  have h0 := (bcs4_isKernel_iff_dT φ ζ hpos).2 hker
  refine (bcs4_isKernel_iff_dT (fun q => lam ^ 3 • φ q) ζ hpos').1 fun q => ?_
  have hq := h0 q
  have hq1 : atPoint (k := 4) (TauCeti.mextDeriv ζ) q = 0 := congrArg Prod.fst hq
  have hq2 : atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => (fderiv ℝ Theta (φ y) (ζ y) : Alt 4))) q = 0 := congrArg (fun t => t.2.1) hq
  have hq3 : atPoint (k := 1) (gaugeForm φ (fun y => opTφ (φ y) (ζ y))) q = 0 :=
    congrArg (fun t => t.2.2) hq
  refine Prod.ext hq1 (Prod.ext ?_ ?_)
  · have hf : (fun y => (fderiv ℝ Theta (lam ^ 3 • φ y) (ζ y) : Alt 4)) =
        fun y => lam • (fderiv ℝ Theta (φ y) (ζ y) : Alt 4) :=
      funext fun y => bcs5a_fderivTheta (hpos y) hlam.ne' (ζ y)
    have hm := bcs5a_mextDeriv_smul (N := N) (k := 4) lam (fun y => (fderiv ℝ Theta (φ y) (ζ y) : Alt 4))
    show atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => (fderiv ℝ Theta (lam ^ 3 • φ y) (ζ y) : Alt 4))) q = 0
    have e1 := (congrArg (fun f : N → Alt 4 => atPoint (k := 5) (TauCeti.mextDeriv f) q) hf).trans
      (congrFun hm q)
    rw [e1, hq2, smul_zero]
  · have hT : (fun y => opTφ (lam ^ 3 • φ y) (ζ y)) = fun y => opTφ (φ y) (ζ y) :=
      funext fun y => bcs5a_opTφ (hpos y) hlam.ne' (ζ y)
    have hg : atPoint (k := 1) (gaugeForm (fun q => lam ^ 3 • φ q)
        (fun y => opTφ (lam ^ 3 • φ y) (ζ y))) q = 0 := by
      rw [hT]
      ext v
      have k1 := csn_gaugeForm_apply (fun q => lam ^ 3 • φ q) (fun y => opTφ (φ y) (ζ y)) q v
      have k2 := csn_gaugeForm_apply φ (fun y => opTφ (φ y) (ζ y)) q v
      have k3 := bcs5a_gaugeFun φ (fun y => opTφ (φ y) (ζ y)) hpos hlam.ne' q (v 0)
      have h5 : gaugeFun φ (fun y => opTφ (φ y) (ζ y)) q (v 0) = 0 := by
        rw [← k2]; exact congrArg (fun f : Alt 1 => f v) hq3
      exact k1.trans (by rw [k3, h5, mul_zero] : _ = (0 : ℝ))
    exact hg

/-- Pull-back by an invertible linear map is injective on forms. -/
theorem bcs5a_comp_eq_zero {k : ℕ} (e : E7 ≃L[ℝ] E7) (η : Alt k)
    (h : η.compContinuousLinearMap (e : E7 →L[ℝ] E7) = 0) : η = 0 := by
  ext v
  have := congrArg (fun f : Alt k => f (fun i => e.symm (v i))) h
  have h2 : (⇑(e : E7 →L[ℝ] E7) ∘ fun i => e.symm (v i)) = v := by funext i; simp
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at this
  rw [h2] at this
  simpa using this

/-- **Kernel pullback** (hypothesis `[T2Space N]`, needed by the black
box `bcs4_dT_chart`, whose statement carries it; automatic for `E3 × Y`). -/
theorem bcs5_kernel_pullback' {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E7 N]
    [IsManifold 𝓘₇ ∞ N] (g : N → N) (hg : ContMDiff 𝓘₇ 𝓘₇ ∞ g)
    (hginv : ∀ q, (mfderiv 𝓘₇ 𝓘₇ g q).IsInvertible) (φ ζ : TauCeti.RoughForm 𝓘₇ N ℝ 3)
    (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ) (hpos : ∀ q, IsPositive (φ q))
    (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (hker : IsKernelDT0 φ ζ) :
    IsKernelDT0 (TauCeti.mpullback 𝓘₇ 𝓘₇ g φ) (TauCeti.mpullback 𝓘₇ 𝓘₇ g ζ) := by
  have hgp : ∀ q, IsPositive (TauCeti.mpullback 𝓘₇ 𝓘₇ g φ q) := by
    intro q
    obtain ⟨e, he⟩ : ∃ e : E7 ≃L[ℝ] E7, (e : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ g q := hginv q
    have : TauCeti.mpullback 𝓘₇ 𝓘₇ g φ q = pullAlt (e : E7 →L[ℝ] E7) (φ (g q)) := by
      rw [he]; ext v; rfl
    rw [this]
    exact isPositive_pullAlt (hpos _) e
  have hφs : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mpullback 𝓘₇ 𝓘₇ g φ) := hφ.mpullback hg
  have hζs : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.mpullback 𝓘₇ 𝓘₇ g ζ) :=
    hζ.mpullback (hg.of_le (by simp))
  have h0 := (bcs4_isKernel_iff_dT φ ζ hpos).2 hker
  refine (bcs4_isKernel_iff_dT _ _ hgp).1 fun q => ?_
  obtain ⟨Φ, hΦ, h0', hinv⟩ := bcs1_exists_chart q
  obtain ⟨r, hr, hinvb⟩ := bcs1_inv_nhds hΦ hinv
  have hgΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ (g ∘ Φ) := hg.comp hΦ
  have hmd : ∀ p, mfderiv 𝓘₇ 𝓘₇ (g ∘ Φ) p = (mfderiv 𝓘₇ 𝓘₇ g (Φ p)).comp (mfderiv 𝓘₇ 𝓘₇ Φ p) :=
    fun p => mfderiv_comp p (hg.mdifferentiableAt (by simp)) (hΦ.mdifferentiableAt (by simp))
  have hinv2 : ∀ p ∈ ball (0 : E7) r, (mfderiv 𝓘₇ 𝓘₇ (g ∘ Φ) p).IsInvertible := by
    intro p hp
    rw [hmd p]
    exact (hginv _).comp (hinvb p hp)
  have hread : ∀ {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ N ℝ k),
      chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ g u) = chartReading (g ∘ Φ) u := by
    intro k u
    funext p
    unfold chartReading
    rw [hmd p]
    rfl
  have c1 := bcs4_dT_chart _ _ hφs hgp hζs (c := Φ) (V := ball 0 r) isOpen_ball
    hΦ.contMDiffOn hinvb 0 (mem_ball_self hr)
  have c2 := bcs4_dT_chart φ ζ hφ hpos hζ (c := g ∘ Φ) (V := ball 0 r) isOpen_ball
    hgΦ.contMDiffOn hinv2 0 (mem_ball_self hr)
  rw [hread, hread] at c1
  rw [c1] at c2
  have h00 := h0 ((g ∘ Φ) 0)
  rw [show (g ∘ Φ) 0 = g (Φ 0) from rfl] at h00 c2
  rw [h00] at c2
  obtain ⟨e, he⟩ : ∃ e : E7 ≃L[ℝ] E7, (e : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ Φ 0 := hinv
  rw [h0'] at c2
  have c21 := congrArg Prod.fst c2
  have c22 := congrArg (fun t => t.2.1) c2
  have c23 := congrArg (fun t => t.2.2) c2
  simp only at c21 c22 c23
  have c21' := c21.trans (by ext v; rfl)
  have c22' := c22.trans (by ext v; rfl)
  have c23' := c23.trans (by ext v; rfl)
  rw [← he] at c21' c22' c23'
  exact Prod.ext (bcs5a_comp_eq_zero e _ c21') (Prod.ext (bcs5a_comp_eq_zero e _ c22')
    (bcs5a_comp_eq_zero e _ c23'))

/-- **Lemma (the dilation of the `ℝ³` factor).** With `g(t, y) = (κt, y)`:
`g^*(κ⁻³ phiNκ κ) = phiN`. Proof: `mfderiv g q = e37 ∘ (κ·id × id) ∘ e37⁻¹` in the product chart
(`coreN_mfderiv_coord`, `coreN_mfderiv_snd`, `CoreModelForm.lean`); hence `g^*dxⁱ = κ dxⁱ`
(`dxN_apply`) and `g^*Wᵢ = Wᵢ` (`WN_apply`: it only sees the `E4` part); so
`g^*phiNκ κ = κ³ dx¹²³ + κ²·κ ∑ dxⁱ ∧ Wᵢ = κ³ phiN` (`TauCeti.mpullback_apply`, multilinearity of the
wedge products). -/
theorem bcs5_phiN_pullback (Y : CoreY) {κ : ℝ} (hκ : 0 < κ) :
    TauCeti.mpullback 𝓘₇ 𝓘₇ (fun q : E3 × Y.ah.Y => (κ • q.1, q.2))
      (fun q => (κ ^ 3)⁻¹ • phiNκ Y κ q) = phiN Y := by
  set g : E3 × Y.ah.Y → E3 × Y.ah.Y := fun q => (κ • q.1, q.2) with hg
  have hgs : ContMDiff 𝓘₇ 𝓘₇ ∞ g := bcs5a_dilate_smooth Y κ
  have hgd : MDifferentiable 𝓘₇ 𝓘₇ g := hgs.mdifferentiable (by simp)
  have hdx : ∀ i, TauCeti.mpullback 𝓘₇ 𝓘₇ g (dxN Y i) = κ • dxN Y i := by
    intro i
    unfold dxN
    rw [TauCeti.mpullback_mextDeriv_ofFunction hgd
      ((CoreStep1Aux.contMDiff_coordN Y i).mdifferentiable (by simp))]
    have : ((fun q : E3 × Y.ah.Y => q.1 i) ∘ g) = κ • (fun q : E3 × Y.ah.Y => q.1 i) := by
      funext q; simp [hg]
    rw [this, TauCeti.RoughForm.ofFunction_smul, TauCeti.mextDeriv_smul]
  have hW : ∀ i, TauCeti.mpullback 𝓘₇ 𝓘₇ g (WN Y i) = WN Y i := by
    intro i
    unfold WN
    rw [← TauCeti.mpullback_comp hgd ((CoreStep1Aux.contMDiff_sndN Y).mdifferentiable (by simp))]
    rfl
  have hdx' : ∀ i p, (atPoint (dxN Y i) (g p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ g p) =
      κ • atPoint (dxN Y i) p := by
    intro i p
    have := congrFun (hdx i) p
    ext v
    have h2 := congrArg (fun f => f v) this
    simp only [TauCeti.mpullback_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply] at h2
    exact h2
  have hW' : ∀ i p, (atPoint (WN Y i) (g p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ g p) =
      atPoint (WN Y i) p := by
    intro i p
    have := congrFun (hW i) p
    ext v
    have h2 := congrArg (fun f => f v) this
    simp only [TauCeti.mpullback_apply] at h2
    exact h2
  funext p
  have hap : TauCeti.mpullback 𝓘₇ 𝓘₇ g (fun q => (κ ^ 3)⁻¹ • phiNκ Y κ q) p =
      ((κ ^ 3)⁻¹ • phiNκ Y κ (g p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ g p) := by
    ext v
    simp only [TauCeti.mpullback_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl
  rw [hap]
  let L : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ g p
  let P : Alt 3 →L[ℝ] Alt 3 := ContinuousAlternatingMap.compContinuousLinearMapCLM L
  have hP : ∀ x : Alt 3, x.compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ g p) = P x := fun _ => rfl
  have hw : ∀ {k l : ℕ} (a : Alt k) (b : Alt l),
      (ContinuousAlternatingMap.wedge a b : Alt (k + l)).compContinuousLinearMap L =
        ContinuousAlternatingMap.wedge (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) :=
    fun a b => (ContinuousAlternatingMap.wedge_compContinuousLinearMap L a b).symm
  change P ((κ ^ 3)⁻¹ • phiNκ Y κ (g p)) = phiN Y p
  have hdx2 : ∀ i, (atPoint (dxN Y i) (g p)).compContinuousLinearMap L = κ • atPoint (dxN Y i) p :=
    fun i => hdx' i p
  have hW2 : ∀ i, (atPoint (WN Y i) (g p)).compContinuousLinearMap L = atPoint (WN Y i) p :=
    fun i => hW' i p
  have e1 : ∀ i, P (ContinuousAlternatingMap.wedge (atPoint (dxN Y i) (g p)) (atPoint (WN Y i) (g p)) :
      Alt 3) = κ • (ContinuousAlternatingMap.wedge (atPoint (dxN Y i) p) (atPoint (WN Y i) p) : Alt 3) := by
    intro i
    change (ContinuousAlternatingMap.wedge (atPoint (dxN Y i) (g p)) (atPoint (WN Y i) (g p)) :
      Alt 3).compContinuousLinearMap L = _
    rw [hw, hdx2, hW2, ContinuousAlternatingMap.wedge_smul_left]
  have e2 : P (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 0) (g p))
      (atPoint (dxN Y 1) (g p))) (atPoint (dxN Y 2) (g p)) : Alt 3) =
      κ ^ 3 • (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 0) p)
      (atPoint (dxN Y 1) p)) (atPoint (dxN Y 2) p) : Alt 3) := by
    change (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 0) (g p))
      (atPoint (dxN Y 1) (g p))) (atPoint (dxN Y 2) (g p)) : Alt 3).compContinuousLinearMap L = _
    rw [hw, hw, hdx2, hdx2, hdx2]
    simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right,
      smul_smul]
    congr 1
    ring
  have hphi : phiNκ Y κ (g p) =
      (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 0) (g p))
        (atPoint (dxN Y 1) (g p))) (atPoint (dxN Y 2) (g p)) : Alt 3) +
      ∑ i, (κ ^ 2) • (ContinuousAlternatingMap.wedge (atPoint (dxN Y i) (g p))
        (atPoint (WN Y i) (g p)) : Alt 3) := rfl
  have hphi0 : phiN Y p =
      (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 0) p)
        (atPoint (dxN Y 1) p)) (atPoint (dxN Y 2) p) : Alt 3) +
      ∑ i, (ContinuousAlternatingMap.wedge (atPoint (dxN Y i) p) (atPoint (WN Y i) p) : Alt 3) := rfl
  show P ((κ ^ 3)⁻¹ • ((ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge
        (atPoint (dxN Y 0) (g p)) (atPoint (dxN Y 1) (g p))) (atPoint (dxN Y 2) (g p)) : Alt 3) +
      ∑ i, (κ ^ 2) • (ContinuousAlternatingMap.wedge (atPoint (dxN Y i) (g p))
        (atPoint (WN Y i) (g p)) : Alt 3))) =
      (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 0) p)
        (atPoint (dxN Y 1) p)) (atPoint (dxN Y 2) p) : Alt 3) +
      ∑ i, (ContinuousAlternatingMap.wedge (atPoint (dxN Y i) p) (atPoint (WN Y i) p) : Alt 3)
  rw [P.map_smul, P.map_add, e2]
  have hs : P (∑ i : Fin 3, κ ^ 2 • (ContinuousAlternatingMap.wedge (atPoint (dxN Y i) (g p))
      (atPoint (WN Y i) (g p)) : Alt 3)) = ∑ i : Fin 3, κ ^ 3 • (ContinuousAlternatingMap.wedge
        (atPoint (dxN Y i) p) (atPoint (WN Y i) p) : Alt 3) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.map_smul, e1, smul_smul]
    congr 1
  rw [hs, ← Finset.smul_sum, ← smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero 3 hκ.ne'), one_smul]

/-- **Lemma (assembly: rescaling to `κ = 1`).** Same statement as `core_kernel_rescale`
(`BlowupCore.lean`). Proof: `g(t, y) = (κt, y)` (smooth, invertible differential, bijective with inverse
`(κ⁻¹t, y)`), `ζ' := mpullback g ζ`. Smooth: `hs.mpullback`. Kernel: `bcs5_kernel_smul` with
`λ = κ⁻¹` (`(κ⁻¹)³ = (κ³)⁻¹`), then `bcs5_kernel_pullback`, then `bcs5_phiN_pullback`. Decay: at `q`,
`formNorm (phiN q) (ζ' q) = formNorm ((κ³)⁻¹ phiNκ (g q)) (ζ (g q))` (`bfA_formNorm_natural` with the
equivalence `mfderiv g q`, after rewriting `phiN` by `bcs5_phiN_pullback`) `= κ³ formNorm (phiNκ (g q))
(ζ (g q))` (`bcs5_formNorm_smul`, `λ = κ⁻¹`, `k = 3`) `≤ κ³ C (κ max(r, 1))^δ` (`r ((g q).2) = r q.2`)
`≤ κ³ |C| κ^δ 2^{-δ} (1 + r)^δ` (`max(r,1) ≥ (1+r)/2`, `δ < 0`: `Real.rpow_le_rpow_of_nonpos`,
`Real.mul_rpow`). Non-vanishing: `ζ' (κ⁻¹p₁, p₂) = ζ p ∘ mfderiv g _ ≠ 0` (an equivalence). -/
theorem core_kernel_rescale' (Y : CoreY) {κ δ C : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : δ < 0)
    (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (hs : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ)
    (hker : IsKernelDT0 (phiNκ Y κ) ζ)
    (hdec : ∀ p, formNorm (phiNκ Y κ p) (ζ p) ≤ C * (κ * max (Y.ah.r p.2) 1) ^ δ)
    (hne : ∃ p, ζ p ≠ 0) :
    ∃ (ζ' : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (C' : ℝ), TauCeti.IsSmoothForm 𝓘₇ ∞ ζ' ∧
      IsKernelDT0 (phiN Y) ζ' ∧ (∀ p, formNorm (phiN Y p) (ζ' p) ≤ C' * (1 + Y.ah.r p.2) ^ δ) ∧
      ∃ p, ζ' p ≠ 0 := by
  set g : E3 × Y.ah.Y → E3 × Y.ah.Y := fun q => (κ • q.1, q.2) with hg
  set g' : E3 × Y.ah.Y → E3 × Y.ah.Y := fun q => (κ⁻¹ • q.1, q.2) with hg'
  have hgs : ContMDiff 𝓘₇ 𝓘₇ ∞ g := bcs5a_dilate_smooth Y κ
  have hgs' : ContMDiff 𝓘₇ 𝓘₇ ∞ g' := bcs5a_dilate_smooth Y κ⁻¹
  have hgg' : ∀ q, g' (g q) = q := by
    intro q; simp [hg, hg', smul_smul, inv_mul_cancel₀ hκ.ne']
  have hg'g : ∀ q, g (g' q) = q := by
    intro q; simp [hg, hg', smul_smul, mul_inv_cancel₀ hκ.ne']
  have hginv : ∀ q, (mfderiv 𝓘₇ 𝓘₇ g q).IsInvertible := by
    intro q
    have hd : MDifferentiableAt 𝓘₇ 𝓘₇ g q := hgs.mdifferentiableAt (by simp)
    have hd' : ∀ q', MDifferentiableAt 𝓘₇ 𝓘₇ g' q' := fun q' => hgs'.mdifferentiableAt (by simp)
    have c1 : mfderiv 𝓘₇ 𝓘₇ (g' ∘ g) q = (mfderiv 𝓘₇ 𝓘₇ g' (g q)).comp (mfderiv 𝓘₇ 𝓘₇ g q) :=
      mfderiv_comp q (hd' _) hd
    have e1 : (g' ∘ g) = id := funext hgg'
    rw [e1, mfderiv_id] at c1
    have c2 : mfderiv 𝓘₇ 𝓘₇ (g ∘ g') (g q) =
        (mfderiv 𝓘₇ 𝓘₇ g (g' (g q))).comp (mfderiv 𝓘₇ 𝓘₇ g' (g q)) :=
      mfderiv_comp (g q) (hgs.mdifferentiableAt (by simp)) (hd' _)
    have e2 : (g ∘ g') = id := funext hg'g
    rw [e2, mfderiv_id] at c2
    have e3 : (mfderiv 𝓘₇ 𝓘₇ g (g' (g q)) : E7 →L[ℝ] E7) = (mfderiv 𝓘₇ 𝓘₇ g q : E7 →L[ℝ] E7) := by
      rw [hgg' q]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := mfderiv 𝓘₇ 𝓘₇ g' (g q)) ?_ c1.symm
    rw [← e3]
    exact c2.symm
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ
  have hs1 : TauCeti.IsSmoothForm 𝓘₇ 1 ζ := hs.of_le (by simp)
  have hpos0 : ∀ q, IsPositive (phiNκ Y κ q) := fun q => bcs3_phiNκ_positive Y hκ.ne' q
  have hpos1 : ∀ q, IsPositive (κ⁻¹ ^ 3 • phiNκ Y κ q) :=
    fun q => csAux_isPositive_smul (hpos0 q) hκi.ne'
  have hφeq : (fun q => (κ ^ 3)⁻¹ • phiNκ Y κ q) = fun q => κ⁻¹ ^ 3 • phiNκ Y κ q := by
    funext q; rw [inv_pow]
  have hφs : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun q => (κ ^ 3)⁻¹ • phiNκ Y κ q) :=
    (bcs3_phiNκ_smooth Y κ).smul ((κ ^ 3)⁻¹)
  have hpos2 : ∀ q, IsPositive ((κ ^ 3)⁻¹ • phiNκ Y κ q) := by
    intro q; have := hpos1 q; rwa [inv_pow] at this
  have k1 := bcs5_kernel_smul (phiNκ Y κ) ζ (bcs3_phiNκ_smooth Y κ) hpos0 hs1 hκi hker
  have k1' : IsKernelDT0 (fun q => (κ ^ 3)⁻¹ • phiNκ Y κ q) ζ := by rw [hφeq]; exact k1
  have k2 := bcs5_kernel_pullback' g hgs hginv _ ζ hφs hpos2 hs1 k1'
  rw [bcs5_phiN_pullback Y hκ] at k2
  refine ⟨TauCeti.mpullback 𝓘₇ 𝓘₇ g ζ, κ ^ 3 * |C| * κ ^ δ / 2 ^ δ, hs.mpullback hgs, k2, ?_, ?_⟩
  · intro p
    obtain ⟨e, he⟩ : ∃ e : E7 ≃L[ℝ] E7, (e : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ g p := hginv p
    obtain ⟨w, hw⟩ : ∃ w : Alt 3, w = κ⁻¹ ^ 3 • (phiNκ Y κ (g p) : Alt 3) := ⟨_, rfl⟩
    obtain ⟨η, hη⟩ : ∃ η : Alt 3, η = (ζ (g p) : Alt 3) := ⟨_, rfl⟩
    have hphi : phiN Y p = pullAlt (e : E7 →L[ℝ] E7) w := by
      have := congrFun (bcs5_phiN_pullback Y hκ) p
      rw [← this, he, hw, inv_pow]
      ext v; rfl
    have hz : TauCeti.mpullback 𝓘₇ 𝓘₇ g ζ p = pullAlt (e : E7 →L[ℝ] E7) η := by
      rw [he, hη]; ext v; rfl
    have hwpos : IsPositive w := by rw [hw]; exact hpos1 (g p)
    have key : formNorm w η = (κ⁻¹ ^ 3)⁻¹ * formNorm (phiNκ Y κ (g p)) (ζ (g p)) := by
      rw [hw, hη]; exact bcs5_formNorm_smul (hpos0 (g p)) hκi _
    rw [hphi, hz, bfA_formNorm_natural hwpos e η, key]
    have hd : formNorm (phiNκ Y κ (g p)) (ζ (g p)) ≤ C * (κ * max (Y.ah.r p.2) 1) ^ δ := hdec (g p)
    set r := Y.ah.r p.2 with hr
    have hr0 : 0 ≤ r := Y.ah.r_nonneg _
    set m := max r 1 with hm
    have hm1 : (1 + r) / 2 ≤ m := by
      have h1 : r ≤ m := le_max_left _ _
      have h2 : 1 ≤ m := le_max_right _ _
      linarith
    have hm0 : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hmul : (κ * m) ^ δ = κ ^ δ * m ^ δ := Real.mul_rpow hκ.le hm0.le
    have hmδ : m ^ δ ≤ ((1 + r) / 2) ^ δ :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hm1 hδ.le
    have hdiv : ((1 + r) / 2) ^ δ = (1 + r) ^ δ / 2 ^ δ :=
      Real.div_rpow (by positivity) (by norm_num) δ
    have hκδ : 0 ≤ κ ^ δ := Real.rpow_nonneg hκ.le _
    have hmδ0 : 0 ≤ m ^ δ := Real.rpow_nonneg hm0.le _
    have h4 : C * (κ ^ δ * m ^ δ) ≤ |C| * (κ ^ δ * ((1 + r) ^ δ / 2 ^ δ)) :=
      mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_left (hmδ.trans hdiv.le) hκδ)
        (mul_nonneg hκδ hmδ0) (abs_nonneg C)
    have hk3 : 0 ≤ κ ^ 3 := by positivity
    have h5 : κ⁻¹ ^ 3 = (κ ^ 3)⁻¹ := inv_pow κ 3
    calc (κ⁻¹ ^ 3)⁻¹ * formNorm (phiNκ Y κ (g p)) (ζ (g p))
        ≤ (κ⁻¹ ^ 3)⁻¹ * (C * (κ * m) ^ δ) := by
          gcongr
      _ = κ ^ 3 * (C * (κ ^ δ * m ^ δ)) := by rw [h5, inv_inv, hmul]
      _ ≤ κ ^ 3 * (|C| * (κ ^ δ * ((1 + r) ^ δ / 2 ^ δ))) := mul_le_mul_of_nonneg_left h4 hk3
      _ = κ ^ 3 * |C| * κ ^ δ / 2 ^ δ * (1 + r) ^ δ := by ring
  · obtain ⟨p, hp⟩ := hne
    refine ⟨g' p, ?_⟩
    obtain ⟨e, he⟩ : ∃ e : E7 ≃L[ℝ] E7, (e : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ g (g' p) := hginv _
    intro h0
    have hz : TauCeti.mpullback 𝓘₇ 𝓘₇ g ζ (g' p) =
        (ζ (g (g' p))).compContinuousLinearMap (e : E7 →L[ℝ] E7) := by
      rw [he]; ext v; rfl
    rw [hz] at h0
    exact hp (by rw [← hg'g p]; exact bcs5a_comp_eq_zero e _ h0)

end Existence
end EinsteinSmallDiameter
