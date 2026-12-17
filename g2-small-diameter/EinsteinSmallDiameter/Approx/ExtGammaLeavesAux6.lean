import EinsteinSmallDiameter.Approx.ExtGammaDefsU
import EinsteinSmallDiameter.Approx.PointRefChartsBase
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux3
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux2
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux1
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux4
import EinsteinSmallDiameter.Existence.HolderBall

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs

/-- `xtOf` as a continuous linear map of `E3`. -/
noncomputable def xtL_X1 : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ xtOf (fun i ↦ y i)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [xtOf] <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [xtOf] }

theorem xtL_apply_X1 (y : E3) : xtL_X1 y = xtOf (fun i ↦ y i) := rfl

theorem norm_xtL_X1 (y : E3) : ‖xtL_X1 y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three, xtL_apply_X1, xtOf]
  ring

theorem lamScale_smul_X1 (P : Params) (s : ℝ) (u : E3) : lamScale P s u = s • lamScale P 1 u := by
  ext i; fin_cases i <;> simp [lamScale] <;> ring

theorem ghx_region_X1 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ)
    (hG : GHPt P AH north x₀ s hi) (w : E4) (hw : ‖w‖ < 1) :
    if north then 0 < ‖x₀ + ghκ P s • ghX3 w‖ + (x₀ + ghκ P s • ghX3 w) 2
      else 0 < ‖x₀ + ghκ P s • ghX3 w‖ - (x₀ + ghκ P s • ghX3 w) 2 := by
  obtain ⟨hs, hR, hsg, -, hn⟩ := hG
  have hR1 := AH.two_lt_R₁
  have hgs := P.gs_pos
  have hx0 : 0 < ‖x₀‖ := by linarith
  have hκ : ghκ P s ≤ ‖x₀‖ / 8 := by
    unfold ghκ
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hκ0 : 0 ≤ ghκ P s := by unfold ghκ; positivity
  have hδ : ‖ghκ P s • ghX3 w‖ ≤ ‖x₀‖ / 8 := by
    rw [norm_smul, Real.norm_of_nonneg hκ0]
    calc ghκ P s * ‖ghX3 w‖ ≤ (‖x₀‖ / 8) * 1 := by
          apply mul_le_mul hκ ((norm_ghX3_le_X1 w).trans hw.le) (norm_nonneg _) (by positivity)
      _ = ‖x₀‖ / 8 := by ring
  set δ := ghκ P s • ghX3 w with hδdef
  have hn1 : ‖x₀‖ - ‖δ‖ ≤ ‖x₀ + δ‖ := by
    have := norm_sub_norm_le x₀ (-δ)
    simpa [sub_eq_add_neg] using this
  have hc : |(x₀ + δ) 2 - x₀ 2| ≤ ‖δ‖ := by
    have : (x₀ + δ) 2 - x₀ 2 = δ 2 := by simp
    rw [this]
    simpa using PiLp.norm_apply_le δ 2
  have hc' := abs_le.1 hc
  split_ifs at * with hN
  · have : 0 ≤ x₀ 2 := by simpa [hN] using hn
    linarith [hc'.1]
  · have : x₀ 2 ≤ 0 := by simpa [hN] using hn
    linarith [hc'.2]

/-- the affine map of the chart in `NX` -/
noncomputable def linB_X1 : E7 →L[ℝ] NX :=
  tProj.prod ((1 / 8 : ℝ) • (xtL_X1.comp (ghX3.comp wProj)))

theorem norm_tProj_le_X1 (v : E7) : ‖tProj v‖ ≤ ‖v‖ := by
  have h1 : ‖v‖ ^ 2 = ∑ i, E7.coord i v * E7.coord i v := E7.norm_sq_eq v
  have h2 : ‖tProj v‖ ^ 2 = E7.coord 1 v ^ 2 + E7.coord 2 v ^ 2 + E7.coord 3 v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have e0 : (tProj v).ofLp 0 = E7.coord 1 v := rfl
    have e1 : (tProj v).ofLp 1 = E7.coord 2 v := rfl
    have e2 : (tProj v).ofLp 2 = E7.coord 3 v := rfl
    rw [e0, e1, e2]
  rw [Fin.sum_univ_seven] at h1
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1, h2]
  nlinarith [sq_nonneg (E7.coord 0 v), sq_nonneg (E7.coord 4 v), sq_nonneg (E7.coord 5 v), sq_nonneg (E7.coord 6 v)]

theorem norm_linB_apply_le_X1 (v : E7) : ‖linB_X1 v‖ ≤ ‖v‖ := by
  have h1 := norm_tProj_le_X1 v
  have h2 : ‖((1 / 8 : ℝ) • (xtL_X1.comp (ghX3.comp wProj))) v‖ ≤ ‖v‖ := by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, norm_smul, norm_xtL_X1]
    have := (norm_ghX3_le_X1 (wProj v)).trans (prc_wProj_norm_le v)
    simp only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 8)]
    linarith [norm_nonneg v]
  show ‖(tProj v, ((1 / 8 : ℝ) • (xtL_X1.comp (ghX3.comp wProj))) v)‖ ≤ ‖v‖
  rw [Prod.norm_def]
  exact max_le h1 h2

theorem norm_linB_le_X1 : ‖linB_X1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]; exact norm_linB_apply_le_X1 v

theorem Xt_eq_xtL_X1 (z : C2) : Xt z = xtL_X1 (ghX0 z) := by
  ext i; fin_cases i <;> simp [Xt, xtL_apply_X1, xtOf, ghX0]

noncomputable def affB_X1 (P : Params) (x₀ : E3) (s : ℝ) (v : E7) : NX :=
  ((0 : E3), P.gs • xtL_X1 x₀) + s • linB_X1 v

theorem endXmap_chart_X1 (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ)
    (v : E7)
    (hZ : ghX0 (ghF P north x₀ ψ₀ s (wProj v)) = x₀ + ghκ P s • ghX3 (wProj v)) :
    endXmap P (ghChartW P n₀ north x₀ ψ₀ s v) = nxPt P n₀ (affB_X1 P x₀ s v) := by
  have hgs := P.gs_pos
  refine Prod.ext ?_ ?_
  · show n₀ + chartT P n₀ s v = n₀ + nMulL n₀ (lamScale P 1 (((0 : E3), P.gs • xtL_X1 x₀) + s • linB_X1 v).1)
    simp only [Prod.fst_add, Prod.smul_fst, zero_add]
    have : (linB_X1 v).1 = tProj v := rfl
    rw [this, map_smul, ← lamScale_smul_X1]
    rfl
  · show P.gs • Xt (ghF P north x₀ ψ₀ s (wProj v)) = (((0 : E3), P.gs • xtL_X1 x₀) + s • linB_X1 v).2
    rw [Xt_eq_xtL_X1, hZ]
    simp only [Prod.snd_add, Prod.smul_snd]
    have : (linB_X1 v).2 = (1 / 8 : ℝ) • xtL_X1 (ghX3 (wProj v)) := rfl
    rw [this, map_add, map_smul, smul_add, smul_smul, smul_smul]
    congr 2
    unfold ghκ
    field_simp

theorem compCLM_smul_X1 {k : ℕ} {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (α : F' [⋀^Fin k]→L[ℝ] ℝ) (c : ℝ) (N : E' →L[ℝ] F') :
    α.compContinuousLinearMap (c • N) = c ^ k • α.compContinuousLinearMap N := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply]
  have : (⇑(c • N) ∘ v) = fun i => c • N (v i) := rfl
  rw [this, ContinuousAlternatingMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rfl

theorem nxPt_eq_X1 (P : Params) (n₀ : E3) (p : NX) : nxPt P n₀ p = ((n₀, (0 : E3)) : NX) + nxFrameL P n₀ p := by
  refine Prod.ext ?_ ?_ <;> simp [nxPt, nxFrameL]

theorem hasFDerivAt_nxPt_comp_aff_X1 (P : Params) (n₀ : E3) (x₀ : E3) (s : ℝ) (v : E7) :
    HasFDerivAt (fun v => nxPt P n₀ (affB_X1 P x₀ s v)) ((nxFrameL P n₀).comp (s • linB_X1)) v := by
  have h1 : (fun v => nxPt P n₀ (affB_X1 P x₀ s v)) = fun v =>
      ((n₀, (0 : E3)) : NX) + (nxFrameL P n₀) (((0 : E3), P.gs • xtL_X1 x₀) + s • linB_X1 v) := by
    funext v; rw [nxPt_eq_X1]; rfl
  rw [h1]
  have h2 : HasFDerivAt (fun v : E7 => (nxFrameL P n₀) (((0 : E3), P.gs • xtL_X1 x₀) + s • linB_X1 v))
      ((nxFrameL P n₀).comp (s • linB_X1)) v := by
    have := (nxFrameL P n₀).hasFDerivAt.comp v (((s • linB_X1 : E7 →L[ℝ] NX).hasFDerivAt).const_add
      (((0 : E3), P.gs • xtL_X1 x₀) : NX))
    exact this
  exact h2.const_add _

theorem norm_linB_fst_le_X1 (v : E7) : ‖(linB_X1 v).1‖ ≤ ‖v‖ := norm_tProj_le_X1 v

theorem norm_linB_snd_le_X1 (v : E7) : ‖(linB_X1 v).2‖ ≤ ‖v‖ / 8 := by
  have : (linB_X1 v).2 = (1 / 8 : ℝ) • xtL_X1 (ghX3 (wProj v)) := rfl
  rw [this, norm_smul, norm_xtL_X1]
  have := (norm_ghX3_le_X1 (wProj v)).trans (prc_wProj_norm_le v)
  simp only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 8)]
  linarith

theorem read_eq_X1 (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (hs : 0 < s)
    (AH : AtiyahHitchinData) (hi : ℝ) (hG : GHPt P AH north x₀ s hi) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ)
    (hZ : ∀ v ∈ ball (0 : E7) 1, ghX0 (ghF P north x₀ ψ₀ s (wProj v)) = x₀ + ghκ P s • ghX3 (wProj v))
    (v : E7) (hv : v ∈ ball (0 : E7) 1) :
    ghReadW P n₀ north x₀ ψ₀ s (basicPull P om) v =
      (nxFramed P n₀ om (affB_X1 P x₀ s v)).compContinuousLinearMap linB_X1 := by
  have hdiff := ghChartW_diffAt_X1 P AH n₀ north x₀ ψ₀ s hi hG v hv
  have hdE : DifferentiableAt ℝ (endXmap P) (ghChartW P n₀ north x₀ ψ₀ s v) :=
    ((contDiff_endXmap_X1 P).differentiable (by simp)) _
  have hchain := hdE.hasFDerivAt.comp v hdiff.hasFDerivAt
  have hev : (endXmap P ∘ ghChartW P n₀ north x₀ ψ₀ s) =ᶠ[nhds v] fun v => nxPt P n₀ (affB_X1 P x₀ s v) := by
    filter_upwards [isOpen_ball.mem_nhds hv] with u hu
    exact endXmap_chart_X1 P n₀ north x₀ ψ₀ s u (hZ u hu)
  have hD : (fderiv ℝ (endXmap P) (ghChartW P n₀ north x₀ ψ₀ s v)).comp (fderiv ℝ (ghChartW P n₀ north x₀ ψ₀ s) v) =
      (nxFrameL P n₀).comp (s • linB_X1) :=
    (hchain.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_nxPt_comp_aff_X1 P n₀ x₀ s v)
  have hpt := endXmap_chart_X1 P n₀ north x₀ ψ₀ s v (hZ v hv)
  unfold ghReadW basicPull nxFramed
  rw [hpt, compCLM_comp_X1, hD]
  have e1 : (nxFrameL P n₀).comp (s • linB_X1) = s • (nxFrameL P n₀).comp linB_X1 := by
    ext w <;> simp
  rw [e1, compCLM_smul_X1, ← compCLM_comp_X1, smul_smul]
  have : s⁻¹ ^ k * s ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs.ne']; simp
  rw [this, one_smul]

open Existence in
/-- A function with all derivatives of order `≤ j` bounded by `B` on `s` has Hölder-`0` norm `≤ (j+3)B`. -/
theorem holder_of_jets_X1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E7} {f : E7 → F}
    {j : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ≤ j, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    holderENormOn j 0 s f ≤ ENNReal.ofReal ((j + 3) * B) := by
  have e : ∀ i, i ≤ j → ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ₑ ≤ ENNReal.ofReal B := by
    intro i hi x hx
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (h i hi x hx)
  have hS : ∀ i, i ≤ j → (⨆ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ₑ) ≤ ENNReal.ofReal B :=
    fun i hi => iSup₂_le fun x hx => e i hi x hx
  unfold holderENormOn
  have hH : eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ j f)) ≤ 2 * ENNReal.ofReal B := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
    calc edist (iteratedFDeriv ℝ j f x) (iteratedFDeriv ℝ j f y)
        ≤ ‖iteratedFDeriv ℝ j f x‖ₑ + ‖iteratedFDeriv ℝ j f y‖ₑ := by
          rw [edist_eq_enorm_sub]; exact enorm_sub_le
      _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := add_le_add (e j le_rfl x hx) (e j le_rfl y hy)
      _ = 2 * ENNReal.ofReal B := by rw [two_mul]
  have hsum : (∑ i ∈ Finset.range (j + 1), ⨆ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ₑ) ≤
      (j + 1 : ℕ) * ENNReal.ofReal B := by
    calc _ ≤ ∑ _i ∈ Finset.range (j + 1), ENNReal.ofReal B :=
          Finset.sum_le_sum fun i hi => hS i (by simpa [Nat.lt_succ_iff] using hi)
      _ = (j + 1 : ℕ) * ENNReal.ofReal B := by simp
  calc _ ≤ (j + 1 : ℕ) * ENNReal.ofReal B + 2 * ENNReal.ofReal B := add_le_add hsum hH
    _ = ENNReal.ofReal ((j + 3) * B) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        have h1 : ENNReal.ofReal ((j : ℝ) + 3) = ((j + 3 : ℕ) : ℝ≥0∞) := by
          rw [show ((j : ℝ) + 3) = ((j + 3 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
        rw [h1]
        push_cast
        ring

noncomputable def Lc_X1 (k : ℕ) : (NX [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E7 [⋀^Fin k]→L[ℝ] ℝ) :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM linB_X1

theorem Lc_apply_X1 {k : ℕ} (α : NX [⋀^Fin k]→L[ℝ] ℝ) : Lc_X1 k α = α.compContinuousLinearMap linB_X1 := rfl

theorem norm_Lc_le_X1 (k : ℕ) : ‖Lc_X1 k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun α => ?_
  rw [Lc_apply_X1, one_mul]
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h := norm_linB_le_X1
  have : ‖linB_X1‖ ^ Fintype.card (Fin k) ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  calc ‖α‖ * ‖linB_X1‖ ^ Fintype.card (Fin k) ≤ ‖α‖ * 1 := by gcongr
    _ = ‖α‖ := mul_one _

theorem basicPull_read_X1 (j k : ℕ) : ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3)
    (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ) (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (B : ℝ),
    GHPt P AH north x₀ s hi →
    (∀ v ∈ ball (0 : E7) 1, ghX0 (ghF P north x₀ ψ₀ s (wProj v)) = x₀ + ghκ P s • ghX3 (wProj v)) →
    ContDiffOn ℝ j (nxFramed P n₀ om) {p : NX | ‖p.1‖ < 2 * s ∧ ‖p.2 - P.gs • xtOf (fun i ↦ x₀ i)‖ < s / 4} →
    (∀ i ≤ j, ∀ p : NX, ‖p.1‖ ≤ s → ‖p.2 - P.gs • xtOf (fun i ↦ x₀ i)‖ ≤ s / 8 →
      s ^ i * ‖iteratedFDeriv ℝ i (nxFramed P n₀ om) p‖ ≤ B) →
    EndReadU P n₀ north x₀ ψ₀ s (basicPull P om) j (Cj * B) := by
  refine ⟨j + 3, by positivity, ?_⟩
  intro P AH n₀ north x₀ ψ₀ s hi om B hG hZ hC hB
  have hs : 0 < s := hG.1
  set om' := nxFramed P n₀ om with hom'
  set cB : NX := ((0 : E3), P.gs • xtL_X1 x₀) with hcB
  have hc2 : P.gs • xtOf (fun i ↦ x₀ i) = P.gs • xtL_X1 x₀ := rfl
  simp only [hc2] at hC hB
  set U : Set NX := {p : NX | ‖p.1‖ < 2 * s ∧ ‖p.2 - P.gs • xtL_X1 x₀‖ < s / 4} with hU
  have hUo : IsOpen U := by
    have h1 : IsOpen {p : NX | ‖p.1‖ < 2 * s} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    have h2 : IsOpen {p : NX | ‖p.2 - P.gs • xtL_X1 x₀‖ < s / 4} :=
      isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const
    exact h1.inter h2
  have haff : ContDiff ℝ ∞ (affB_X1 P x₀ s) := by
    unfold affB_X1
    exact contDiff_const.add ((s • linB_X1 : E7 →L[ℝ] NX).contDiff)
  have hfst : ∀ v : E7, (affB_X1 P x₀ s v).1 = s • (linB_X1 v).1 := by
    intro v; simp [affB_X1]
  have hsnd : ∀ v : E7, (affB_X1 P x₀ s v).2 - P.gs • xtL_X1 x₀ = s • (linB_X1 v).2 := by
    intro v; simp [affB_X1]
  have hbox : ∀ v ∈ ball (0 : E7) 1, ‖(affB_X1 P x₀ s v).1‖ ≤ s ∧
      ‖(affB_X1 P x₀ s v).2 - P.gs • xtL_X1 x₀‖ ≤ s / 8 := by
    intro v hv
    have hv1 : ‖v‖ < 1 := by simpa using hv
    constructor
    · rw [hfst, norm_smul, Real.norm_of_nonneg hs.le]
      nlinarith [norm_linB_fst_le_X1 v, norm_nonneg (linB_X1 v).1]
    · rw [hsnd, norm_smul, Real.norm_of_nonneg hs.le]
      nlinarith [norm_linB_snd_le_X1 v, norm_nonneg (linB_X1 v).2]
  have hmapU : ∀ v ∈ ball (0 : E7) 1, affB_X1 P x₀ s v ∈ U := by
    intro v hv
    obtain ⟨h1, h2⟩ := hbox v hv
    exact ⟨by linarith, by linarith⟩
  have hF : ContDiffOn ℝ j (fun v => om' (affB_X1 P x₀ s v)) (ball (0 : E7) 1) :=
    hC.comp (haff.of_le (by simp)).contDiffOn hmapU
  have hRc : ContDiffOn ℝ j (fun v => (Lc_X1 k) (om' (affB_X1 P x₀ s v))) (ball (0 : E7) 1) :=
    (Lc_X1 k).contDiff.comp_contDiffOn hF
  have hread : ∀ v ∈ ball (0 : E7) 1, ghReadW P n₀ north x₀ ψ₀ s (basicPull P om) v =
      (Lc_X1 k) (om' (affB_X1 P x₀ s v)) := fun v hv =>
    read_eq_X1 P n₀ north x₀ ψ₀ s hs AH hi hG om hZ v hv
  have hB0 : 0 ≤ B := by
    have := hB 0 (Nat.zero_le _) cB (by simp [hcB]; exact hs.le) (by simp [hcB]; positivity)
    simpa using (le_trans (by positivity) this)
  have hjets : ∀ i ≤ j, ∀ v ∈ ball (0 : E7) 1,
      ‖iteratedFDeriv ℝ i (fun v => (Lc_X1 k) (om' (affB_X1 P x₀ s v))) v‖ ≤ B := by
    intro i hi v hv
    have hFat : ContDiffAt ℝ j (fun v => om' (affB_X1 P x₀ s v)) v :=
      hF.contDiffAt (isOpen_ball.mem_nhds hv)
    have h1 := (Lc_X1 k).norm_iteratedFDeriv_comp_left hFat (by exact_mod_cast hi)
    set g' : E7 →L[ℝ] NX := s • linB_X1 with hg'
    set S : Set NX := {y | y + cB ∈ U} with hS
    have hSo : IsOpen S := hUo.preimage (continuous_id.add continuous_const)
    have hgo : IsOpen (g' ⁻¹' S) := hSo.preimage g'.continuous
    have hfS : ContDiffOn ℝ j (fun y => om' (y + cB)) S :=
      hC.comp (contDiff_id.add contDiff_const).contDiffOn (fun y hy => hy)
    have hvS : g' v ∈ S := by
      show g' v + cB ∈ U
      have : g' v + cB = affB_X1 P x₀ s v := by simp [affB_X1, hg', hcB, add_comm]
      rw [this]; exact hmapU v hv
    have hFeq : (fun v => om' (affB_X1 P x₀ s v)) = (fun y => om' (y + cB)) ∘ g' := by
      funext v; simp [affB_X1, hg', hcB, add_comm]
    have key := g'.iteratedFDerivWithin_comp_right hfS hSo.uniqueDiffOn hgo.uniqueDiffOn hvS
      (by exact_mod_cast hi : i ≤ (j : ℕ∞ω))
    rw [iteratedFDerivWithin_of_isOpen _ hgo (show v ∈ g' ⁻¹' S from hvS),
      iteratedFDerivWithin_of_isOpen _ hSo hvS, iteratedFDeriv_comp_add_right, ← hFeq] at key
    have hpt : g' v + cB = affB_X1 P x₀ s v := by simp [affB_X1, hg', hcB, add_comm]
    rw [hpt] at key
    have hg's : ‖g'‖ ≤ s := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_of_nonneg hs.le]
      calc s * ‖linB_X1‖ ≤ s * 1 := by gcongr; exact norm_linB_le_X1
        _ = s := mul_one _
    have h2 : ‖iteratedFDeriv ℝ i (fun v => om' (affB_X1 P x₀ s v)) v‖ ≤
        ‖iteratedFDeriv ℝ i om' (affB_X1 P x₀ s v)‖ * s ^ i := by
      rw [key]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
    obtain ⟨hb1, hb2⟩ := hbox v hv
    have h3 := hB i hi _ hb1 hb2
    calc _ ≤ ‖Lc_X1 k‖ * ‖iteratedFDeriv ℝ i (fun v => om' (affB_X1 P x₀ s v)) v‖ := h1
      _ ≤ 1 * (‖iteratedFDeriv ℝ i om' (affB_X1 P x₀ s v)‖ * s ^ i) :=
          mul_le_mul (norm_Lc_le_X1 k) h2 (norm_nonneg _) zero_le_one
      _ ≤ B := by rw [one_mul, mul_comm]; exact h3
  refine ⟨hRc.congr hread, ?_⟩
  have hj : ∀ i ≤ j, ∀ v ∈ ball (0 : E7) 1,
      ‖iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s (basicPull P om)) v‖ ≤ B := by
    intro i hi v hv
    rw [iteratedFDeriv_congr_open_X1 _ isOpen_ball _ _ hread i v hv]
    exact hjets i hi v hv
  exact holder_of_jets_X1 hB0 hj

end Approx
end EinsteinSmallDiameter
