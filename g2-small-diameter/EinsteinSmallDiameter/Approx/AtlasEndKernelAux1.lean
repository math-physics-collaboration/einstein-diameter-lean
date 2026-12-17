import EinsteinSmallDiameter.Approx.ExtGammaMatchAux39
import EinsteinSmallDiameter.Approx.AtlasEndRawAux17

/-!
# Core end kernel clause, auxiliary 1: the `GHPtG` layer for the readings of `endE`, `θ`, `X`

The shell block's reading lemmas (`ExtGammaMatchAux9–33`) assume `GHPt` (lower radius `2R₁ < |x₀|`, sign `±x₀³ ≥ 0`), while the atlas end centres
only satisfy `AEndPt` (`5R/4 ≤ g_s|x₀|`, Dirac margin `|x₀| ± x₀³ ≥ |x₀|/2`), i.e. `GHPtG` (`AtlasEndRawAux1`). Here the chain needed for
the kernel clause is copied with `GHPtG`, on top of the `…G` base lemmas of `AtlasEndRawAux1–14`: `aek_fderiv_ghChartW`, `aek_endX_ghF`,
`aek_endDX_coef`, `aek_read_endDX`, `aek_read_endE`, `aek_al7_thL`, `aek_jb_Xa`, `aek_jb_ThC`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs EGM9

theorem aek_ghF_contDiffAt (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) : ContDiffAt ℝ ∞ (ghF P north x₀ ψ₀ s) w :=
  u1_contDiffAt_ghFG P AH north x₀ ψ₀ s hi h w hw.le

theorem aek_ghChartW_diffAt (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) (y : E7) (hy : y ∈ ball (0 : E7) 1) :
    DifferentiableAt ℝ (ghChartW P n₀ north x₀ ψ₀ s) y := by
  have hw : ‖wProj y‖ < 1 := (prc_wProj_norm_le y).trans_lt (by simpa using hy)
  have h1 := (aek_ghF_contDiffAt P AH north x₀ ψ₀ s hi h hw).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun v : E7 => n₀ + chartT P n₀ s v) y :=
    (chartT P n₀ s).differentiableAt.const_add n₀
  exact h2.prodMk (h1.comp y wProj.differentiableAt)

theorem aek_fderiv_ghChartW (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    _root_.fderiv ℝ (ghChartW P n₀ north x₀ ψ₀ s) v =
      (chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  have hF : DifferentiableAt ℝ (ghF P north x₀ ψ₀ s) (wProj v) :=
    ((aek_ghF_contDiffAt P AH north x₀ ψ₀ s hi h hw).differentiableAt (by simp))
  have h1 : HasFDerivAt (fun v : E7 => n₀ + chartT P n₀ s v) (chartT P n₀ s) v :=
    (chartT P n₀ s).hasFDerivAt.const_add n₀
  have h2 : HasFDerivAt (fun v : E7 => ghF P north x₀ ψ₀ s (wProj v)) (Gm P north x₀ ψ₀ s v) v :=
    hF.hasFDerivAt.comp v (wProj : E7 →L[ℝ] E4).hasFDerivAt
  exact (h1.prodMk h2).fderiv

theorem aek_ghX0_ghF (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) : ghX0 (ghF P north x₀ ψ₀ s w) = xw P x₀ s w :=
  (ghZ_spec_UG north _ (ψ₀ + ghκ P s * w.ofLp 0) (u1_hcG P AH north x₀ s hi h w hw.le)).2

theorem aek_endX_ghF (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (a : Fin 3) :
    endX P (ghF P north x₀ ψ₀ s w) a = Xa P x₀ s w a := by
  have hxh : ∀ m : Fin 3, xh (ghF P north x₀ ψ₀ s w) m = xw P x₀ s w m := fun m =>
    u1_ghF_xhG P AH north x₀ ψ₀ s hi h w hw.le m
  unfold endX Xa Xt
  fin_cases a <;> simp [hxh]

theorem aek_endDX_coef (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (a : Fin 3) (c : Fin 4) :
    (P.gs • ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).comp (_root_.fderiv ℝ Xt (ghF P north x₀ ψ₀ s w))))
        (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 c)) = s * ((1 / 8) * dxs a c) := by
  have hF := (aek_ghF_contDiffAt P AH north x₀ ψ₀ s hi h hw).differentiableAt (by simp)
  have hXt : DifferentiableAt ℝ Xt (ghF P north x₀ ψ₀ s w) :=
    (Construction.PrequantumCert.nph2_contDiff_Xt.differentiable (by simp)) _
  have h1 := hXt.hasFDerivAt.comp w hF.hasFDerivAt
  have hG : HasFDerivAt (fun w' : E4 ↦ xtL_X1 (xw P x₀ s w')) (xtL_X1.comp (ghκ P s • ghX3)) w := by
    have : HasFDerivAt (fun w' : E4 ↦ xw P x₀ s w') (ghκ P s • ghX3) w :=
      ((ghκ P s • ghX3).hasFDerivAt).const_add x₀
    exact xtL_X1.hasFDerivAt.comp w this
  have hev : (fun w' : E4 ↦ xtL_X1 (xw P x₀ s w')) =ᶠ[nhds w] (Xt ∘ ghF P north x₀ ψ₀ s) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show w ∈ ball (0 : E4) 1 by simpa using hw)] with w' hw'
    have : ‖w'‖ < 1 := by simpa using hw'
    show xtL_X1 (xw P x₀ s w') = Xt (ghF P north x₀ ψ₀ s w')
    rw [Xt_eq_xtL_X1, aek_ghX0_ghF P AH north x₀ ψ₀ s hi h this]
  have hu := (h1.congr_of_eventuallyEq hev).unique hG
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  have hu' := congrArg (fun L : E4 →L[ℝ] E3 ↦ L (e4 c)) hu
  simp only [ContinuousLinearMap.comp_apply] at hu'
  rw [hu']
  have hs := P.gs_pos.ne'
  have hk : ghκ P s = s / (8 * P.gs) := rfl
  simp only [smul_apply, map_smul, smul_eq_mul]
  fin_cases a <;> fin_cases c <;>
    simp [dxs, xtL_apply_X1, xtOf, ghX3_e4_apply, hk] <;> field_simp

theorem aek_read_lamEnd (P : Params) (n₀ : E3) (s : ℝ) (v : E7) (j : Fin 3) (hv : True := trivial) (G : E7 →L[ℝ] C2) :
    (lamEnd P j (n₀ + chartT P n₀ s v)).compContinuousLinearMap ((chartT P n₀ s).prod G) =
      s • oc (EGM9.LamC (s * P.LT / (P.L2 * P.L3)) j v) := by
  rw [lamEnd_comp, ← lamS_eq_oc]
  exact reading_lam_cpt P n₀ s v j

theorem aek_read_endDX (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (a : Fin 3) :
    (endDX P a (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s • oc (DXC a) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  unfold endDX
  rw [sndForm_read, al7_comp_G]
  have : (fun c ↦ (P.gs • ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).comp
      (_root_.fderiv ℝ Xt (ghF P north x₀ ψ₀ s (wProj v)))))
        (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj v) (e4 c))) = fun c ↦ s * ((1 / 8 : ℝ) * dxs a c) :=
    funext fun c ↦ aek_endDX_coef P AH north x₀ ψ₀ s hi h hw a c
  rw [this, cz_smul, oc_smul]
  rfl

theorem aek_read_endE (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (a : Fin 6) :
    (endE P a (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s • oc (cE P x₀ s a v) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  have rl := fun j => aek_read_lamEnd P n₀ s v j (G := Gm P north x₀ ψ₀ s v)
  have rd := aek_read_endDX P AH n₀ north x₀ ψ₀ s hi h hv
  have hX := aek_endX_ghF P AH north x₀ ψ₀ s hi h hw
  set n := n₀ + chartT P n₀ s v with hn
  set z := ghF P north x₀ ψ₀ s (wProj v) with hz
  fin_cases a
  · show (endE P 0 n z).compContinuousLinearMap _ = _
    rw [endE_def0, cclW_sub, cclW_smul, rl, rd, hX]
    show _ = s • oc (fun k ↦ EGM9.LamC (s * P.LT / (P.L2 * P.L3)) 0 v k -
      2 * Scales.mt P * Xa P x₀ s (wProj v) 0 * DXC 1 k)
    have := oc_comb (EGM9.LamC (s * P.LT / (P.L2 * P.L3)) 0 v) (DXC 1) 1 (-(2 * Scales.mt P * Xa P x₀ s (wProj v) 0))
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at this
    rw [this]; module
  · show (lamEnd P 1 n).compContinuousLinearMap _ = _
    rw [rl]; rfl
  · show (lamEnd P 2 n).compContinuousLinearMap _ = _
    rw [rl]; rfl
  · show (endDX P 0 z).compContinuousLinearMap _ = _
    rw [rd]; rfl
  · show (endDX P 1 z).compContinuousLinearMap _ = _
    rw [rd]; rfl
  · show (endE P 5 n z).compContinuousLinearMap _ = _
    rw [endE_def5, cclW_add, cclW_add, cclW_smul, cclW_smul, rl, rl, rd, hX, hX]
    show _ = s • oc (fun k ↦ DXC 2 k + 2 * Scales.mt P * Xa P x₀ s (wProj v) 1 * EGM9.LamC (s * P.LT / (P.L2 * P.L3)) 1 v k +
      2 * Scales.mt P * Xa P x₀ s (wProj v) 0 * EGM9.LamC (s * P.LT / (P.L2 * P.L3)) 2 v k)
    have := oc_comb3 (DXC 2) (EGM9.LamC (s * P.LT / (P.L2 * P.L3)) 1 v) (EGM9.LamC (s * P.LT / (P.L2 * P.L3)) 2 v) 1
      (2 * Scales.mt P * Xa P x₀ s (wProj v) 1) (2 * Scales.mt P * Xa P x₀ s (wProj v) 0)
    simp only [one_mul] at this
    rw [this]; module

theorem aek_al7_thL (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    al7 ((ExtGammaMatch.thL (ghF P north x₀ ψ₀ s (wProj v))).comp (Gm P north x₀ ψ₀ s v)) =
      ghκ P s • oc (ThC P north x₀ s v) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  rw [al7_comp_G]
  have : (fun a ↦ ExtGammaMatch.thL (ghF P north x₀ ψ₀ s (wProj v))
      (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj v) (e4 a))) =
      fun a ↦ ghκ P s * thHat north (xw P x₀ s (wProj v)) a := funext fun a ↦ by
    rw [ExtGammaMatch.thL_apply]; exact ghF_theta_hatG P AH north x₀ ψ₀ s hi h hw a
  rw [this, cz_smul, oc_smul]
  rfl

theorem aek_one_le_norm_x0 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) : 1 ≤ ‖x₀‖ := by
  have := h.2.1; have := AH.two_lt_R₁; linarith

theorem aek_jb_ycoord : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ m : Fin 3,
      JB 3 (ball (0 : E4) 1) (fun w ↦ yChartG P x₀ s w m) C := by
  refine ⟨9 / 8 * ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ)‖ +
      9 / 8 * ‖(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : E3 →L[ℝ] ℝ)‖ +
      9 / 8 * ‖(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ)‖, by positivity,
    fun P AH north x₀ ψ₀ s hi h m ↦ ?_⟩
  have h1 := (jb_yChartG P AH north x₀ ψ₀ s hi h).clm isOpen_ball (EuclideanSpace.proj (𝕜 := ℝ) m : E3 →L[ℝ] ℝ)
  refine h1.mono le_rfl ?_
  have hp : ∀ m' : Fin 3, 0 ≤ ‖(EuclideanSpace.proj (𝕜 := ℝ) m' : E3 →L[ℝ] ℝ)‖ := fun _ => norm_nonneg _
  fin_cases m <;> simp <;> nlinarith [hp 0, hp 1, hp 2]

theorem aek_jb_xw : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ m : Fin 3,
      JB 3 (ball (0 : E4) 1) (fun w ↦ xw P x₀ s w m) (C * ‖x₀‖) := by
  obtain ⟨C, hC0, hC⟩ := aek_jb_ycoord
  refine ⟨C, hC0, fun P AH north x₀ ψ₀ s hi h m ↦ ?_⟩
  have h1 := (hC P AH north x₀ ψ₀ s hi h m).smul_const isOpen_ball ‖x₀‖
  have hR := AH.two_lt_R₁
  have hr0 : 0 < ‖x₀‖ := by have := h.2.1; linarith
  refine (h1.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ ?_)
  · rw [abs_of_nonneg (norm_nonneg _)]; linarith
  · have : xw P x₀ s w = ‖x₀‖ • yChartG P x₀ s w := by
      rw [yChart_eqG, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; rfl
    rw [this]; simp

theorem aek_jb_Xa : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ a : Fin 3,
      JB 3 (ball (0 : E4) 1) (fun w ↦ Xa P x₀ s w a) (C * (P.gs * ‖x₀‖)) := by
  obtain ⟨C, hC0, hC⟩ := aek_jb_xw
  refine ⟨C, hC0, fun P AH north x₀ ψ₀ s hi h a ↦ ?_⟩
  have hg := P.gs_pos
  have e : |P.gs| * (C * ‖x₀‖) = C * (P.gs * ‖x₀‖) := by rw [abs_of_pos hg]; ring
  have e' : |-P.gs| * (C * ‖x₀‖) = C * (P.gs * ‖x₀‖) := by rw [abs_neg, abs_of_pos hg]; ring
  fin_cases a
  · have := (hC P AH north x₀ ψ₀ s hi h 1).smul_const isOpen_ball P.gs
    rw [e] at this
    exact this.congr isOpen_ball (fun w _ ↦ by simp [Xa])
  · have := (hC P AH north x₀ ψ₀ s hi h 2).smul_const isOpen_ball (-P.gs)
    rw [e'] at this
    exact this.congr isOpen_ball (fun w _ ↦ by simp [Xa])
  · have := (hC P AH north x₀ ψ₀ s hi h 0).smul_const isOpen_ball P.gs
    rw [e] at this
    exact this.congr isOpen_ball (fun w _ ↦ by simp [Xa])

theorem aek_jb_ThC : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ j : Fin 7,
      JB 3 (ball (0 : E7) 1) (fun v ↦ ThC P north x₀ s v j) C := by
  obtain ⟨C, hC0, hC⟩ := jb_thHat_chartG
  refine ⟨6 * C, by positivity, fun P AH north x₀ ψ₀ s hi h j ↦ ?_⟩
  exact jb_cz (h := fun w a ↦ thHat north (xw P x₀ s w) a) hC0 (fun a ↦ hC P AH north x₀ ψ₀ s hi h a) j

end Approx
end EinsteinSmallDiameter
