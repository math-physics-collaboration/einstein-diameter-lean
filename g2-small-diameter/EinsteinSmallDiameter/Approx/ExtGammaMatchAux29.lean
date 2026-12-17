import EinsteinSmallDiameter.Approx.ExtGammaMatchAux28

/-!
# `ExtGammaMatchAux29`: the reading of `dγ_A` and `dEndGammaA_readU`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem al7_smul_sum (s : ℝ) (c : Fin 7 → ℝ) :
    al7 (s • ∑ j, c j • (E7.coord j : E7 →L[ℝ] ℝ)) = s • oc c := by
  ext m
  simp [al7, oc, tfm_eq]

theorem ofSub_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (a : E' →L[ℝ] ℝ) (L : E7 →L[ℝ] E') :
    (ContinuousAlternatingMap.ofSubsingleton ℝ E' ℝ (0 : Fin 1) a).compContinuousLinearMap L = al7 (a.comp L) := by
  ext m; simp [al7]

theorem fderiv_zeta_comp (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (i : Fin 3) :
    (_root_.fderiv ℝ (fun y : W ↦ zeta P y.2 i) (ghChartW P n₀ north x₀ ψ₀ s v)).comp
      (_root_.fderiv ℝ (ghChartW P n₀ north x₀ ψ₀ s) v) =
      s • ∑ j, dzc P x₀ s i v j • (E7.coord j : E7 →L[ℝ] ℝ) := by
  have hζ := (differentiable_zeta P i (ghChartW P n₀ north x₀ ψ₀ s v)).hasFDerivAt
  have hc := (ghChartW_diffAt_X1 P AH n₀ north x₀ ψ₀ s hi h v hv).hasFDerivAt
  have hcomp := hζ.comp v hc
  have hev : (fun v : E7 ↦ zetaw P x₀ s (wProj v) i) =ᶠ[nhds v]
      ((fun y : W ↦ zeta P y.2 i) ∘ ghChartW P n₀ north x₀ ψ₀ s) := by
    filter_upwards [isOpen_ball.mem_nhds hv] with u hu
    have hw : ‖wProj u‖ < 1 := (prc_wProj_norm_le u).trans_lt (by simpa using hu)
    exact (zeta_ghF P AH north x₀ ψ₀ s hi h hw i).symm
  exact (hcomp.congr_of_eventuallyEq hev).unique (hasFDerivAt_zetaw P x₀ s P.gs_pos.ne' v i)

theorem read_dgamma_step (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (i : Fin 3) :
    (ContinuousAlternatingMap.alternatizeUncurryFin
      ((_root_.fderiv ℝ (fun y : W ↦ zeta P y.2 i) (ghChartW P n₀ north x₀ ψ₀ s v)).smulRight
        (GamF P (ghChartW P n₀ north x₀ ψ₀ s v).1 (ghChartW P n₀ north x₀ ψ₀ s v).2 i)) :
        W [⋀^Fin 3]→L[ℝ] ℝ).compContinuousLinearMap ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) =
      s ^ 3 • ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (dzc P x₀ s i v)) (FA P north x₀ s i v) := by
  rw [altU_eq_wedge12, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap, ofSub_comp]
  have hd := fderiv_ghChartW P AH n₀ north x₀ ψ₀ s hi h hv
  have hc := fderiv_zeta_comp P AH n₀ north x₀ ψ₀ s hi h hv i
  rw [hd] at hc
  rw [hc, al7_smul_sum]
  have hG := GamF_read P AH n₀ north x₀ ψ₀ s hi h hv i
  have e1 : (ghChartW P n₀ north x₀ ψ₀ s v).1 = n₀ + chartT P n₀ s v := rfl
  have e2 : (ghChartW P n₀ north x₀ ψ₀ s v).2 = ghF P north x₀ ψ₀ s (wProj v) := rfl
  rw [e1, e2, hG, ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, smul_smul]
  congr 1; ring

theorem read_dgamma (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    ghReadW P n₀ north x₀ ψ₀ s (k := 3) (fun w : W ↦ extDeriv (fun w' : W ↦ endGammaA P w'.1 w'.2) w) v =
      Scales.mt P • (ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (dzc P x₀ s 0 v)) (FA P north x₀ s 0 v) +
        ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (dzc P x₀ s 1 v)) (FA P north x₀ s 1 v) +
        ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (dzc P x₀ s 2 v)) (FA P north x₀ s 2 v)) := by
  have hz := sq_gt_two P AH north x₀ ψ₀ s hi h hv
  have hz' : 2 < sqNorm (ghChartW P n₀ north x₀ ψ₀ s v).2 := hz
  unfold ghReadW
  beta_reduce
  rw [fderiv_ghChartW P AH n₀ north x₀ ψ₀ s hi h hv, dGammaA_eq P (ghChartW P n₀ north x₀ ψ₀ s v) hz',
    Fin.sum_univ_three, cclW_smul, cclW_add, cclW_add, read_dgamma_step P AH n₀ north x₀ ψ₀ s hi h hv 0,
    read_dgamma_step P AH n₀ north x₀ ψ₀ s hi h hv 1, read_dgamma_step P AH n₀ north x₀ ψ₀ s hi h hv 2]
  have hs : s ≠ 0 := h.1.ne'
  have e : s⁻¹ ^ 3 * s ^ 3 = 1 := by field_simp
  simp only [smul_add, smul_smul]
  have e2 : s⁻¹ ^ 3 * (Scales.mt P * (s ^ 3)) = Scales.mt P := by
    calc s⁻¹ ^ 3 * (Scales.mt P * (s ^ 3)) = Scales.mt P * (s⁻¹ ^ 3 * s ^ 3) := by ring
      _ = _ := by rw [e, mul_one]
  rw [e2]

end EGM9
end Approx
end EinsteinSmallDiameter
