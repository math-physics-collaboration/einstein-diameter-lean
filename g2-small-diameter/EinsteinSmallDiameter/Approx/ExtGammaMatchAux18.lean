import EinsteinSmallDiameter.Approx.ExtGammaMatchAux17

/-!
# `ExtGammaMatchAux18`: the chart readings of `θ`, `dx_j`, `W_j^TN`, `ξ_j^♭∧W_j`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem al1C_comp (u : C2 →L[ℝ] ℝ) (G : E7 →L[ℝ] C2) :
    (ExtGammaMatch.al1C u).compContinuousLinearMap G = al7 (u.comp G) := by
  ext m; simp [ExtGammaMatch.al1C, al7]

theorem oc2_comb (f g : Fin 7 → Fin 7 → ℝ) (c : ℝ) :
    oc2 (fun a b ↦ f a b - c * g a b) = oc2 f - c • oc2 g := by
  unfold oc2
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  module

/-- coefficient arrays of `θ` and `dx_j` in the chart (divided by `κ`). -/
noncomputable def ThC (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7) : Fin 7 → ℝ :=
  cz (fun a ↦ thHat north (xw P x₀ s (wProj v)) a)

def DxC (j : Fin 3) : Fin 7 → ℝ := cz (fun a ↦ dxh j a)

theorem al7_thL (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    al7 ((ExtGammaMatch.thL (ghF P north x₀ ψ₀ s (wProj v))).comp (Gm P north x₀ ψ₀ s v)) =
      ghκ P s • oc (ThC P north x₀ s v) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  rw [al7_comp_G]
  have : (fun a ↦ ExtGammaMatch.thL (ghF P north x₀ ψ₀ s (wProj v))
      (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj v) (e4 a))) =
      fun a ↦ ghκ P s * thHat north (xw P x₀ s (wProj v)) a := funext fun a ↦ by
    rw [ExtGammaMatch.thL_apply, ghF_theta_hat P AH north x₀ ψ₀ s hi h hw a]; rfl
  rw [this, cz_smul, oc_smul]
  rfl

theorem al7_dxL (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (j : Fin 3) :
    al7 ((ExtGammaMatch.dxL j (ghF P north x₀ ψ₀ s (wProj v))).comp (Gm P north x₀ ψ₀ s v)) =
      ghκ P s • oc (DxC j) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  rw [al7_comp_G]
  have : (fun a ↦ ExtGammaMatch.dxL j (ghF P north x₀ ψ₀ s (wProj v))
      (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj v) (e4 a))) = fun a ↦ ghκ P s * dxh j a :=
    funext fun a ↦ by
      rw [ExtGammaMatch.dxL_apply, ghF_dx_basis P AH north x₀ ψ₀ s hi h hw a j]; rfl
  rw [this, cz_smul, oc_smul]
  rfl

/-- the chart reading of `W_j^TN` divided by `κ²`. -/
noncomputable def W2Hat (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (j : Fin 3) (v : E7) : Alt 2 :=
  oc2 (fun a b ↦ ThC P north x₀ s v a * DxC j b -
    Vx P x₀ s (wProj v) * (DxC (j + 1) a * DxC (j + 2) b))

theorem W2_comp (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (j : Fin 3) :
    (ExtGammaMatch.W2 j (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap (Gm P north x₀ ψ₀ s v) =
      ghκ P s ^ 2 • W2Hat P north x₀ s j v := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  unfold ExtGammaMatch.W2 W2Hat
  rw [ccl_sub, ccl_smul, wC_comp, wC_comp, al7_thL P AH north x₀ ψ₀ s hi h hv, al7_dxL P AH north x₀ ψ₀ s hi h hv,
    al7_dxL P AH north x₀ ψ₀ s hi h hv, al7_dxL P AH north x₀ ψ₀ s hi h hv,
    Vfun_ghF P AH north x₀ ψ₀ s hi h hw, oc2_comb]
  simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, smul_smul,
    wedge_oc_oc]
  module

/-- the chart reading of `ξ_j^♭∧W_j` divided by `κ³`. -/
noncomputable def aHat (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (j : Fin 3) (v : E7) : Alt 3 :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (XiC P north x₀ s j v)) (W2Hat P north x₀ s j v)

theorem aC_comp (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (j : Fin 3) :
    (ExtGammaMatch.aC j (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap (Gm P north x₀ ψ₀ s v) =
      ghκ P s ^ 3 • aHat P north x₀ s j v := by
  unfold ExtGammaMatch.aC aHat
  rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, al1C_comp, W2_comp P AH north x₀ ψ₀ s hi h hv,
    al7_xiL P AH north x₀ ψ₀ s hi h hv, ContinuousAlternatingMap.wedge_smul_left,
    ContinuousAlternatingMap.wedge_smul_right, smul_smul]
  congr 1; ring

theorem jb_ThC : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ j : Fin 7,
      JB 3 (ball (0 : E7) 1) (fun v ↦ ThC P north x₀ s v j) C := by
  obtain ⟨C, hC0, hC⟩ := jb_thHat_w
  refine ⟨6 * C, by positivity, fun P AH north x₀ ψ₀ s hi h j ↦ ?_⟩
  exact jb_cz (h := fun w a ↦ thHat north (xw P x₀ s w) a) hC0 (fun a ↦ hC P AH north x₀ ψ₀ s hi h a) j

theorem jb_DxC (j : Fin 3) (i : Fin 7) : JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ DxC j i) 1 := by
  have := JB.const (n := 3) (ball (0 : E7) 1) (DxC j i)
  refine this.mono le_rfl ?_
  fin_cases i <;> simp [DxC, cz, dxh] <;> split_ifs <;> simp

theorem jb_VxW : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi →
      JB 3 (ball (0 : E7) 1) (fun v ↦ Vx P x₀ s (wProj v)) C := by
  obtain ⟨C, hC0, hC⟩ := jb_Vx
  refine ⟨(Nat.factorial 3 : ℝ) * C, by positivity, fun P AH north x₀ ψ₀ s hi h ↦ ?_⟩
  exact jb_wProj hC0 (hC P AH north x₀ ψ₀ s hi h)

theorem jb_W2q : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ (j : Fin 3) (a b : Fin 7),
      JB 3 (ball (0 : E7) 1) (fun v ↦ ThC P north x₀ s v a * DxC j b -
        Vx P x₀ s (wProj v) * (DxC (j + 1) a * DxC (j + 2) b)) C := by
  obtain ⟨Ct, hCt0, hCt⟩ := jb_ThC
  obtain ⟨CV, hCV0, hCV⟩ := jb_VxW
  refine ⟨8 * Ct * 1 + 8 * CV * (8 * 1 * 1), by positivity, fun P AH north x₀ ψ₀ s hi h j a b ↦ ?_⟩
  have t1 := jb_mul3 isOpen_ball hCt0 zero_le_one (hCt P AH north x₀ ψ₀ s hi h a) (jb_DxC j b)
  have t2 := jb_mul3 isOpen_ball zero_le_one zero_le_one (jb_DxC (j + 1) a) (jb_DxC (j + 2) b)
  have t3 := jb_mul3 isOpen_ball hCV0 (by positivity) (hCV P AH north x₀ ψ₀ s hi h) t2
  exact t1.sub isOpen_ball t3

theorem jb_aHat : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ j : Fin 3,
      JB 3 (ball (0 : E7) 1) (aHat P north x₀ s j) (C * ‖x₀‖) := by
  obtain ⟨Cx, hCx0, hCx⟩ := jb_XiC
  obtain ⟨Cq, hCq0, hCq⟩ := jb_W2q
  obtain ⟨K, hK0, hK⟩ := jb_wedge_oc_oc2
  refine ⟨K * Cx * Cq, by positivity, fun P AH north x₀ ψ₀ s hi h j ↦ ?_⟩
  have hx1 := one_le_norm_x0 P AH north x₀ s hi h
  have := hK isOpen_ball (fun i v ↦ XiC P north x₀ s j v i) (fun a b v ↦ ThC P north x₀ s v a * DxC j b -
        Vx P x₀ s (wProj v) * (DxC (j + 1) a * DxC (j + 2) b)) (Cx * ‖x₀‖) Cq (by positivity) hCq0
    (fun i ↦ hCx P AH north x₀ ψ₀ s hi h j i) (fun a b ↦ hCq P AH north x₀ ψ₀ s hi h j a b)
  refine (this.mono le_rfl (le_of_eq (by ring))).congr isOpen_ball (fun v _ ↦ rfl)

end EGM9
end Approx
end EinsteinSmallDiameter
