import EinsteinSmallDiameter.Approx.ExtGammaMatchAux14

/-!
# `ExtGammaMatchAux15`: the reading of `β_Ψ` in the chart (exact formula and jets)
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem jb_zero (U : Set E7) (C : ℝ) (hC : 0 ≤ C) : JB 3 U (fun _ : E7 ↦ (0 : ℝ)) C := by
  have := JB.const (n := 3) U (0 : ℝ)
  simpa using this.mono le_rfl (by simpa using hC)

theorem jb_cz {h : E4 → Fin 4 → ℝ} {C : ℝ} (hC : 0 ≤ C) (hh : ∀ a, JB 3 (ball (0 : E4) 1) (fun w ↦ h w a) C)
    (j : Fin 7) : JB 3 (ball (0 : E7) 1) (fun v ↦ cz (fun a ↦ h (wProj v) a) j) (6 * C) := by
  have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have hz := jb_zero (ball (0 : E7) 1) (6 * C) (by positivity)
  have hw : ∀ a, JB 3 (ball (0 : E7) 1) (fun v ↦ h (wProj v) a) (6 * C) := fun a ↦ by
    have := jb_wProj hC (hh a)
    rwa [h6] at this
  fin_cases j
  · exact (hw 0).congr isOpen_ball (fun v _ ↦ by simp [cz])
  · exact hz.congr isOpen_ball (fun v _ ↦ by simp [cz])
  · exact hz.congr isOpen_ball (fun v _ ↦ by simp [cz])
  · exact hz.congr isOpen_ball (fun v _ ↦ by simp [cz])
  · exact (hw 1).congr isOpen_ball (fun v _ ↦ by simp [cz])
  · exact (hw 2).congr isOpen_ball (fun v _ ↦ by simp [cz])
  · exact (hw 3).congr isOpen_ball (fun v _ ↦ by simp [cz])

noncomputable def XiC (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (k : Fin 3) (v : E7) : Fin 7 → ℝ :=
  cz (fun a ↦ xiHat P north x₀ s k (wProj v) a)

noncomputable def IwC (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (a b : Fin 3) (v : E7) : Fin 7 → ℝ :=
  cz (fun c ↦ iwHat P north x₀ s a b (wProj v) c)

theorem jb_XiC : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ (k : Fin 3) (j : Fin 7),
      JB 3 (ball (0 : E7) 1) (fun v ↦ XiC P north x₀ s k v j) (C * ‖x₀‖) := by
  obtain ⟨C, hC0, hC⟩ := jb_xiHat
  refine ⟨6 * C, by positivity, fun P AH north x₀ ψ₀ s hi h k j ↦ ?_⟩
  have := jb_cz (h := fun w a ↦ xiHat P north x₀ s k w a) (by
    have := one_le_norm_x0 P AH north x₀ s hi h; positivity) (fun a ↦ hC P AH north x₀ ψ₀ s hi h k a) j
  refine (this.mono le_rfl (le_of_eq ?_))
  ring

theorem jb_IwC : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ (a b : Fin 3) (j : Fin 7),
      JB 3 (ball (0 : E7) 1) (fun v ↦ IwC P north x₀ s a b v j) (C * ‖x₀‖) := by
  obtain ⟨C, hC0, hC⟩ := jb_iwHat
  refine ⟨6 * C, by positivity, fun P AH north x₀ ψ₀ s hi h a b j ↦ ?_⟩
  have := jb_cz (h := fun w c ↦ iwHat P north x₀ s a b w c) (by
    have := one_le_norm_x0 P AH north x₀ s hi h; positivity) (fun c ↦ hC P AH north x₀ ψ₀ s hi h a b c) j
  refine (this.mono le_rfl (le_of_eq ?_))
  ring

/-! ### algebra of the reading -/

theorem ccl_add {k : ℕ} (G : E7 →L[ℝ] C2) (a b : C2 [⋀^Fin k]→L[ℝ] ℝ) :
    (a + b).compContinuousLinearMap G = a.compContinuousLinearMap G + b.compContinuousLinearMap G := by
  ext v; simp

theorem ccl_sub {k : ℕ} (G : E7 →L[ℝ] C2) (a b : C2 [⋀^Fin k]→L[ℝ] ℝ) :
    (a - b).compContinuousLinearMap G = a.compContinuousLinearMap G - b.compContinuousLinearMap G := by
  ext v; simp

theorem ccl_smul {k : ℕ} (G : E7 →L[ℝ] C2) (c : ℝ) (a : C2 [⋀^Fin k]→L[ℝ] ℝ) :
    (c • a).compContinuousLinearMap G = c • a.compContinuousLinearMap G := by
  ext v; simp

theorem al7_add (f g : E7 →L[ℝ] ℝ) : al7 (f + g) = al7 f + al7 g := by
  ext m; simp [al7]

theorem oc_smul (c : ℝ) (h : Fin 7 → ℝ) : oc (fun j ↦ c * h j) = c • oc h := by
  unfold oc; simp [Finset.smul_sum, smul_smul]

theorem cz_smul (c : ℝ) (h : Fin 4 → ℝ) : cz (fun a ↦ c * h a) = fun j ↦ c * cz h j := by
  funext j; fin_cases j <;> simp [cz]

theorem oc_add (c d : Fin 7 → ℝ) : oc (fun j ↦ c j + d j) = oc c + oc d := by
  unfold oc; simp [add_smul, Finset.sum_add_distrib]

theorem wC_comp (u v : C2 →L[ℝ] ℝ) (G : E7 →L[ℝ] C2) :
    (ExtGammaMatch.wC u v).compContinuousLinearMap G =
      ContinuousAlternatingMap.wedge (al7 (u.comp G)) (al7 (v.comp G)) := by
  unfold ExtGammaMatch.wC
  rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap]
  congr 1 <;> (ext m; simp [ExtGammaMatch.al1C, al7])

theorem al7_xiL (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (k : Fin 3) :
    al7 ((ExtGammaMatch.xiL k (ghF P north x₀ ψ₀ s (wProj v))).comp (Gm P north x₀ ψ₀ s v)) =
      ghκ P s • oc (XiC P north x₀ s k v) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  rw [al7_comp_G]
  have : (fun a ↦ ExtGammaMatch.xiL k (ghF P north x₀ ψ₀ s (wProj v))
      (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj v) (e4 a))) =
      fun a ↦ ghκ P s * xiHat P north x₀ s k (wProj v) a := funext fun a ↦ xiL_e4 P AH north x₀ ψ₀ s hi h hw k a
  rw [this, cz_smul, oc_smul]
  rfl

theorem al7_iwL (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (a b : Fin 3) :
    al7 ((ExtGammaMatch.iwL a b (ghF P north x₀ ψ₀ s (wProj v))).comp (Gm P north x₀ ψ₀ s v)) =
      ghκ P s • oc (IwC P north x₀ s a b v) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  rw [al7_comp_G]
  have : (fun c ↦ ExtGammaMatch.iwL a b (ghF P north x₀ ψ₀ s (wProj v))
      (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj v) (e4 c))) =
      fun c ↦ ghκ P s * iwHat P north x₀ s a b (wProj v) c := funext fun c ↦ iwL_e4 P AH north x₀ ψ₀ s hi h hw a b c
  rw [this, cz_smul, oc_smul]
  rfl

/-- the normalised `β_j` of the chart. -/
noncomputable def bHat (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (j : Fin 3) (v : E7) : Alt 2 :=
  (1 / 3 : ℝ) • (ContinuousAlternatingMap.wedge (oc (XiC P north x₀ s j v)) (oc (IwC P north x₀ s (j + 2) (j + 1) v)) +
    ContinuousAlternatingMap.wedge (oc (XiC P north x₀ s (j + 1) v)) (oc (IwC P north x₀ s (j + 2) j v)) -
    (ContinuousAlternatingMap.wedge (oc (XiC P north x₀ s (j + 2) v)) (oc (IwC P north x₀ s j (j + 1) v)) +
      ContinuousAlternatingMap.wedge (oc (XiC P north x₀ s (j + 2) v)) (oc (IwC P north x₀ s (j + 1) j v))))

/-- the normalised `β_Ψ = −4(2β₀ + β₁)` of the chart. -/
noncomputable def BHat (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7) : Alt 2 :=
  (-4 : ℝ) • ((2 : ℝ) • bHat P north x₀ s 0 v + bHat P north x₀ s 1 v)

theorem b2_comp (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (j : Fin 3) :
    (ExtGammaMatch.b2 j (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap (Gm P north x₀ ψ₀ s v) =
      ghκ P s ^ 2 • bHat P north x₀ s j v := by
  unfold ExtGammaMatch.b2 bHat
  rw [ccl_smul, ccl_sub, ccl_add, wC_comp, wC_comp, wC_comp, ContinuousLinearMap.add_comp, al7_add,
    al7_xiL P AH north x₀ ψ₀ s hi h hv, al7_xiL P AH north x₀ ψ₀ s hi h hv, al7_xiL P AH north x₀ ψ₀ s hi h hv,
    al7_iwL P AH north x₀ ψ₀ s hi h hv, al7_iwL P AH north x₀ ψ₀ s hi h hv, al7_iwL P AH north x₀ ψ₀ s hi h hv,
    al7_iwL P AH north x₀ ψ₀ s hi h hv]
  simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, smul_smul,
    ContinuousAlternatingMap.wedge_add_right]
  module

theorem bt_comp (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    (ExtGammaMatch.bt (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap (Gm P north x₀ ψ₀ s v) =
      ghκ P s ^ 2 • BHat P north x₀ s v := by
  unfold ExtGammaMatch.bt BHat
  rw [ccl_smul, ccl_add, ccl_smul, b2_comp P AH north x₀ ψ₀ s hi h hv, b2_comp P AH north x₀ ψ₀ s hi h hv]
  module

theorem jb_bHat : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ j : Fin 3,
      JB 3 (ball (0 : E7) 1) (bHat P north x₀ s j) (C * ‖x₀‖ ^ 2) := by
  obtain ⟨Cx, hCx0, hCx⟩ := jb_XiC
  obtain ⟨Cw, hCw0, hCw⟩ := jb_IwC
  obtain ⟨K, hK0, hK⟩ := jb_wedge_oc
  refine ⟨48 * K * (Cx * Cw), by positivity, fun P AH north x₀ ψ₀ s hi h j ↦ ?_⟩
  have hx1 := one_le_norm_x0 P AH north x₀ s hi h
  have hx0 : 0 ≤ ‖x₀‖ := by linarith
  have W : ∀ k l m n : Fin 3, JB 3 (ball (0 : E7) 1)
      (fun v ↦ ContinuousAlternatingMap.wedge (oc (XiC P north x₀ s k v)) (oc (IwC P north x₀ s m n v)))
      (K * (Cx * ‖x₀‖) * (Cw * ‖x₀‖)) := fun k l m n ↦ by
    exact hK isOpen_ball (fun j v ↦ XiC P north x₀ s k v j) (fun j v ↦ IwC P north x₀ s m n v j) _ _
      (by positivity) (by positivity) (fun j ↦ hCx P AH north x₀ ψ₀ s hi h k j) (fun j ↦ hCw P AH north x₀ ψ₀ s hi h m n j)
  have t := ((((W j 0 (j + 2) (j + 1)).add isOpen_ball (W (j + 1) 0 (j + 2) j)).sub isOpen_ball
    ((W (j + 2) 0 j (j + 1)).add isOpen_ball (W (j + 2) 0 (j + 1) j)))).smul_const isOpen_ball (1 / 3 : ℝ)
  refine (t.mono le_rfl ?_).congr isOpen_ball (fun v _ ↦ rfl)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  nlinarith [mul_nonneg hK0 (mul_nonneg hCx0 hCw0), sq_nonneg ‖x₀‖]

theorem jb_BHat : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → JB 3 (ball (0 : E7) 1) (BHat P north x₀ s) (C * ‖x₀‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := jb_bHat
  refine ⟨12 * C, by positivity, fun P AH north x₀ ψ₀ s hi h ↦ ?_⟩
  have t := ((((hC P AH north x₀ ψ₀ s hi h 0).smul_const isOpen_ball (2 : ℝ)).add isOpen_ball
    (hC P AH north x₀ ψ₀ s hi h 1))).smul_const isOpen_ball (-4 : ℝ)
  refine (t.mono le_rfl ?_).congr isOpen_ball (fun v _ ↦ rfl)
  rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [mul_nonneg hC0 (sq_nonneg ‖x₀‖)]

end EGM9
end Approx
end EinsteinSmallDiameter
