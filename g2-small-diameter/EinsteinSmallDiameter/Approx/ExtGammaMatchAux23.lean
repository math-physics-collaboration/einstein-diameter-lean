import EinsteinSmallDiameter.Approx.ExtGammaMatchAux22

/-!
# `ExtGammaMatchAux23`: jets of `FA`, the reading of `γ_A`, `endGammaA_readU`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem jb_LamC (c : ℝ) (hc : |c| ≤ 2) (j : Fin 3) (k : Fin 7) :
    JB 3 (ball (0 : E7) 1) (fun v ↦ LamC c j v k) (1 + 2 * ‖(E7.coord 2 : E7 →L[ℝ] ℝ)‖) := by
  have hn := norm_nonneg (E7.coord 2 : E7 →L[ℝ] ℝ)
  have hcst : ∀ a : ℝ, |a| ≤ 1 → JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ a) (1 + 2 * ‖(E7.coord 2 : E7 →L[ℝ] ℝ)‖) :=
    fun a ha ↦ (JB.const (n := 3) (ball (0 : E7) 1) a).mono le_rfl (by simp only [Real.norm_eq_abs]; linarith)
  have hv : JB 3 (ball (0 : E7) 1) (fun v ↦ -(c * E7.coord 2 v)) (1 + 2 * ‖(E7.coord 2 : E7 →L[ℝ] ℝ)‖) := by
    have := (jb_clm_ball_gen (E7.coord 2 : E7 →L[ℝ] ℝ)).smul_const isOpen_ball (-c)
    refine (this.mono le_rfl ?_).congr isOpen_ball (fun v _ ↦ by simp)
    rw [abs_neg]; nlinarith [abs_nonneg c]
  fin_cases j <;> fin_cases k <;> simp [LamC]
  all_goals first | exact hv | exact hcst _ (by simp)

theorem c_le_two (P : Params) (s : ℝ) (x₀ : E3) (hs : s ≤ P.gs * ‖x₀‖) (hs0 : 0 < s)
    (hm : Scales.mt P * (P.gs * ‖x₀‖) ≤ 1) : |s * P.LT / (P.L2 * P.L3)| ≤ 2 := by
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have e : s * P.LT / (P.L2 * P.L3) = 2 * Scales.mt P * s := by
    unfold Scales.mt; field_simp
  have hmt : 0 ≤ Scales.mt P := by unfold Scales.mt; positivity
  rw [e, abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs hmt]

theorem jb_FA : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 → ∀ i : Fin 3,
      JB 3 (ball (0 : E7) 1) (FA P north x₀ s i) C := by
  obtain ⟨K, hK0, hK⟩ := jb_wedge_oc
  obtain ⟨K2, hK20, hK2⟩ := jb_oc2
  obtain ⟨Cq, hCq0, hCq⟩ := jb_W2q
  set Cl := 1 + 2 * ‖(E7.coord 2 : E7 →L[ℝ] ℝ)‖ with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  refine ⟨K * Cl * Cl + |(1 / 64 : ℝ)| * (K2 * Cq), by positivity, fun P AH north x₀ ψ₀ s hi h hm i ↦ ?_⟩
  have hc := c_le_two P s x₀ h.2.2.1 h.1 hm
  have t1 := hK isOpen_ball (fun j v ↦ LamC (s * P.LT / (P.L2 * P.L3)) (i + 1) v j)
    (fun j v ↦ LamC (s * P.LT / (P.L2 * P.L3)) (i + 2) v j) Cl Cl hCl0 hCl0
    (fun j ↦ jb_LamC _ hc _ j) (fun j ↦ jb_LamC _ hc _ j)
  have t2 := (hK2 isOpen_ball (fun a b v ↦ ThC P north x₀ s v a * DxC i b -
      Vx P x₀ s (wProj v) * (DxC (i + 1) a * DxC (i + 2) b)) Cq hCq0
    (fun a b ↦ hCq P AH north x₀ ψ₀ s hi h i a b)).smul_const isOpen_ball (1 / 64 : ℝ)
  exact (t1.add isOpen_ball t2).congr isOpen_ball (fun v _ ↦ rfl)

theorem read_gammaA (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    ghReadW P n₀ north x₀ ψ₀ s (fun w : W ↦ endGammaA P w.1 w.2) v =
      Scales.mt P • (zetaw P x₀ s (wProj v) 0 • FA P north x₀ s 0 v + zetaw P x₀ s (wProj v) 1 • FA P north x₀ s 1 v +
        zetaw P x₀ s (wProj v) 2 • FA P north x₀ s 2 v) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  unfold ghReadW
  rw [fderiv_ghChartW P AH n₀ north x₀ ψ₀ s hi h hv]
  show s⁻¹ ^ 2 • (endGammaA P (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap _ = _
  rw [endGammaA_eq, cclW_smul, cclW_add, cclW_add, cclW_smul, cclW_smul, cclW_smul,
    GamF_read P AH n₀ north x₀ ψ₀ s hi h hv, GamF_read P AH n₀ north x₀ ψ₀ s hi h hv,
    GamF_read P AH n₀ north x₀ ψ₀ s hi h hv, zeta_ghF P AH north x₀ ψ₀ s hi h hw,
    zeta_ghF P AH north x₀ ψ₀ s hi h hw, zeta_ghF P AH north x₀ ψ₀ s hi h hw]
  have hs : s ≠ 0 := h.1.ne'
  have e : s⁻¹ ^ 2 * s ^ 2 = 1 := by field_simp
  simp only [smul_add, smul_smul]
  have e2 : ∀ a : ℝ, s⁻¹ ^ 2 * (Scales.mt P * (a * s ^ 2)) = Scales.mt P * a := fun a ↦ by
    calc s⁻¹ ^ 2 * (Scales.mt P * (a * s ^ 2)) = Scales.mt P * a * (s⁻¹ ^ 2 * s ^ 2) := by ring
      _ = _ := by rw [e, mul_one]
  rw [e2, e2, e2]

/-- **`endGammaA_readU` (X2).** `|γ_A|` reads `≲ m̃ r²` with three derivatives. -/
theorem endGammaA_readU_X2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 →
    EndReadU P n₀ north x₀ ψ₀ s (k := 2) (fun w ↦ endGammaA P w.1 w.2) 3
      (C * Scales.mt P * (P.gs * ‖x₀‖) ^ 2) := by
  obtain ⟨Cz, hCz0, hCz⟩ := jb_zetaw
  obtain ⟨CF, hCF0, hCF⟩ := jb_FA
  set Lm := ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt 2 →L[ℝ] Alt 2)‖ with hLm
  have hLm0 : 0 ≤ Lm := norm_nonneg _
  refine ⟨6 * (3 * (Lm * 2 ^ 3 * (6 * Cz) * CF)), by positivity, fun P AH n₀ north x₀ ψ₀ s hi h hm ↦ ?_⟩
  have hmt := mt_nonneg' P
  have hg := P.gs_pos
  have hz : ∀ i : Fin 3, JB 3 (ball (0 : E7) 1) (fun v ↦ zetaw P x₀ s (wProj v) i * 1 + 0 * 0) ((Nat.factorial 3 : ℝ) * (Cz * (P.gs * ‖x₀‖) ^ 2)) :=
    fun i ↦ by
      have := jb_wProj (f := fun w ↦ zetaw P x₀ s w i) (by positivity) (hCz P AH north x₀ ψ₀ s hi h i)
      simpa using this
  have hz' : ∀ i : Fin 3, JB 3 (ball (0 : E7) 1) (fun v ↦ zetaw P x₀ s (wProj v) i) (6 * (Cz * (P.gs * ‖x₀‖) ^ 2)) :=
    fun i ↦ by
      have := hz i
      simp only [mul_one, mul_zero, add_zero] at this
      have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rwa [h6] at this
  have hs : ∀ i : Fin 3, JB 3 (ball (0 : E7) 1) (fun v ↦ zetaw P x₀ s (wProj v) i • FA P north x₀ s i v)
      (Lm * 2 ^ 3 * (6 * (Cz * (P.gs * ‖x₀‖) ^ 2)) * CF) := fun i ↦
    jb_smulfun (by positivity) hCF0 (hz' i) (hCF P AH north x₀ ψ₀ s hi h hm i)
  have t := (((hs 0).add isOpen_ball (hs 1)).add isOpen_ball (hs 2)).smul_const isOpen_ball (Scales.mt P)
  refine endReadU_of_JB P n₀ north x₀ ψ₀ s _ _ _ _ (by positivity) ?_
    (fun v hv ↦ read_gammaA P AH n₀ north x₀ ψ₀ s hi h hv) t
  rw [abs_of_nonneg hmt]
  exact le_of_eq (by ring)

end EGM9
end Approx
end EinsteinSmallDiameter
