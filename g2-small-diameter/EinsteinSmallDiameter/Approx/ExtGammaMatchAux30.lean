import EinsteinSmallDiameter.Approx.ExtGammaMatchAux29

/-!
# `ExtGammaMatchAux30`: `dEndGammaA_readU`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem oc2_addsmul (f g : Fin 7 → Fin 7 → ℝ) (c : ℝ) :
    oc2 (fun a b ↦ f a b + c * g a b) = oc2 f + c • oc2 g := by
  unfold oc2
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  module

theorem FA_eq_oc2 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (i : Fin 3) (v : E7) :
    FA P north x₀ s i v = oc2 (fun a b ↦
      LamC (s * P.LT / (P.L2 * P.L3)) (i + 1) v a * LamC (s * P.LT / (P.L2 * P.L3)) (i + 2) v b +
        (1 / 64 : ℝ) * (ThC P north x₀ s v a * DxC i b -
          Vx P x₀ s (wProj v) * (DxC (i + 1) a * DxC (i + 2) b))) := by
  unfold FA W2Hat
  rw [oc2_addsmul, wedge_oc_oc]

theorem jb_FAc : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 → ∀ (i : Fin 3) (a b : Fin 7),
      JB 3 (ball (0 : E7) 1) (fun v ↦ LamC (s * P.LT / (P.L2 * P.L3)) (i + 1) v a *
        LamC (s * P.LT / (P.L2 * P.L3)) (i + 2) v b + (1 / 64 : ℝ) * (ThC P north x₀ s v a * DxC i b -
          Vx P x₀ s (wProj v) * (DxC (i + 1) a * DxC (i + 2) b))) C := by
  obtain ⟨Cq, hCq0, hCq⟩ := jb_W2q
  set Cl := 1 + 2 * ‖(E7.coord 2 : E7 →L[ℝ] ℝ)‖ with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  refine ⟨8 * Cl * Cl + |(1 / 64 : ℝ)| * Cq, by positivity, fun P AH north x₀ ψ₀ s hi h hm i a b ↦ ?_⟩
  have hc := c_le_two P s x₀ h.2.2.1 h.1 hm
  have t1 := jb_mul3 isOpen_ball hCl0 hCl0 (jb_LamC _ hc (i + 1) a) (jb_LamC _ hc (i + 2) b)
  have t2 := (hCq P AH north x₀ ψ₀ s hi h i a b).smul_const isOpen_ball (1 / 64 : ℝ)
  refine (t1.add isOpen_ball t2).congr isOpen_ball (fun v _ ↦ ?_)
  simp only [smul_eq_mul]

theorem jb_dzc : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ (i : Fin 3) (j : Fin 7),
      JB 3 (ball (0 : E7) 1) (fun v ↦ dzc P x₀ s i v j) (C * (P.gs * ‖x₀‖)) := by
  obtain ⟨C, hC0, hC⟩ := jb_Xa
  refine ⟨6 * C, by positivity, fun P AH north x₀ ψ₀ s hi h i j ↦ ?_⟩
  have hg := P.gs_pos
  have hx1 := one_le_norm_x0 P AH north x₀ s hi h
  have hr : 0 ≤ P.gs * ‖x₀‖ := by positivity
  have hX : ∀ a : Fin 3, JB 3 (ball (0 : E7) 1) (fun v ↦ Xa P x₀ s (wProj v) a) (6 * (C * (P.gs * ‖x₀‖))) := fun a ↦ by
    have := jb_wProj (by positivity) (hC P AH north x₀ ψ₀ s hi h a)
    have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rwa [h6] at this
  have hz := jb_zero (ball (0 : E7) 1) (6 * C * (P.gs * ‖x₀‖)) (by positivity)
  have sc : ∀ (a : Fin 3) (c : ℝ), |c| ≤ 1 → JB 3 (ball (0 : E7) 1) (fun v ↦ c * Xa P x₀ s (wProj v) a)
      (6 * C * (P.gs * ‖x₀‖)) := fun a c hc ↦ by
    have := (hX a).smul_const isOpen_ball c
    refine (this.mono le_rfl ?_).congr isOpen_ball (fun v _ ↦ by simp)
    have h0 : 0 ≤ 6 * (C * (P.gs * ‖x₀‖)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hc h0]
  fin_cases i
  · fin_cases j
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact (sc 1 (-(1 / 8)) (by norm_num)).congr isOpen_ball (fun v _ ↦ by simp [dzc]; ring)
    · exact (sc 0 (1 / 8) (by norm_num)).congr isOpen_ball (fun v _ ↦ by simp [dzc]; ring)
  · fin_cases j
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact (sc 1 (1 / 2) (by norm_num)).congr isOpen_ball (fun v _ ↦ by simp [dzc]; ring)
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact (sc 2 (-(1 / 2)) (by norm_num)).congr isOpen_ball (fun v _ ↦ by simp [dzc]; ring)
  · fin_cases j
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])
    · exact (sc 0 (1 / 2) (by norm_num)).congr isOpen_ball (fun v _ ↦ by simp [dzc]; ring)
    · exact (sc 2 (1 / 2) (by norm_num)).congr isOpen_ball (fun v _ ↦ by simp [dzc]; ring)
    · exact hz.congr isOpen_ball (fun v _ ↦ by simp [dzc])

/-- **`dEndGammaA_readU` (X2).** `|dγ_A|` reads `≲ m̃ r` with three derivatives. -/
theorem dEndGammaA_readU_X2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 →
    EndReadU P n₀ north x₀ ψ₀ s (k := 3) (fun w ↦ extDeriv (fun w' : W ↦ endGammaA P w'.1 w'.2) w) 3
      (C * Scales.mt P * (P.gs * ‖x₀‖)) := by
  obtain ⟨Cd, hCd0, hCd⟩ := jb_dzc
  obtain ⟨Cf, hCf0, hCf⟩ := jb_FAc
  obtain ⟨K, hK0, hK⟩ := jb_wedge_oc_oc2
  refine ⟨6 * (3 * (K * Cd * Cf)), by positivity, fun P AH n₀ north x₀ ψ₀ s hi h hm ↦ ?_⟩
  have hmt := mt_nonneg' P
  have hg := P.gs_pos
  have hr : 0 ≤ P.gs * ‖x₀‖ := by have := one_le_norm_x0 P AH north x₀ s hi h; positivity
  have T : ∀ i : Fin 3, JB 3 (ball (0 : E7) 1) (fun v ↦ ContinuousAlternatingMap.wedge (k := 1) (l := 2)
      (oc (dzc P x₀ s i v)) (FA P north x₀ s i v)) (K * (Cd * (P.gs * ‖x₀‖)) * Cf) := fun i ↦ by
    have := hK isOpen_ball (fun j v ↦ dzc P x₀ s i v j) (fun a b v ↦
      LamC (s * P.LT / (P.L2 * P.L3)) (i + 1) v a * LamC (s * P.LT / (P.L2 * P.L3)) (i + 2) v b +
        (1 / 64 : ℝ) * (ThC P north x₀ s v a * DxC i b - Vx P x₀ s (wProj v) * (DxC (i + 1) a * DxC (i + 2) b)))
      (Cd * (P.gs * ‖x₀‖)) Cf (by positivity) hCf0 (fun j ↦ hCd P AH north x₀ ψ₀ s hi h i j)
      (fun a b ↦ hCf P AH north x₀ ψ₀ s hi h hm i a b)
    refine this.congr isOpen_ball (fun v _ ↦ ?_)
    rw [FA_eq_oc2]
  have t := (((T 0).add isOpen_ball (T 1)).add isOpen_ball (T 2)).smul_const isOpen_ball (Scales.mt P)
  refine endReadU_of_JB P n₀ north x₀ ψ₀ s _ _ _ _ (by positivity) ?_
    (fun v hv ↦ read_dgamma P AH n₀ north x₀ ψ₀ s hi h hv) t
  rw [abs_of_nonneg hmt]
  exact le_of_eq (by ring)

end EGM9
end Approx
end EinsteinSmallDiameter
