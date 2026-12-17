import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd19

/-!
# Phi1RefReadingEnd20: universal jet bounds of the readings of `μ_i` and `ξ₀^♭` on the basis of `E4`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- the common constant `LL ≥ ‖(ucoord c) ∘ Xlin m‖, ‖(ucoord c)∘(apply e4 a)‖`. -/
noncomputable def LLconst : ℝ :=
  (∑ c : Fin 4, ∑ a : Fin 4,
      ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖) +
    ∑ c : Fin 4, ∑ m : Fin 3, ‖(ucoordCLM c).comp (Phi1Bounds.Xlin m)‖

theorem LLconst_nonneg : 0 ≤ LLconst := by
  unfold LLconst
  have h1 : ∀ c a, 0 ≤ ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ :=
    fun c a ↦ ContinuousLinearMap.opNorm_nonneg _
  have h2 : ∀ c m, 0 ≤ ‖(ucoordCLM c).comp (Phi1Bounds.Xlin m)‖ := fun c m ↦ ContinuousLinearMap.opNorm_nonneg _
  exact add_nonneg (Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun a _ ↦ h1 c a)
    (Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun m _ ↦ h2 c m)

theorem LLconst_G (c a : Fin 4) :
    ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ ≤ LLconst := by
  unfold LLconst
  have h1 : ∀ c a, 0 ≤ ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ :=
    fun c a ↦ ContinuousLinearMap.opNorm_nonneg _
  have h2 : ∀ c m, 0 ≤ ‖(ucoordCLM c).comp (Phi1Bounds.Xlin m)‖ := fun c m ↦ ContinuousLinearMap.opNorm_nonneg _
  have s1 : ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ ≤
      ∑ a', ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a')) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ :=
    Finset.single_le_sum (f := fun a' ↦ ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a')) :
      (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖) (fun a' _ ↦ h1 c a') (Finset.mem_univ a)
  have s2 : ∑ a', ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a')) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ ≤
      ∑ c', ∑ a', ‖((ucoordCLM c').comp (ContinuousLinearMap.apply ℝ C2 (e4 a')) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ :=
    Finset.single_le_sum (f := fun c' ↦ ∑ a', ‖((ucoordCLM c').comp (ContinuousLinearMap.apply ℝ C2 (e4 a')) :
      (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖) (fun c' _ ↦ Finset.sum_nonneg fun a' _ ↦ h1 c' a') (Finset.mem_univ c)
  have s3 : 0 ≤ ∑ c : Fin 4, ∑ m : Fin 3, ‖(ucoordCLM c).comp (Phi1Bounds.Xlin m)‖ :=
    Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun m _ ↦ h2 c m
  linarith

theorem LLconst_X (c : Fin 4) (m : Fin 3) : ‖(ucoordCLM c).comp (Phi1Bounds.Xlin m)‖ ≤ LLconst := by
  unfold LLconst
  have h1 : ∀ c a, 0 ≤ ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ :=
    fun c a ↦ ContinuousLinearMap.opNorm_nonneg _
  have h2 : ∀ c m, 0 ≤ ‖(ucoordCLM c).comp (Phi1Bounds.Xlin m)‖ := fun c m ↦ ContinuousLinearMap.opNorm_nonneg _
  have s1 : ‖(ucoordCLM c).comp (Phi1Bounds.Xlin m)‖ ≤ ∑ m', ‖(ucoordCLM c).comp (Phi1Bounds.Xlin m')‖ :=
    Finset.single_le_sum (f := fun m' ↦ ‖(ucoordCLM c).comp (Phi1Bounds.Xlin m')‖) (fun m' _ ↦ h2 c m')
      (Finset.mem_univ m)
  have s2 : ∑ m', ‖(ucoordCLM c).comp (Phi1Bounds.Xlin m')‖ ≤
      ∑ c', ∑ m', ‖(ucoordCLM c').comp (Phi1Bounds.Xlin m')‖ :=
    Finset.single_le_sum (f := fun c' ↦ ∑ m', ‖(ucoordCLM c').comp (Phi1Bounds.Xlin m')‖)
      (fun c' _ ↦ Finset.sum_nonneg fun m' _ ↦ h2 c' m') (Finset.mem_univ c)
  have s3 : 0 ≤ ∑ c : Fin 4, ∑ a : Fin 4,
      ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ :=
    Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun a _ ↦ h1 c a
  linarith

set_option synthInstance.maxHeartbeats 400000 in
theorem jb_Terr_universal (AH : AtiyahHitchinData) : ∃ CE : ℝ, 0 ≤ CE ∧ ∀ (P : Params) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ (k m : Fin 3) (a : Fin 4),
      JB 3 (ball (0 : E4) 1) (Terr P AH north x₀ ψ₀ s k m a) CE := by
  obtain ⟨Cg, hC0, hCg⟩ := ghF_iteratedFDeriv_le
  obtain ⟨B, hB0, hB⟩ := Ejcd_exp AH
  obtain ⟨K0, hK0, hK⟩ := error_universal Cg B AH.c LLconst hC0 hB0 AH.c_pos LLconst_nonneg
  refine ⟨1024 * ‖ContinuousLinearMap.mul ℝ ℝ‖ ^ 2 * K0, by positivity, fun P north x₀ ψ₀ s hi h k m a ↦ ?_⟩
  have := jb_err_general AH hC0 hB0 LLconst_nonneg hK0 hK (fun c d ↦ Ejcd AH k c d)
    (fun c d ↦ Ejcd_smooth AH k c d) (fun c d ↦ hB k c d) (Phi1Bounds.Xlin m) (fun c ↦ LLconst_X c m) LLconst_G
    P north x₀ ψ₀ s hi (hCg P AH north x₀ ψ₀ s hi h) h a
  refine this.congr isOpen_ball (fun w _ ↦ ?_)
  simp only [Terr, Phi1Bounds.Xlin_apply]

set_option synthInstance.maxHeartbeats 400000 in
theorem jb_Xerr_universal (AH : AtiyahHitchinData) : ∃ CE : ℝ, 0 ≤ CE ∧ ∀ (P : Params) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ (a : Fin 4),
      JB 3 (ball (0 : E4) 1) (Xerr P AH north x₀ ψ₀ s a) CE := by
  obtain ⟨Cg, hC0, hCg⟩ := ghF_iteratedFDeriv_le
  obtain ⟨B, hB0, hB⟩ := EPcd_exp AH
  obtain ⟨K0, hK0, hK⟩ := error_universal Cg B AH.c LLconst hC0 hB0 AH.c_pos LLconst_nonneg
  refine ⟨1024 * ‖ContinuousLinearMap.mul ℝ ℝ‖ ^ 2 * K0, by positivity, fun P north x₀ ψ₀ s hi h a ↦ ?_⟩
  have := jb_err_general AH hC0 hB0 LLconst_nonneg hK0 hK (fun c d ↦ EPcd AH c d)
    (fun c d ↦ EPcd_smooth AH c d) (fun c d ↦ hB c d) (Phi1Bounds.Xlin 0) (fun c ↦ LLconst_X c 0) LLconst_G
    P north x₀ ψ₀ s hi (hCg P AH north x₀ ψ₀ s hi h) h a
  refine this.congr isOpen_ball (fun w _ ↦ ?_)
  simp only [Xerr, Phi1Bounds.Xlin_apply]

theorem jb_Mu (AH : AtiyahHitchinData) : ∃ CM : ℝ, 0 ≤ CM ∧ ∀ (P : Params) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ (i : Fin 3) (a : Fin 4),
      JB 3 (ball (0 : E4) 1) (fun w ↦ (ghκ P s)⁻¹ * (CoreCorrectionAux.muForm AH i).val (fEnd P AH north x₀ ψ₀ s w)
        ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) w (e4 a)]) (CM * ‖x₀‖) := by
  obtain ⟨CT, hCT0, hCT⟩ := jb_Tmain
  obtain ⟨CE, hCE0, hCE⟩ := jb_Terr_universal AH
  refine ⟨CT + CE, by positivity, fun P north x₀ ψ₀ s hi h i a ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1; linarith
  have h1 := (hCT P AH north x₀ ψ₀ s hi h (i + 2) (i + 1) a).add isOpen_ball (hCE P north x₀ ψ₀ s hi h (i + 2) (i + 1) a)
  have h2 := (hCT P AH north x₀ ψ₀ s hi h (i + 1) (i + 2) a).add isOpen_ball (hCE P north x₀ ψ₀ s hi h (i + 1) (i + 2) a)
  have h3 := (h1.sub isOpen_ball h2).smul_const isOpen_ball (1 / 2 : ℝ)
  refine (h3.mono le_rfl ?_).congr isOpen_ball (fun w hw ↦ ?_)
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_left hr1 hCE0]
  · rw [Mu_eq P AH north x₀ ψ₀ s hi h (by simpa using hw) i a]
    simp only [smul_eq_mul]

theorem jb_Xi (AH : AtiyahHitchinData) : ∃ CX : ℝ, 0 ≤ CX ∧ ∀ (P : Params) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ (a : Fin 4),
      JB 3 (ball (0 : E4) 1) (fun w ↦ (ghκ P s)⁻¹ * (PsiParts.xiFlat AH) (fEnd P AH north x₀ ψ₀ s w)
        ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) w (e4 a)]) (CX * ‖x₀‖) := by
  obtain ⟨CT, hCT0, hCT⟩ := jb_Xmain
  obtain ⟨CE, hCE0, hCE⟩ := jb_Xerr_universal AH
  refine ⟨CT + CE, by positivity, fun P north x₀ ψ₀ s hi h a ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1; linarith
  have h1 := (hCT P AH north x₀ ψ₀ s hi h a).add isOpen_ball (hCE P north x₀ ψ₀ s hi h a)
  refine (h1.mono le_rfl ?_).congr isOpen_ball (fun w hw ↦ ?_)
  · nlinarith [mul_le_mul_of_nonneg_left hr1 hCE0]
  · rw [Xi_eq P AH north x₀ ψ₀ s hi h (by simpa using hw) a]

end Phi1RR2
end Approx
end EinsteinSmallDiameter
