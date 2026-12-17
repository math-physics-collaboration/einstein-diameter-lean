import EinsteinSmallDiameter.Approx.AtlasEndRawAux12
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW4E11

/-!
# AtlasModelsCoreReadingCrudeAuxW4E12: copy of the `GHPtG`-dependent part of `AtlasEndRawAux12` for the centres
`GHPtW4` (lower radius `R₁ + 1`, scale `s ≤ g_s|x₀|/(8(R₁+2))`); declarations renamed `…G` → `…W4`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate

open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter

namespace Approx

namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem ghκ_leW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) : ghκ P s ≤ ‖x₀‖ / 8 := by
  have hg := P.gs_pos
  have := h.2.2.1
  unfold ghκ
  rw [div_le_iff₀ (by positivity)]
  nlinarith


set_option synthInstance.maxHeartbeats 400000 in
theorem jb_Qab_universalW4 (AH : AtiyahHitchinData) : ∃ CQ : ℝ, 0 ≤ CQ ∧ ∀ (P : Params) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtW4 P AH north x₀ s hi → ∀ (j : Fin 3) (a b : Fin 4),
      JB 3 (ball (0 : E4) 1) (QabG P AH north x₀ ψ₀ s j a b) CQ := by
  obtain ⟨Cg, hC0, hCg⟩ := ghF_iteratedFDeriv_leW4
  obtain ⟨B, hB0, hB⟩ := Ejcd_expG AH
  set Lm : Fin 4 → Fin 4 → ℝ := fun c a ↦
    ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4G a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ with hLm
  set LL : ℝ := ∑ c : Fin 4, ∑ a : Fin 4, Lm c a with hLL
  have hLm0 : ∀ c a, 0 ≤ Lm c a := fun c a ↦ by rw [hLm]; exact ContinuousLinearMap.opNorm_nonneg _
  have hLL0 : 0 ≤ LL := Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun a _ ↦ hLm0 c a
  have hLmle : ∀ c a, Lm c a ≤ LL := fun c a ↦ by
    have h1 : Lm c a ≤ ∑ a', Lm c a' :=
      Finset.single_le_sum (f := fun a' ↦ Lm c a') (fun a' _ ↦ hLm0 c a') (Finset.mem_univ a)
    have h2 : ∑ a', Lm c a' ≤ ∑ c', ∑ a', Lm c' a' :=
      Finset.single_le_sum (f := fun c' ↦ ∑ a', Lm c' a') (fun c' _ ↦ Finset.sum_nonneg fun a' _ ↦ hLm0 c' a')
        (Finset.mem_univ c)
    linarith
  obtain ⟨K0, hK0, hK⟩ := error_universalG Cg B AH.c LL hC0 hB0 AH.c_pos hLL0
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  refine ⟨1024 * BM ^ 2 * K0, by positivity, fun P north x₀ ψ₀ s hi h j a b ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1.1; linarith
  have hκ := ghκ_posG P h.1
  have hCg' := hCg P AH north x₀ ψ₀ s hi h
  have hKK := hK ‖x₀‖ (ghκ P s) hr1 hκ (ghκ_leW4 P AH north x₀ s hi h)
  set ρ := ‖x₀‖ ^ (1 / 2 : ℝ) with hρ
  set M := (max 1 (ghκ P s)) ^ 3 with hM
  set cE := (Nat.factorial 3 : ℝ) * (B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖))) * (max (Cg * M * ρ) 1) ^ 3 with hcE
  set G := LL * Cg * M * ρ with hG
  have hρ0 : 0 ≤ ρ := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hcE0 : 0 ≤ cE := by positivity
  have hG0 : 0 ≤ G := by positivity
  have hterm : ∀ c d : Fin 4, JB 3 (ball (0 : E4) 1)
      (fun w ↦ EjcdG AH j c d (ghF P north x₀ ψ₀ s w) * GcaG P north x₀ ψ₀ s c a w * GcaG P north x₀ ψ₀ s d b w)
      (BM * 2 ^ 3 * (BM * 2 ^ 3 * cE * G) * G) := by
    intro c d
    have hE := jb_Ejcd_compW4 P AH north x₀ ψ₀ s hi h hCg' hC0 hB0 hB j c d
    have hGl : ∀ c a, Lm c a * Cg * M * ρ ≤ G := fun c a ↦ by
      have := hLmle c a
      calc Lm c a * Cg * M * ρ ≤ LL * Cg * M * ρ := by gcongr
        _ = G := rfl
    have hG1 := (jb_GcaW4 P AH north x₀ ψ₀ s hi h hCg' hC0 c a).mono le_rfl (hGl c a)
    have hG2 := (jb_GcaW4 P AH north x₀ ψ₀ s hi h hCg' hC0 d b).mono le_rfl (hGl d b)
    have p1 := JB.bilin (n := 3) isOpen_ball hcE0 hG0 (ContinuousLinearMap.mul ℝ ℝ) hE hG1
    have p2 := JB.bilin (n := 3) isOpen_ball (by positivity) hG0 (ContinuousLinearMap.mul ℝ ℝ) p1 hG2
    refine p2.congr isOpen_ball (fun w _ ↦ ?_)
    simp only [ContinuousLinearMap.mul_apply']
  have hsum := jb_finset_sumG isOpen_ball (Finset.univ : Finset (Fin 4))
    (fun c w ↦ ∑ d : Fin 4, EjcdG AH j c d (ghF P north x₀ ψ₀ s w) * GcaG P north x₀ ψ₀ s c a w *
      GcaG P north x₀ ψ₀ s d b w) (fun _ ↦ ∑ _d : Fin 4, BM * 2 ^ 3 * (BM * 2 ^ 3 * cE * G) * G)
    (fun c _ ↦ jb_finset_sumG isOpen_ball (Finset.univ : Finset (Fin 4)) _ (fun _ ↦ BM * 2 ^ 3 * (BM * 2 ^ 3 * cE * G) * G)
      (fun d _ ↦ hterm c d))
  refine (hsum.mono le_rfl ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  have : cE * G ^ 2 ≤ K0 := hKK
  nlinarith [mul_nonneg (mul_nonneg hBM0 hBM0) (sub_nonneg.2 this)]


end Phi1RR2

end Approx

end EinsteinSmallDiameter
