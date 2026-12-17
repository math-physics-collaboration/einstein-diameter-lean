import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd21

/-!
# Phi1RefReadingEnd22: jets of `Yend Ψ`, and the statement `phi1X_refOm_end`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem jb_Yend_psi (AH : AtiyahHitchinData) : ∃ CPs : ℝ, 0 ≤ CPs ∧ ∀ (P : Params) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi →
      JB 3 (ball (0 : E7) 1) (fun q ↦ Yend P AH north x₀ ψ₀ s (psiY AH) q) (CPs * ‖x₀‖) := by
  obtain ⟨CX, hCX0, hCX⟩ := jb_Xi AH
  obtain ⟨CS, hCS0, hCS⟩ := jb_Sab AH
  obtain ⟨K, hK0, hKalt⟩ := Phi1RRAux.alt_jb_of_coords 3 3
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  set Bp : ℝ := 3 * (BM * 2 ^ 3 * CX * CS) with hBp
  have hBp0 : 0 ≤ Bp := by positivity
  set Bc : ℝ := (Nat.factorial 3 : ℝ) * Bp * (max ‖(wProj : E7 →L[ℝ] E4)‖ 1) ^ 3 with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  refine ⟨K * Bc, by positivity, fun P north x₀ ψ₀ s hi h ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hr0 : 0 ≤ ‖x₀‖ := norm_nonneg _
  have hwl := jb_clm_ball_gen (wProj : E7 →L[ℝ] E4)
  have hmaps : Set.MapsTo (fun p : E7 ↦ wProj p) (ball (0 : E7) 1) (ball (0 : E4) 1) := fun p hp ↦ by
    rw [mem_ball_zero_iff] at hp ⊢
    exact lt_of_le_of_lt (prc_wProj_norm_le p) hp
  set Xi : Fin 4 → E4 → ℝ := fun a w ↦ (ghκ P s)⁻¹ * (PsiParts.xiFlat AH) (fEnd P AH north x₀ ψ₀ s w)
    ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) w (e4 a)] with hXi
  set S : Fin 4 → Fin 4 → E4 → ℝ := fun a b w ↦ (ghκ P s)⁻¹ ^ 2 * (AH.W 0).val (fEnd P AH north x₀ ψ₀ s w)
    ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) w (e4 a), mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) w (e4 b)] with hS
  have hXiJ : ∀ a, JB 3 (ball (0 : E4) 1) (Xi a) (CX * ‖x₀‖) := fun a ↦ hCX P north x₀ ψ₀ s hi h a
  have hSJ : ∀ a b, JB 3 (ball (0 : E4) 1) (S a b) CS := fun a b ↦ hCS P north x₀ ψ₀ s hi h 0 a b
  have hPsi : ∀ a b c : Fin 4, JB 3 (ball (0 : E4) 1)
      (fun w ↦ -((Xi a w * S b c w) - (Xi b w * S a c w) + (Xi c w * S a b w))) (Bp * ‖x₀‖) := fun a b c ↦ by
    have p1 := jb_mul' (by positivity) hCS0 (hXiJ a) (hSJ b c)
    have p2 := jb_mul' (by positivity) hCS0 (hXiJ b) (hSJ a c)
    have p3 := jb_mul' (by positivity) hCS0 (hXiJ c) (hSJ a b)
    have p4 := ((p1.sub isOpen_ball p2).add isOpen_ball p3).smul_const isOpen_ball (-1 : ℝ)
    refine (p4.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ ?_)
    · simp only [abs_neg, abs_one, one_mul, hBp]
      apply le_of_eq; ring
    · simp
  have hPsiq : ∀ a b c : Fin 4, JB 3 (ball (0 : E7) 1)
      (fun q ↦ -((Xi a (wProj q) * S b c (wProj q)) - (Xi b (wProj q) * S a c (wProj q)) +
        (Xi c (wProj q) * S a b (wProj q)))) (Bc * ‖x₀‖) := fun a b c ↦ by
    have h1 := hPsi a b c
    have := JB.comp (n := 3) isOpen_ball isOpen_ball (g := fun w ↦ -((Xi a w * S b c w) - (Xi b w * S a c w) +
      (Xi c w * S a b w))) (f := fun p : E7 ↦ wProj p) (d := ‖(wProj : E7 →L[ℝ] E4)‖) (C := Bp * ‖x₀‖)
      h1.1 hwl hmaps (by positivity) (fun x hx j hj ↦ h1.2 j hj _ (hmaps hx))
    refine this.mono le_rfl (le_of_eq ?_)
    rw [hBc]; ring
  refine (hKalt (ball (0 : E7) 1) isOpen_ball _ (Bc * ‖x₀‖) (by positivity) (fun c ↦ ?_)).mono le_rfl
    (le_of_eq (by ring))
  have hcoord : ∀ q : E7, Yend P AH north x₀ ψ₀ s (psiY AH) q (fun j ↦ E7.e (c j)) =
      (ghκ P s)⁻¹ ^ 3 * (psiY AH) (fEnd P AH north x₀ ψ₀ s (wProj q))
        (fun j ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c j)))) := fun q ↦ by
    unfold Yend
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      smul_eq_mul]
    rfl
  have hzero : ∀ (j : Fin 3), wProj (E7.e (c j)) = 0 → ∀ q : E7,
      Yend P AH north x₀ ψ₀ s (psiY AH) q (fun j ↦ E7.e (c j)) = 0 := fun j hj q ↦ by
    rw [hcoord]
    have := ((psiY AH) (fEnd P AH north x₀ ψ₀ s (wProj q))).map_coord_zero (m :=
      (fun j ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c j))))) j
      (by
        show mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c j))) = 0
        rw [hj]; exact map_zero _)
    rw [this]; simp
  have hc0 : JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ (0 : ℝ)) (Bc * ‖x₀‖) := by
    simpa using (JB.const (n := 3) (ball (0 : E7) 1) (0 : ℝ)).mono le_rfl (by simp; positivity)
  rcases wProj_e (c 0) with h0 | ⟨a, h0⟩
  · exact hc0.congr isOpen_ball (fun q _ ↦ (hzero 0 h0 q).symm)
  rcases wProj_e (c 1) with h1 | ⟨b, h1⟩
  · exact hc0.congr isOpen_ball (fun q _ ↦ (hzero 1 h1 q).symm)
  rcases wProj_e (c 2) with h2 | ⟨d, h2⟩
  · exact hc0.congr isOpen_ball (fun q _ ↦ (hzero 2 h2 q).symm)
  refine (hPsiq a b d).congr isOpen_ball (fun q _ ↦ ?_)
  rw [hcoord]
  have hu : (fun j : Fin 3 ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c j)))) =
      ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 a),
        mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 b),
        mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 d)] := by
    funext j
    fin_cases j
    · simp [h0]
    · simp [h1]
    · simp [h2]
  rw [hu, psi_expand AH (ghκ P s) _ ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 a),
    mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 b),
    mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 d)]]
  simp only [hXi, hS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

end Phi1RR2
end Approx
end EinsteinSmallDiameter
