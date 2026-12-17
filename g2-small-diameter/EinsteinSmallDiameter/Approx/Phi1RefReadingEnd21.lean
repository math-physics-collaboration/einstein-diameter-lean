import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd20
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd14

/-!
# Phi1RefReadingEnd21: `phi1X_refOm_end` (reading of `m̃ φ₁` in the unwrapped end chart)
Jets of `Yend μ_i` and `Yend Ψ` on the unit ball of `ℝ⁷` (bound `C |x₀|`), then the assembly with `QS` and `m̃ g_s |x₀| ≤ (π/20) ε`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem rough_wedge12 {Y : Type} [TopologicalSpace Y] [ChartedSpace E4 Y] (α : TauCeti.RoughForm 𝓘₄ Y ℝ 1)
    (β : TauCeti.RoughForm 𝓘₄ Y ℝ 2) (y : Y) (v : Fin 3 → TangentSpace 𝓘₄ y) :
    (TauCeti.RoughForm.wedge α β) y v = α y ![v 0] * β y ![v 1, v 2] - α y ![v 1] * β y ![v 0, v 2] +
      α y ![v 2] * β y ![v 0, v 1] := by
  rw [TauCeti.RoughForm.wedge_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin (1 + 2)), (fun i : Fin 1 => v (σ (Fin.castAdd 2 i))) = ![v (σ 0)] := by
    intro σ; funext i; fin_cases i; rfl
  have h2 : ∀ σ : Equiv.Perm (Fin (1 + 2)),
      (fun j : Fin 2 => v (σ (Fin.natAdd 1 j))) = ![v (σ 1), v (σ 2)] := by
    intro σ; funext j; fin_cases j <;> rfl
  simp only [h1, h2, Units.smul_def]
  have := sum_perm3 (fun i j k => α y ![v i] * β y ![v j, v k])
  rw [this]
  have e1 : β y ![v 2, v 1] = - β y ![v 1, v 2] := Existence.alt2_swap (β y) (v 1) (v 2)
  have e2 : β y ![v 2, v 0] = - β y ![v 0, v 2] := Existence.alt2_swap (β y) (v 0) (v 2)
  have e3 : β y ![v 1, v 0] = - β y ![v 0, v 1] := Existence.alt2_swap (β y) (v 0) (v 1)
  simp only [Nat.factorial, smul_eq_mul]
  rw [e1, e2, e3]
  norm_num
  ring

theorem psi_expand (AH : AtiyahHitchinData) (κ : ℝ) (y : AH.Y) (u : Fin 3 → TangentSpace 𝓘₄ y) :
    κ⁻¹ ^ 3 * (psiY AH) y u =
      -((κ⁻¹ * (PsiParts.xiFlat AH) y ![u 0]) * (κ⁻¹ ^ 2 * (AH.W 0).val y ![u 1, u 2]) -
        (κ⁻¹ * (PsiParts.xiFlat AH) y ![u 1]) * (κ⁻¹ ^ 2 * (AH.W 0).val y ![u 0, u 2]) +
        (κ⁻¹ * (PsiParts.xiFlat AH) y ![u 2]) * (κ⁻¹ ^ 2 * (AH.W 0).val y ![u 0, u 1])) := by
  have h : (psiY AH) y u = -((TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val) y u) := rfl
  rw [h, rough_wedge12]
  ring

theorem jb_Yend_mu (AH : AtiyahHitchinData) : ∃ CMu : ℝ, 0 ≤ CMu ∧ ∀ (P : Params) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ i : Fin 3,
      JB 3 (ball (0 : E7) 1) (fun q ↦ Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH i).val q)
        (CMu * ‖x₀‖) := by
  obtain ⟨CM, hCM0, hCM⟩ := jb_Mu AH
  obtain ⟨K, hK0, hKalt⟩ := Phi1RRAux.alt_jb_of_coords 1 3
  set Bc : ℝ := (Nat.factorial 3 : ℝ) * CM * (max ‖(wProj : E7 →L[ℝ] E4)‖ 1) ^ 3 with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  refine ⟨K * Bc, by positivity, fun P north x₀ ψ₀ s hi h i ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hr0 : 0 ≤ ‖x₀‖ := norm_nonneg _
  have hwl := jb_clm_ball_gen (wProj : E7 →L[ℝ] E4)
  have hmaps : Set.MapsTo (fun p : E7 ↦ wProj p) (ball (0 : E7) 1) (ball (0 : E4) 1) := fun p hp ↦ by
    rw [mem_ball_zero_iff] at hp ⊢
    exact lt_of_le_of_lt (prc_wProj_norm_le p) hp
  have hS : ∀ a : Fin 4, JB 3 (ball (0 : E7) 1) (fun q ↦ (ghκ P s)⁻¹ * (CoreCorrectionAux.muForm AH i).val
      (fEnd P AH north x₀ ψ₀ s (wProj q)) ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 a)])
      (Bc * ‖x₀‖) := fun a ↦ by
    have h1 := hCM P north x₀ ψ₀ s hi h i a
    have := JB.comp (n := 3) isOpen_ball isOpen_ball (g := fun w ↦ (ghκ P s)⁻¹ * (CoreCorrectionAux.muForm AH i).val
      (fEnd P AH north x₀ ψ₀ s w) ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) w (e4 a)])
      (f := fun p : E7 ↦ wProj p) (d := ‖(wProj : E7 →L[ℝ] E4)‖) (C := CM * ‖x₀‖) h1.1 hwl hmaps
      (by positivity) (fun x hx j hj ↦ h1.2 j hj _ (hmaps hx))
    refine this.mono le_rfl (le_of_eq ?_)
    rw [hBc]; ring
  refine (hKalt (ball (0 : E7) 1) isOpen_ball _ (Bc * ‖x₀‖) (by positivity) (fun c ↦ ?_)).mono le_rfl
    (le_of_eq (by ring))
  have hcoord : ∀ q : E7, Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH i).val q (fun j ↦ E7.e (c j)) =
      (ghκ P s)⁻¹ * (CoreCorrectionAux.muForm AH i).val (fEnd P AH north x₀ ψ₀ s (wProj q))
        (fun j ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c j)))) := fun q ↦ by
    unfold Yend
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      smul_eq_mul, pow_one]
    rfl
  rcases wProj_e (c 0) with h0 | ⟨a, h0⟩
  · have hz : ∀ q : E7, Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH i).val q (fun j ↦ E7.e (c j)) = 0 :=
      fun q ↦ by
      rw [hcoord]
      have := ((CoreCorrectionAux.muForm AH i).val (fEnd P AH north x₀ ψ₀ s (wProj q))).map_coord_zero (m :=
        (fun j ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c j))))) (0 : Fin 1)
        (by
          show mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c 0))) = 0
          rw [h0]; exact map_zero _)
      rw [this]; simp
    have hc0 : JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ (0 : ℝ)) (Bc * ‖x₀‖) := by
      simpa using (JB.const (n := 3) (ball (0 : E7) 1) (0 : ℝ)).mono le_rfl (by simp; positivity)
    exact hc0.congr isOpen_ball (fun q _ ↦ (hz q).symm)
  · refine (hS a).congr isOpen_ball (fun q _ ↦ ?_)
    rw [hcoord]
    congr 2
    funext j
    fin_cases j
    simp [h0]

end Phi1RR2
end Approx
end EinsteinSmallDiameter
