import EinsteinSmallDiameter.Approx.AtlasEndRawAux12

/-!
# Phi1RefReadingEnd12: `phiProdX_refPhi_end` (reading of `φ_prod` in the unwrapped end chart)
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem jb_SabG (AH : AtiyahHitchinData) : ∃ CS : ℝ, 0 ≤ CS ∧ ∀ (P : Params) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ (j : Fin 3) (a b : Fin 4),
      JB 3 (ball (0 : E4) 1) (fun w ↦ (ghκ P s)⁻¹ ^ 2 * (AH.W j).val (fEndG P AH north x₀ ψ₀ s w)
        ![mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w (e4G a), mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w (e4G b)]) CS := by
  obtain ⟨CM, hCM0, hCM⟩ := jb_MainabG
  obtain ⟨CQ, hCQ0, hCQ⟩ := jb_Qab_universalG AH
  refine ⟨CM + CQ, by positivity, fun P north x₀ ψ₀ s hi h j a b ↦ ?_⟩
  have h1 := (hCM P AH north x₀ ψ₀ s hi h j a b).add isOpen_ball (hCQ P north x₀ ψ₀ s hi h j a b)
  refine h1.congr isOpen_ball (fun w hw ↦ ?_)
  exact (Sab_eqG P AH north x₀ ψ₀ s hi h (by simpa using hw) j a b).symm

theorem wProj_eG (c : Fin 7) : wProj (E7.e c) = 0 ∨ ∃ a : Fin 4, wProj (E7.e c) = e4G a := by
  have e0' : ∀ v, (wProj v).ofLp 0 = E7.coord 0 v := fun v ↦ rfl
  have e1' : ∀ v, (wProj v).ofLp 1 = E7.coord 4 v := fun v ↦ rfl
  have e2' : ∀ v, (wProj v).ofLp 2 = E7.coord 5 v := fun v ↦ rfl
  have e3' : ∀ v, (wProj v).ofLp 3 = E7.coord 6 v := fun v ↦ rfl
  fin_cases c
  · right; refine ⟨0, PiLp.ext (p := 2) fun i ↦ ?_⟩
    fin_cases i <;> simp [e0', e1', e2', e3', e4G, PiLp.single_apply]
  · left; refine PiLp.ext (p := 2) fun i ↦ ?_
    fin_cases i <;> simp [e0', e1', e2', e3'] <;> rfl
  · left; refine PiLp.ext (p := 2) fun i ↦ ?_
    fin_cases i <;> simp [e0', e1', e2', e3'] <;> rfl
  · left; refine PiLp.ext (p := 2) fun i ↦ ?_
    fin_cases i <;> simp [e0', e1', e2', e3'] <;> rfl
  · right; refine ⟨1, PiLp.ext (p := 2) fun i ↦ ?_⟩
    fin_cases i <;> simp [e0', e1', e2', e3', e4G, PiLp.single_apply]
  · right; refine ⟨2, PiLp.ext (p := 2) fun i ↦ ?_⟩
    fin_cases i <;> simp [e0', e1', e2', e3', e4G, PiLp.single_apply]
  · right; refine ⟨3, PiLp.ext (p := 2) fun i ↦ ?_⟩
    fin_cases i <;> simp [e0', e1', e2', e3', e4G, PiLp.single_apply]

theorem jb_Yend_WG (AH : AtiyahHitchinData) : ∃ CY : ℝ, 0 ≤ CY ∧ ∀ (P : Params) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ j : Fin 3,
      JB 3 (ball (0 : E7) 1) (fun q ↦ YendG P AH north x₀ ψ₀ s (AH.W j).val q) CY := by
  obtain ⟨CS, hCS0, hCS⟩ := jb_SabG AH
  obtain ⟨K, hK0, hKalt⟩ := Phi1RRAux.alt_jb_of_coords 2 3
  set Bc : ℝ := (Nat.factorial 3 : ℝ) * CS * (max ‖(wProj : E7 →L[ℝ] E4)‖ 1) ^ 3 with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  refine ⟨K * Bc, by positivity, fun P north x₀ ψ₀ s hi h j ↦ ?_⟩
  have hκ := (ghκ_posG P h.1).ne'
  have hwl := jb_clm_ball_gen (wProj : E7 →L[ℝ] E4)
  have hmaps : Set.MapsTo (fun p : E7 ↦ wProj p) (ball (0 : E7) 1) (ball (0 : E4) 1) := fun p hp ↦ by
    rw [mem_ball_zero_iff] at hp ⊢
    exact lt_of_le_of_lt (prc_wProj_norm_le p) hp
  have hS : ∀ a b : Fin 4, JB 3 (ball (0 : E7) 1) (fun q ↦ (ghκ P s)⁻¹ ^ 2 * (AH.W j).val (fEndG P AH north x₀ ψ₀ s (wProj q))
        ![mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj q) (e4G a),
          mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj q) (e4G b)]) Bc := fun a b ↦ by
    have h1 := hCS P north x₀ ψ₀ s hi h j a b
    exact JB.comp (n := 3) isOpen_ball isOpen_ball (g := fun w ↦ (ghκ P s)⁻¹ ^ 2 * (AH.W j).val
      (fEndG P AH north x₀ ψ₀ s w) ![mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w (e4G a),
        mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w (e4G b)]) (f := fun p : E7 ↦ wProj p) (d := ‖(wProj : E7 →L[ℝ] E4)‖)
      (C := CS) h1.1 hwl hmaps hCS0 (fun x hx i hi ↦ h1.2 i hi _ (hmaps hx))
  refine hKalt (ball (0 : E7) 1) isOpen_ball _ Bc hBc0 (fun c ↦ ?_)
  have hcoord : ∀ q : E7, YendG P AH north x₀ ψ₀ s (AH.W j).val q (fun i ↦ E7.e (c i)) =
      (ghκ P s)⁻¹ ^ 2 * (AH.W j).val (fEndG P AH north x₀ ψ₀ s (wProj q))
        (fun i ↦ mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c i)))) := fun q ↦ by
    unfold YendG
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      smul_eq_mul]
    rfl
  have hzero : ∀ (i : Fin 2), wProj (E7.e (c i)) = 0 → ∀ q : E7,
      YendG P AH north x₀ ψ₀ s (AH.W j).val q (fun i ↦ E7.e (c i)) = 0 := fun i hi q ↦ by
    rw [hcoord]
    have := ((AH.W j).val (fEndG P AH north x₀ ψ₀ s (wProj q))).map_coord_zero (m :=
      (fun i ↦ mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c i))))) i
      (by
        show mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c i))) = 0
        rw [hi]; exact map_zero _)
    rw [this]; simp
  have hc0 : JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ (0 : ℝ)) (K * 0 + Bc) := by
    simpa using (JB.const (n := 3) (ball (0 : E7) 1) (0 : ℝ)).mono le_rfl (by simpa using hBc0)
  rcases wProj_eG (c 0) with h0 | ⟨a, h0⟩ <;> rcases wProj_eG (c 1) with h1 | ⟨b, h1⟩
  · exact hc0.congr isOpen_ball (fun q _ ↦ (hzero 0 h0 q).symm) |>.mono le_rfl (by simp)
  · exact hc0.congr isOpen_ball (fun q _ ↦ (hzero 0 h0 q).symm) |>.mono le_rfl (by simp)
  · exact hc0.congr isOpen_ball (fun q _ ↦ (hzero 1 h1 q).symm) |>.mono le_rfl (by simp)
  · refine (hS a b).congr isOpen_ball (fun q _ ↦ ?_)
    rw [hcoord]
    congr 2
    funext i
    fin_cases i
    · simp [h0]
    · simp [h1]

end Phi1RR2
end Approx
end EinsteinSmallDiameter
