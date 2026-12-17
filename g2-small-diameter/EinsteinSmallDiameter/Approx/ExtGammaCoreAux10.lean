import EinsteinSmallDiameter.Approx.ExtGammaCoreAux8
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux9

/-!
# X3: the difference of the readings of `μ_i` (`Y` against Taub–NUT) is small

`Yend μ_i − tn1 i` has coordinates `½(Terr − Terr)∘wProj` (`Mu_eq`, `Tmain_eq`), hence `JB 3` bound `≤ K₁ δ` on the unit ball of `ℝ⁷` once
`‖x₀‖ ≥ R₀(δ)` (`jb_Terr_small`).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace X3e

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EGM9 EndDefs

local notation "𝓘₄" => 𝓘(ℝ, E4)
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem WTN_zero_right (j : Fin 3) (z v : C2) : WTN j z v 0 = 0 := by simp [WTN, theta]

theorem WTN_zero_left (j : Fin 3) (z v : C2) : WTN j z 0 v = 0 := by simp [WTN, theta]

theorem gTN_zero_right (z v : C2) : gTN z v 0 = 0 := by simp [gTN, theta]

theorem gTN_zero_left (z v : C2) : gTN z 0 v = 0 := by simp [gTN, theta]

theorem Dv_snd (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (q : E7) (u : E7) :
    (Dv P n₀ north x₀ ψ₀ s q u).2 = _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (wProj u) := rfl

theorem tn1_coord (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (i : Fin 3) (q : E7) (c : Fin 7) :
    tn1 P n₀ north x₀ ψ₀ s i q (fun _ ↦ E7.e c) =
      (ghκ P s)⁻¹ * ((1 / 2 : ℝ) * (WTN (i + 2) (ghF P north x₀ ψ₀ s (wProj q))
          (CoreCorrectionAux.Xz (i + 1) (ghF P north x₀ ψ₀ s (wProj q)))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (wProj (E7.e c))) -
        WTN (i + 1) (ghF P north x₀ ψ₀ s (wProj q)) (CoreCorrectionAux.Xz (i + 2) (ghF P north x₀ ψ₀ s (wProj q)))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (wProj (E7.e c))))) := by
  unfold tn1
  have e : (fun _ : Fin 1 ↦ Dv P n₀ north x₀ ψ₀ s q (E7.e c)) = ![Dv P n₀ north x₀ ψ₀ s q (E7.e c)] := by
    funext j; fin_cases j; rfl
  show (ghκ P s)⁻¹ * (endMuTN i (ghF P north x₀ ψ₀ s (wProj q))) (fun _ : Fin 1 ↦ Dv P n₀ north x₀ ψ₀ s q (E7.e c)) = _
  rw [e, endMuTN_ap]
  rfl

theorem tn1_coord_zero (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (i : Fin 3) (q : E7) (c : Fin 7)
    (h0 : wProj (E7.e c) = 0) : tn1 P n₀ north x₀ ψ₀ s i q (fun _ ↦ E7.e c) = 0 := by
  rw [tn1_coord, h0, map_zero, WTN_zero_right, WTN_zero_right]
  simp

theorem d1_coord' (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) (i : Fin 3) {q : E7} (hq : q ∈ ball (0 : E7) 1) (c : Fin 7) (a : Fin 4)
    (h0 : wProj (E7.e c) = e4 a) :
    (Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH i).val q - tn1 P n₀ north x₀ ψ₀ s i q) (fun _ ↦ E7.e c) =
      (1 / 2 : ℝ) * (Terr P AH north x₀ ψ₀ s (i + 2) (i + 1) a (wProj q) -
        Terr P AH north x₀ ψ₀ s (i + 1) (i + 2) a (wProj q)) := by
  have hw : ‖wProj q‖ < 1 := (prc_wProj_norm_le q).trans_lt (by simpa using hq)
  have hY : Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH i).val q (fun _ ↦ E7.e c) =
      (ghκ P s)⁻¹ * (CoreCorrectionAux.muForm AH i).val (fEnd P AH north x₀ ψ₀ s (wProj q))
        ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 a)] := by
    unfold Yend
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      smul_eq_mul, pow_one]
    congr 2
    funext j; fin_cases j
    show (mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q)) (wProj (E7.e c)) = _
    rw [h0]
    rfl
  rw [ContinuousAlternatingMap.sub_apply, hY, tn1_coord, h0,
    Mu_eq P AH north x₀ ψ₀ s hi h hw i a]
  have t1 := Tmain_eq P AH north x₀ ψ₀ s hi h hw (i + 2) (i + 1) a
  have t2 := Tmain_eq P AH north x₀ ψ₀ s hi h hw (i + 1) (i + 2) a
  have : (ghκ P s)⁻¹ * ((1 / 2 : ℝ) * (WTN (i + 2) (ghF P north x₀ ψ₀ s (wProj q))
          (CoreCorrectionAux.Xz (i + 1) (ghF P north x₀ ψ₀ s (wProj q)))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (e4 a)) -
        WTN (i + 1) (ghF P north x₀ ψ₀ s (wProj q)) (CoreCorrectionAux.Xz (i + 2) (ghF P north x₀ ψ₀ s (wProj q)))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (e4 a)))) =
      (1 / 2 : ℝ) * (Tmain P north x₀ ψ₀ s (i + 2) (i + 1) a (wProj q) -
        Tmain P north x₀ ψ₀ s (i + 1) (i + 2) a (wProj q)) := by
    rw [← t1, ← t2]; ring
  rw [this]
  ring

theorem d1_coord_zero' (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (i : Fin 3)
    (q : E7) (c : Fin 7) (h0 : wProj (E7.e c) = 0) :
    (Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH i).val q - tn1 P n₀ north x₀ ψ₀ s i q) (fun _ ↦ E7.e c) = 0 := by
  rw [ContinuousAlternatingMap.sub_apply, tn1_coord_zero P n₀ north x₀ ψ₀ s i q c h0]
  have hY : Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH i).val q (fun _ ↦ E7.e c) = 0 := by
    unfold Yend
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      smul_eq_mul, pow_one]
    have := ((CoreCorrectionAux.muForm AH i).val (fEnd P AH north x₀ ψ₀ s (wProj q))).map_coord_zero
      (m := fun _ : Fin 1 ↦ (mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q)) (wProj (E7.e c))) (0 : Fin 1)
      (by
        show (mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q)) (wProj (E7.e c)) = 0
        rw [h0]; exact map_zero _)
    exact (congrArg (fun t ↦ (ghκ P s)⁻¹ * t) this).trans (mul_zero _)
  rw [hY]; simp

theorem d1_coordW (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) (i : Fin 3) {q : E7} (hq : q ∈ ball (0 : E7) 1) (c : Fin 1 → Fin 7) (a : Fin 4)
    (h0 : wProj (E7.e (c 0)) = e4 a) :
    (Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH i).val q - tn1 P n₀ north x₀ ψ₀ s i q) (fun j ↦ E7.e (c j)) =
      (1 / 2 : ℝ) * (Terr P AH north x₀ ψ₀ s (i + 2) (i + 1) a (wProj q) -
        Terr P AH north x₀ ψ₀ s (i + 1) (i + 2) a (wProj q)) := by
  have hcc : (fun j : Fin 1 ↦ E7.e (c j)) = fun _ ↦ E7.e (c 0) := by funext j; fin_cases j; rfl
  rw [hcc]
  exact d1_coord' P AH n₀ north x₀ ψ₀ s hi h i hq (c 0) a h0

theorem d1_coord_zeroW (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (i : Fin 3)
    (q : E7) (c : Fin 1 → Fin 7) (h0 : wProj (E7.e (c 0)) = 0) :
    (Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH i).val q - tn1 P n₀ north x₀ ψ₀ s i q) (fun j ↦ E7.e (c j)) = 0 := by
  have hcc : (fun j : Fin 1 ↦ E7.e (c j)) = fun _ ↦ E7.e (c 0) := by funext j; fin_cases j; rfl
  rw [hcc]
  exact d1_coord_zero' P AH n₀ north x₀ ψ₀ s i q (c 0) h0

theorem jb_d1_small (AH : AtiyahHitchinData) : ∃ K1 : ℝ, 0 ≤ K1 ∧ ∀ δ : ℝ, 0 < δ → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → R₀ ≤ ‖x₀‖ → ∀ i : Fin 3,
      JB 3 (ball (0 : E7) 1) (fun q ↦ Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH i).val q -
        tn1 P n₀ north x₀ ψ₀ s i q) (K1 * δ) := by
  obtain ⟨K, hK0, hKalt⟩ := Phi1RRAux.alt_jb_of_coords 1 3
  refine ⟨K * ((Nat.factorial 3 : ℝ) * (max ‖(wProj : E7 →L[ℝ] E4)‖ 1) ^ 3), by positivity, fun δ hδ ↦ ?_⟩
  obtain ⟨R₀, hR1, hR⟩ := jb_Terr_small AH δ hδ
  refine ⟨R₀, hR1, fun P n₀ north x₀ ψ₀ s hi h hr i ↦ ?_⟩
  set Bc : ℝ := (Nat.factorial 3 : ℝ) * δ * (max ‖(wProj : E7 →L[ℝ] E4)‖ 1) ^ 3 with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  have hwl := jb_clm_ball_gen (wProj : E7 →L[ℝ] E4)
  have hmaps : Set.MapsTo (fun p : E7 ↦ wProj p) (ball (0 : E7) 1) (ball (0 : E4) 1) := fun p hp ↦ by
    rw [mem_ball_zero_iff] at hp ⊢
    exact lt_of_le_of_lt (prc_wProj_norm_le p) hp
  have hS : ∀ a : Fin 4, JB 3 (ball (0 : E7) 1) (fun q ↦ (1 / 2 : ℝ) * (Terr P AH north x₀ ψ₀ s (i + 2) (i + 1) a (wProj q) -
      Terr P AH north x₀ ψ₀ s (i + 1) (i + 2) a (wProj q))) Bc := fun a ↦ by
    have h1 := ((hR P north x₀ ψ₀ s hi h hr (i + 2) (i + 1) a).sub isOpen_ball
      (hR P north x₀ ψ₀ s hi h hr (i + 1) (i + 2) a)).smul_const isOpen_ball (1 / 2 : ℝ)
    have h1' : JB 3 (ball (0 : E4) 1) (fun w ↦ (1 / 2 : ℝ) * (Terr P AH north x₀ ψ₀ s (i + 2) (i + 1) a w -
        Terr P AH north x₀ ψ₀ s (i + 1) (i + 2) a w)) δ := by
      refine (h1.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ by simp [mul_comm])
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have := JB.comp (n := 3) isOpen_ball isOpen_ball (g := fun w ↦ (1 / 2 : ℝ) * (Terr P AH north x₀ ψ₀ s (i + 2) (i + 1) a w -
        Terr P AH north x₀ ψ₀ s (i + 1) (i + 2) a w))
      (f := fun p : E7 ↦ wProj p) (d := ‖(wProj : E7 →L[ℝ] E4)‖) (C := δ) h1'.1 hwl hmaps hδ.le
      (fun x hx j hj ↦ h1'.2 j hj _ (hmaps hx))
    refine this.mono le_rfl (le_of_eq ?_)
    rw [hBc]; try ring
  refine (hKalt (ball (0 : E7) 1) isOpen_ball _ Bc hBc0 (fun c ↦ ?_)).mono le_rfl (le_of_eq (by rw [hBc]; try ring))
  rcases wProj_e (c 0) with h0 | ⟨a, h0⟩
  · have hc0 : JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ (0 : ℝ)) Bc := by
      simpa using (JB.const (n := 3) (ball (0 : E7) 1) (0 : ℝ)).mono le_rfl (by simp; exact hBc0)
    exact hc0.congr isOpen_ball (fun q _ ↦ (d1_coord_zeroW P AH n₀ north x₀ ψ₀ s i q c h0).symm)
  · exact (hS a).congr isOpen_ball (fun q hq ↦ (d1_coordW P AH n₀ north x₀ ψ₀ s hi h i hq c a h0).symm)

end X3e
end Approx
end EinsteinSmallDiameter
