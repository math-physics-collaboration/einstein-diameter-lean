import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd26

/-!
# Phi1RefReadingEnd27: matching — jets of `Yend W_j − Yend WT_j` on the unit ball of `ℝ⁷`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem Yend_coord (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ}
    (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) (q : E7) (v : Fin k → E7) :
    Yend P AH north x₀ ψ₀ s om q v = (ghκ P s)⁻¹ ^ k * om (fEnd P AH north x₀ ψ₀ s (wProj q))
      (fun i ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (v i))) := by
  unfold Yend
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    smul_eq_mul]
  rfl

theorem jb_Ydiff_of_Q (AH : AtiyahHitchinData) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2)
    (_ : IsTNTriple AH WT) (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi →
    3 * AH.R₁ ≤ ‖x₀‖ → ∀ {D : ℝ}, 0 ≤ D → (∀ (j : Fin 3) (a b : Fin 4),
      JB 3 (ball (0 : E4) 1) (Qab P AH north x₀ ψ₀ s j a b) D) → ∀ j : Fin 3,
      JB 3 (ball (0 : E7) 1) (fun q ↦ Yend P AH north x₀ ψ₀ s (AH.W j).val q - Yend P AH north x₀ ψ₀ s (WT j) q)
        (K * D) := by
  obtain ⟨Ka, hKa0, hKalt⟩ := Phi1RRAux.alt_jb_of_coords 2 3
  refine ⟨Ka * ((Nat.factorial 3 : ℝ) * (max ‖(wProj : E7 →L[ℝ] E4)‖ 1) ^ 3), by positivity,
    fun WT hWT P north x₀ ψ₀ s hi h h3 D hD0 hQ j ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hwl := jb_clm_ball_gen (wProj : E7 →L[ℝ] E4)
  have hmaps : Set.MapsTo (fun p : E7 ↦ wProj p) (ball (0 : E7) 1) (ball (0 : E4) 1) := fun p hp ↦ by
    rw [mem_ball_zero_iff] at hp ⊢
    exact lt_of_le_of_lt (prc_wProj_norm_le p) hp
  set Bc : ℝ := (Nat.factorial 3 : ℝ) * D * (max ‖(wProj : E7 →L[ℝ] E4)‖ 1) ^ 3 with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  have hQq : ∀ a b : Fin 4, JB 3 (ball (0 : E7) 1) (fun q ↦ Qab P AH north x₀ ψ₀ s j a b (wProj q)) Bc :=
    fun a b ↦ JB.comp (n := 3) isOpen_ball isOpen_ball (g := Qab P AH north x₀ ψ₀ s j a b)
      (f := fun p : E7 ↦ wProj p) (d := ‖(wProj : E7 →L[ℝ] E4)‖) (C := D) (hQ j a b).1 hwl hmaps hD0
      (fun x hx i hi ↦ (hQ j a b).2 i hi _ (hmaps hx))
  refine (hKalt (ball (0 : E7) 1) isOpen_ball _ Bc hBc0 (fun c ↦ ?_)).mono le_rfl (le_of_eq (by rw [hBc]; ring))
  have hcoord : ∀ q : E7, (Yend P AH north x₀ ψ₀ s (AH.W j).val q - Yend P AH north x₀ ψ₀ s (WT j) q)
      (fun i ↦ E7.e (c i)) =
      (ghκ P s)⁻¹ ^ 2 * (AH.W j).val (fEnd P AH north x₀ ψ₀ s (wProj q))
        (fun i ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c i)))) -
      (ghκ P s)⁻¹ ^ 2 * WT j (fEnd P AH north x₀ ψ₀ s (wProj q))
        (fun i ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c i)))) := fun q ↦ by
    rw [ContinuousAlternatingMap.sub_apply, Yend_coord, Yend_coord]
  have hzero : ∀ (i : Fin 2), wProj (E7.e (c i)) = 0 → ∀ q : E7,
      (Yend P AH north x₀ ψ₀ s (AH.W j).val q - Yend P AH north x₀ ψ₀ s (WT j) q) (fun i ↦ E7.e (c i)) = 0 :=
    fun i hi q ↦ by
    rw [hcoord]
    have hz : ∀ (A : (TangentSpace 𝓘₄ (fEnd P AH north x₀ ψ₀ s (wProj q)))[⋀^Fin 2]→L[ℝ] ℝ),
        A (fun i ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c i)))) = 0 := fun A ↦ by
      have := A.map_coord_zero (m := (fun i ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c i)))))
        i (by
          show mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c i))) = 0
          rw [hi]; exact map_zero _)
      exact this
    rw [hz ((AH.W j).val _), hz (WT j _)]; simp
  have hc0 : JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ (0 : ℝ)) Bc := by
    simpa using (JB.const (n := 3) (ball (0 : E7) 1) (0 : ℝ)).mono le_rfl (by simpa using hBc0)
  rcases wProj_e (c 0) with h0 | ⟨a, h0⟩
  · exact hc0.congr isOpen_ball (fun q _ ↦ (hzero 0 h0 q).symm)
  rcases wProj_e (c 1) with h1 | ⟨b, h1⟩
  · exact hc0.congr isOpen_ball (fun q _ ↦ (hzero 1 h1 q).symm)
  refine (hQq a b).congr isOpen_ball (fun q hq ↦ ?_)
  rw [hcoord]
  have hq1 : ‖wProj q‖ < 1 := lt_of_le_of_lt (prc_wProj_norm_le q) (by simpa using hq)
  have hu : (fun i : Fin 2 ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c i)))) =
      ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 a),
        mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 b)] := by
    funext i
    fin_cases i
    · simp [h0]
    · simp [h1]
  rw [hu]
  have h2R : 2 * AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s (wProj q)) := by
    have := (ghF_sqNorm_bounds P AH north x₀ ψ₀ s hi h hq1.le).1
    linarith
  have hS := Sab_eq P AH north x₀ ψ₀ s hi h hq1 j a b
  have hT := YendWT_eq P AH north x₀ ψ₀ s hi h WT hWT hq1 h2R j a b
  have hS' : (ghκ P s)⁻¹ ^ 2 * (AH.W j).val (fEnd P AH north x₀ ψ₀ s (wProj q))
      ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 a),
        mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 b)] =
      Mainab P north x₀ ψ₀ s j a b (wProj q) + Qab P AH north x₀ ψ₀ s j a b (wProj q) := hS
  rw [hS', hT]
  ring

end Phi1RR2
end Approx
end EinsteinSmallDiameter
