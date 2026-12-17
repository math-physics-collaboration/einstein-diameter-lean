import EinsteinSmallDiameter.Approx.AtlasEndRawAux10

/-!
# Phi1RefReadingEnd10: jets of the exponentially small part `Q_{jab}`
`Q = ∑_{cd} (E_{jcd}∘ghF) G_{ca} G_{db}`; `E∘ghF` has jets `≲ e^{−7c|x₀|/8} poly(|x₀|)`, `G_{ca}` has jets `≲ poly(|x₀|)`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem jb_finset_sumG {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ι : Type*} {n : ℕ} {s : Set D} (hs : IsOpen s) (S : Finset ι) (f : ι → D → V) (c : ι → ℝ)
    (h : ∀ i ∈ S, JB n s (f i) (c i)) : JB n s (fun x ↦ ∑ i ∈ S, f i x) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (JB.const (n := n) s (0 : V))
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact JB.add hs (h i (Finset.mem_insert_self _ _)) (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem jb_Ejcd_compG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {Cg B : ℝ}
    (hCg : ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ Cg * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ)) (hC0 : 0 ≤ Cg)
    (hB0 : 0 ≤ B) (hB : ∀ (j : Fin 3) (c d : Fin 4), ∀ k ≤ 3, ∀ z : C2,
      AH.R₁ < sqNorm z → ‖iteratedFDeriv ℝ k (EjcdG AH j c d) z‖ ≤ B * Real.exp (-AH.c * sqNorm z))
    (j : Fin 3) (c d : Fin 4) :
    JB 3 (ball (0 : E4) 1) (fun w ↦ EjcdG AH j c d (ghF P north x₀ ψ₀ s w))
      ((Nat.factorial 3 : ℝ) * (B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖))) *
        (max (Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) 1) ^ 3) := by
  have hR := AH.two_lt_R₁
  have hr := h.2.1
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  have hmaps : Set.MapsTo (ghF P north x₀ ψ₀ s) (ball (0 : E4) 1) {z : C2 | AH.R₁ < sqNorm z} := by
    intro w hw
    have := (ghF_sqNorm_boundsG P AH north x₀ ψ₀ s hi h (by simpa using (mem_ball_zero_iff.1 hw).le)).1
    exact (by linarith : AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s w))
  have hexp : ∀ w ∈ ball (0 : E4) 1, ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (EjcdG AH j c d) (ghF P north x₀ ψ₀ s w)‖ ≤ B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖)) := by
    intro w hw k hk
    have hw1 : ‖w‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hw).le
    have ht := (ghF_sqNorm_boundsG P AH north x₀ ψ₀ s hi h hw1).1
    refine (hB j c d k hk _ (hmaps hw)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hB0
    apply Real.exp_le_exp.2
    have := AH.c_pos
    nlinarith
  exact JB.comp (n := 3) isOpen_ball hopen (Ejcd_smoothG AH j c d) (jb_ghFG P AH north x₀ ψ₀ s hi h hCg hC0) hmaps
    (mul_nonneg hB0 (Real.exp_pos _).le) hexp

theorem rpow_half_leG (r : ℝ) (hr : 1 ≤ r) : r ^ (1 / 2 : ℝ) ≤ r := by
  calc r ^ (1 / 2 : ℝ) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    _ = r := Real.rpow_one r

/-- the universal bound of the product of the three polynomial/exponential factors. -/
theorem error_universalG (Cg B cc LL : ℝ) (hC0 : 0 ≤ Cg) (hB0 : 0 ≤ B) (hcc : 0 < cc) (hLL : 0 ≤ LL) :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ r κ : ℝ, 1 ≤ r → 0 < κ → κ ≤ r / 8 →
      (Nat.factorial 3 : ℝ) * (B * Real.exp (-cc * (7 / 8 * r))) *
        (max (Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) 1) ^ 3 *
        (LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) ^ 2 ≤ K0 := by
  obtain ⟨M, hM0, hM⟩ := exists_poly_expG (cc * (7 / 8)) (by positivity) 20
  refine ⟨6 * B * (Cg + 1) ^ 3 * (LL * Cg) ^ 2 * M, by positivity, fun r κ hr hκ hκr ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have hmax : max 1 κ ≤ r := max_le hr (by linarith)
  have hmax1 : 1 ≤ max 1 κ := le_max_left _ _
  have hρ := rpow_half_leG r hr
  have hρ0 : 0 ≤ r ^ (1 / 2 : ℝ) := by positivity
  have hM3 : (max 1 κ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by linarith) hmax 3
  have hd : Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ) ≤ Cg * r ^ 4 := by
    calc Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ) ≤ Cg * r ^ 3 * r := by gcongr
      _ = Cg * r ^ 4 := by ring
  have hmx : max (Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) 1 ≤ (Cg + 1) * r ^ 4 := by
    refine max_le (hd.trans (by nlinarith [pow_pos hr0 4])) ?_
    have : 1 ≤ r ^ 4 := one_le_pow₀ hr
    nlinarith
  have hmx0 : 0 ≤ max (Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) 1 := (zero_le_one).trans (le_max_right _ _)
  have h1 : (max (Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) 1) ^ 3 ≤ ((Cg + 1) * r ^ 4) ^ 3 :=
    pow_le_pow_left₀ hmx0 hmx 3
  have hG : LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ) ≤ LL * Cg * r ^ 4 := by
    calc LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ) ≤ LL * Cg * r ^ 3 * r := by gcongr
      _ = LL * Cg * r ^ 4 := by ring
  have hG0 : 0 ≤ LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ) := by positivity
  have h2 : (LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) ^ 2 ≤ (LL * Cg * r ^ 4) ^ 2 := pow_le_pow_left₀ hG0 hG 2
  have hE : 0 ≤ Real.exp (-cc * (7 / 8 * r)) := (Real.exp_pos _).le
  have hMr := hM r hr0.le
  have e1 : Real.exp (-(cc * (7 / 8)) * r) = Real.exp (-cc * (7 / 8 * r)) := by congr 1; ring
  rw [e1] at hMr
  calc (Nat.factorial 3 : ℝ) * (B * Real.exp (-cc * (7 / 8 * r))) *
        (max (Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) 1) ^ 3 * (LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) ^ 2
      ≤ (Nat.factorial 3 : ℝ) * (B * Real.exp (-cc * (7 / 8 * r))) * (((Cg + 1) * r ^ 4) ^ 3) *
        ((LL * Cg * r ^ 4) ^ 2) := by gcongr
    _ = 6 * B * (Cg + 1) ^ 3 * (LL * Cg) ^ 2 * (r ^ 20 * Real.exp (-cc * (7 / 8 * r))) := by
        simp [Nat.factorial]; ring
    _ ≤ 6 * B * (Cg + 1) ^ 3 * (LL * Cg) ^ 2 * M := by gcongr

end Phi1RR2
end Approx
end EinsteinSmallDiameter
