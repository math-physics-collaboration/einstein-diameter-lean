import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# JC2a/JC2c helper: Faà di Bruno bound for a composition with a scale `L`

If `‖D^i g‖ ≤ C L^{−i}` at `Θ x` and `‖D^iΘ‖ ≤ K L^{1−i}` at `x` (`1 ≤ i ≤ n`, `K ≥ 1`), then
`‖D^n(g ∘ Θ)(x)‖ ≤ n! C K^n L^{−n}`. (Rescale: `g̃ = g(L ·)`, `Θ̃ = Θ/L`, then `norm_iteratedFDerivWithin_comp_le`.)
Used by the assembly of `otherCoef_jets` (and `hRegChart_jets` for the other families) from the jets of `Θ̂` and of `PhiAB`.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux2a

theorem comp_scaled_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (n : ℕ) (L C K : ℝ) (hL : 0 < L) (hK : 1 ≤ K)
    (g : F → ℝ) (Θ : E → F) (s : Set E) (t : Set F) (x : E) (hs : IsOpen s) (ht : IsOpen t)
    (hg : ContDiffOn ℝ n g t) (hΘ : ContDiffOn ℝ n Θ s) (hst : Set.MapsTo Θ s t) (hx : x ∈ s)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (Θ x)‖ ≤ C * L ^ (-(i : ℤ)))
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i Θ x‖ ≤ K * L ^ (1 - (i : ℤ))) :
    ‖iteratedFDeriv ℝ n (g ∘ Θ) x‖ ≤ n.factorial * C * K ^ n * L ^ (-(n : ℤ)) := by
  set e : F →L[ℝ] F := L • ContinuousLinearMap.id ℝ F with he
  have he_apply : ∀ y, e y = L • y := fun y => by simp [he]
  have he_norm : ‖e‖ ≤ L := by
    refine ContinuousLinearMap.opNorm_le_bound _ hL.le fun y => ?_
    rw [he_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
  have ht' : IsOpen (e ⁻¹' t) := ht.preimage e.continuous
  set g' : F → ℝ := g ∘ e with hg'
  set f' : E → F := fun y => L⁻¹ • Θ y with hf'
  have hL0 : L ≠ 0 := hL.ne'
  have h1 : g' ∘ f' = g ∘ Θ := by
    funext y
    simp [hg', hf', he_apply, smul_smul, hL0]
  have hmaps : Set.MapsTo f' s (e ⁻¹' t) := fun y hy => by
    show e (f' y) ∈ t
    have : e (f' y) = Θ y := by simp [hf', he_apply, smul_smul, hL0]
    rw [this]; exact hst hy
  have hxt : e (f' x) ∈ t := hmaps hx
  have hefx : e (f' x) = Θ x := by simp [hf', he_apply, smul_smul, hL0]
  have hg'c : ContDiffOn ℝ n g' (e ⁻¹' t) := hg.comp_continuousLinearMap e
  have hf'c : ContDiffOn ℝ n f' s := hΘ.const_smul L⁻¹
  have hC0 : 0 ≤ C := by
    have := hC 0 (Nat.zero_le _)
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hC' : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i g' (e ⁻¹' t) (f' x)‖ ≤ C := by
    intro i hi
    have := e.iteratedFDerivWithin_comp_right hg ht.uniqueDiffOn ht'.uniqueDiffOn hxt (by exact_mod_cast hi)
    rw [hg', this]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [hefx, (iteratedFDerivWithin_of_isOpen i ht) (hst hx), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 := hC i hi
    have h2 : ‖e‖ ^ i ≤ L ^ i := pow_le_pow_left₀ (norm_nonneg _) he_norm i
    calc ‖iteratedFDeriv ℝ i g (Θ x)‖ * ‖e‖ ^ i ≤ (C * L ^ (-(i : ℤ))) * L ^ i :=
          mul_le_mul h1 h2 (by positivity) (mul_nonneg hC0 (zpow_nonneg hL.le _))
      _ = C := by
          rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hL0]; simp
  have hD' : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i f' s x‖ ≤ (K / L) ^ i := by
    intro i hi1 hin
    have hΘx : ContDiffWithinAt ℝ i Θ s x := (hΘ.of_le (by exact_mod_cast hin)) x hx
    have := iteratedFDerivWithin_const_smul_apply (a := L⁻¹) hΘx hs.uniqueDiffOn hx
    have e1 : iteratedFDerivWithin ℝ i f' s x = L⁻¹ • iteratedFDerivWithin ℝ i Θ s x := this
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL), (iteratedFDerivWithin_of_isOpen i hs) hx]
    have h1 := hD i hi1 hin
    calc L⁻¹ * ‖iteratedFDeriv ℝ i Θ x‖ ≤ L⁻¹ * (K * L ^ (1 - (i : ℤ))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hL.le)
      _ = K * L ^ (-(i : ℤ)) := by
          rw [show (1 - (i : ℤ)) = 1 + (-(i : ℤ)) from by ring, zpow_add₀ hL0, zpow_one]; field_simp
      _ ≤ K ^ i * L ^ (-(i : ℤ)) := by
          have : K ≤ K ^ i := le_self_pow₀ hK (by omega)
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (K / L) ^ i := by
          rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have key := norm_iteratedFDerivWithin_comp_le (n := n) (N := (n : ℕ∞ω)) hg'c hf'c le_rfl
    ht'.uniqueDiffOn hs.uniqueDiffOn hmaps hx hC' hD'
  rw [h1, (iteratedFDerivWithin_of_isOpen n hs) hx] at key
  refine key.trans ?_
  rw [div_pow, div_eq_mul_inv, ← zpow_natCast L n, ← zpow_neg]
  have := mul_nonneg (Nat.cast_nonneg n.factorial) hC0
  nlinarith [this]

end CoefAux2a
end GaugeExtX
end Approx
end EinsteinSmallDiameter
