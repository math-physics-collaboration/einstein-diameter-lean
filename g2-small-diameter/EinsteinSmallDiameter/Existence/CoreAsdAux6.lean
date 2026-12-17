import EinsteinSmallDiameter.Existence.CoreAsdAux3
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NumberOperator

/-!
# Second derivatives of a closed anti-self-dual 2-form

Pure finite-sum algebra (`trace_of_asd_cyc`, `rough_alg`) and the passage from pointwise frame
relations to second covariant derivatives (`deriv2_rel`, `closed_cyc`, `ricci_entries`).
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Filter CovariantDerivative
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace AsdAux
open Construction Form4

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The rough Laplacian of a closed, co-closed form is a curvature term. -/
theorem rough_alg2 (N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (n : Fin 4 → Fin 4 → ℝ)
    (hN1 : ∀ p c a b, N p c a b = -N p c b a)
    (htr : ∀ p b, ∑ c, N p c c b = 0)
    (hN3 : ∀ p c a b, N p c a b + N p a b c + N p b c a = 0)
    (hR : ∀ c a b d, N c a b d - N a c b d =
      -(∑ e, Rm c a b e * n e d + ∑ e, Rm c a d e * n b e))
    {B m : ℝ} (hRm : ∀ u v w z, |Rm u v w z| ≤ B) (hn : ∀ a b, |n a b| ≤ m) (a b : Fin 4) :
    |∑ c, N c c a b| ≤ 64 * (B * m) := by
  have e1 : ∀ c, N c c a b = -N c a b c - N c b c a := fun c => by
    have := hN3 c c a b; linarith
  have hs1 : ∑ c, N c a b c = -∑ c, (∑ e, Rm c a b e * n e c + ∑ e, Rm c a c e * n b e) := by
    have h0 : ∑ c, N a c b c = 0 := by
      have := htr a b
      have : ∑ c, N a c b c = -∑ c, N a c c b := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun c _ => hN1 a c b c
      linarith
    have : ∑ c, N c a b c = ∑ c, (N c a b c - N a c b c) + ∑ c, N a c b c := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [this, h0, add_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => hR c a b c
  have hs2 : ∑ c, N c b c a = -∑ c, (∑ e, Rm c b c e * n e a + ∑ e, Rm c b a e * n c e) := by
    have h0 := htr b a
    have : ∑ c, N c b c a = ∑ c, (N c b c a - N b c c a) + ∑ c, N b c c a := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [this, h0, add_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => hR c b c a
  have hfin : ∑ c, N c c a b =
      ∑ c, ∑ e, Rm c a b e * n e c + ∑ c, ∑ e, Rm c a c e * n b e +
      ∑ c, ∑ e, Rm c b c e * n e a + ∑ c, ∑ e, Rm c b a e * n c e := by
    have : ∑ c, N c c a b = -∑ c, N c a b c - ∑ c, N c b c a := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ => e1 c
    rw [this, hs1, hs2]
    simp only [Finset.sum_add_distrib]; ring
  rw [hfin]
  have b1 := sum_bound (fun c e => Rm c a b e) (fun c e => n e c) (fun c e => hRm _ _ _ _) (fun c e => hn _ _)
  have b2 := sum_bound (fun c e => Rm c a c e) (fun c e => n b e) (fun c e => hRm _ _ _ _) (fun c e => hn _ _)
  have b3 := sum_bound (fun c e => Rm c b c e) (fun c e => n e a) (fun c e => hRm _ _ _ _) (fun c e => hn _ _)
  have b4 := sum_bound (fun c e => Rm c b a e) (fun c e => n c e) (fun c e => hRm _ _ _ _) (fun c e => hn _ _)
  calc _ ≤ |∑ c, ∑ e, Rm c a b e * n e c| + |∑ c, ∑ e, Rm c a c e * n b e| +
        |∑ c, ∑ e, Rm c b c e * n e a| + |∑ c, ∑ e, Rm c b a e * n c e| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ 64 * (B * m) := by linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

/-- **Rough Laplacian bound for a closed anti-self-dual 2-form**, in a positively oriented
orthonormal frame at `x` (`CoreAsd.rough_laplacian_bound'`). -/
theorem rough_gen2 (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2)
    (hclosed : TauCeti.mextDerivₗ 𝓘₄ 2 ν = 0)
    (hcoc : ∀ (y : M) (b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) (c : Fin 4),
      ∑ a, covForm ν.val y (b' a) ![b' a, b' c] = 0)
    (x : M) (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) {B : ℝ}
    (hB : ∀ u v w : TangentSpace 𝓘₄ x,
      ‖(leviCivitaConnection 𝓘₄ M).curvatureTensor x u v w‖ ≤ B * ‖u‖ * ‖v‖ * ‖w‖) :
    ∑ a, ∑ c, (∑ p, (formCov M 2).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M)
        (toMult ν.val) x (b p) (b p) ![b a, b c]) ^ 2 ≤ (256 * B) ^ 2 * frameSq ν x b := by
  obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
  have hB0 : 0 ≤ B := by
    have := hB (b 0) (b 0) (b 0)
    simp only [OrthonormalBasis.norm_eq_one, mul_one] at this
    exact (norm_nonneg _).trans this
  set N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun p c a d =>
    (formCov M 2).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M)
      (toMult ν.val) x (b p) (b c) ![b a, b d] with hN
  have hN1 : ∀ p c a d, N p c a d = -N p c d a := by
    intro p c a d
    have h := deriv2_rel ν he he0 (A := ![c, c]) (w := ![![a, d], ![d, a]]) (coef := ![1, 1])
      (Filter.Eventually.of_forall fun y => by
        simp only [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec2e, one_mul]
        exact covForm_antisym ν y _ _ _) (b p)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, vec2e, one_mul,
      hex] at h
    rw [vec2b b a d, vec2b b d a] at h
    simp only [hN]
    linarith
  have hN3 : ∀ p c a d, N p c a d + N p a d c + N p d c a = 0 := by
    intro p c a d
    have h := deriv2_rel ν he he0 (A := ![c, a, d]) (w := ![![a, d], ![d, c], ![c, a]])
      (coef := ![1, 1, 1])
      (Filter.Eventually.of_forall fun y => by
        simp only [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec2e, one_mul,
          Matrix.head_cons, Matrix.tail_cons]
        exact closed_cyc ν hclosed y _ _ _) (b p)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      one_mul, hex, Matrix.head_cons, Matrix.tail_cons] at h
    rw [vec2b b a d, vec2b b d c, vec2b b c a] at h
    simp only [hN]
    linarith
  have htrN : ∀ p d, ∑ c, N p c c d = 0 := by
    intro p d
    have h := deriv2_rel ν he he0 (A := ![0, 1, 2, 3]) (w := fun t => ![t, d])
      (coef := fun _ => 1)
      (by
        filter_upwards [hev] with y hy
        obtain ⟨b', hb'⟩ := hy
        have := hcoc y b' d
        simp only [one_mul]
        rw [← this]
        refine Finset.sum_congr rfl fun t _ => ?_
        have e1 : ∀ i, e i y = b' i := fun i => (hb' i).symm
        have e2 : (fun i : Fin 2 => e (![t, d] i) y) = ![b' t, b' d] := by
          funext i; fin_cases i <;> simp [e1]
        rw [e2]
        have : e (![0, 1, 2, 3] t) y = b' t := by rw [e1]; fin_cases t <;> rfl
        rw [this]) (b p)
    simp only [one_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    have e2 : (fun i : Fin 2 => e (![t, d] i) x) = ![b t, b d] := by
      funext i; fin_cases i <;> simp [hex]
    rw [e2]
    have : e (![0, 1, 2, 3] t) x = b t := by rw [hex]; fin_cases t <;> rfl
    rw [this]
  set Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun u v w z =>
    ⟪(leviCivitaConnection 𝓘₄ M).curvatureTensor x (b u) (b v) (b w), b z⟫_ℝ with hRm
  set n : Fin 4 → Fin 4 → ℝ := fun a d => ν.val x ![b a, b d] with hn
  have hR : ∀ c a p d, N c a p d - N a c p d =
      -(∑ e, Rm c a p e * n e d + ∑ e, Rm c a d e * n p e) := by
    intro c a p d
    exact ricci_entries ν x b c a p d
  set m : ℝ := Real.sqrt (frameSq ν x b) with hm
  have hn' : ∀ a d, |n a d| ≤ m := by
    intro a d
    apply Real.abs_le_sqrt
    have : (ν.val x ![b a, b d]) ^ 2 ≤ frameSq ν x b := by
      unfold frameSq
      calc (ν.val x ![b a, b d]) ^ 2 ≤ ∑ c, (ν.val x ![b a, b c]) ^ 2 :=
            Finset.single_le_sum (f := fun c => (ν.val x ![b a, b c]) ^ 2)
              (fun c _ => sq_nonneg _) (Finset.mem_univ d)
        _ ≤ ∑ a', ∑ c, (ν.val x ![b a', b c]) ^ 2 :=
            Finset.single_le_sum (f := fun a' => ∑ c, (ν.val x ![b a', b c]) ^ 2)
              (fun a' _ => Finset.sum_nonneg fun c _ => sq_nonneg _) (Finset.mem_univ a)
    exact this
  have hRm' : ∀ u v w z, |Rm u v w z| ≤ B := by
    intro u v w z
    have h1 := abs_real_inner_le_norm
      ((leviCivitaConnection 𝓘₄ M).curvatureTensor x (b u) (b v) (b w)) (b z)
    have h2 := hB (b u) (b v) (b w)
    simp only [OrthonormalBasis.norm_eq_one, mul_one] at h1 h2
    exact h1.trans h2
  have hbound := fun a c => rough_alg2 N Rm n hN1 htrN hN3 hR hRm' hn' a c
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm2 : m ^ 2 = frameSq ν x b := by
    rw [hm, Real.sq_sqrt]
    unfold frameSq; positivity
  have hsq : ∀ a c, (∑ p, N p p a c) ^ 2 ≤ (64 * (B * m)) ^ 2 := fun a c => by
    have := hbound a c
    exact sq_le_sq' (by linarith [abs_le.1 this]) (abs_le.1 this).2
  calc ∑ a, ∑ c, (∑ p, N p p a c) ^ 2 ≤ ∑ a : Fin 4, ∑ c : Fin 4, (64 * (B * m)) ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hsq a c
    _ = (256 * B) ^ 2 * frameSq ν x b := by
        rw [← hm2]; simp [Finset.sum_const, Finset.card_univ]; ring

end AsdAux
end Existence
end EinsteinSmallDiameter
