import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux1
import EinsteinSmallDiameter.Existence.SolvIndex

/-!
# `index_nonneg_dirac1`, auxiliary file 3: the abstract reduction (generic, no geometry)

`DiracFred.index_abs`: let `Q s : X → H` be a continuous path of Fredholm operators (`X` Banach, `H`
Hilbert), `ι : X → H` injective, compact, with dense range, and `κ : H → H` bounded such that
* (Gårding at `s = 0`) `‖x‖ ≤ C‖Q 0 x‖ + ‖K0 x‖` with `K0` compact;
* (`S := Q 0 - κ ∘ ι` is symmetric) `⟪ιy, S x⟫ = ⟪ιx, S y⟫`;
* (regularity of weak adjoint solutions) if `⟪z, Q 0 x⟫ = ⟪h, ιx⟫` for all `x` then `z ∈ range ι`.
Then `0 ≤ index (Q 1)`.  (`S` has closed range and finite kernel by Gårding, `K = κ ∘ ι` is compact,
`S` is maximal because `⟪z,Sx⟫ = ⟪h,ιx⟫` gives `⟪z,Q₀x⟫ = ⟪h + κ*z, ιx⟫`, hence `z = ιy`, and symmetry
plus density give `Sy = h`; then `Solv.index_nonneg_of_path_of_symmetric`.)
-/

open scoped RealInnerProductSpace
open ContinuousLinearMap Set

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracFred

theorem index_abs {X G H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Q : ℝ → X →L[ℝ] H) (hQ : ContinuousOn Q (Icc 0 1))
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (Q s).IsFredholm)
    (ι : X →L[ℝ] H) (hι : Function.Injective ι) (hιc : IsCompactOperator ι)
    (hdense : ∀ w : H, (∀ x, ⟪w, ι x⟫ = 0) → w = 0)
    (κ : H →L[ℝ] H)
    (K0 : X →L[ℝ] G) (hK0 : IsCompactOperator K0) (C : ℝ)
    (hb : ∀ x, ‖x‖ ≤ C * ‖Q 0 x‖ + ‖K0 x‖)
    (hsym : ∀ x y, ⟪ι y, Q 0 x - κ (ι x)⟫ = ⟪ι x, Q 0 y - κ (ι y)⟫)
    (hreg : ∀ z h : H, (∀ x, ⟪z, Q 0 x⟫ = ⟪h, ι x⟫) → ∃ y, ι y = z) :
    0 ≤ (Q 1).index := by
  set K : X →L[ℝ] H := κ.comp ι with hKdef
  set S : X →L[ℝ] H := Q 0 - K with hSdef
  have hKc : IsCompactOperator K := hιc.clm_comp κ
  have hQ0 : Q 0 = S + K := by rw [hSdef]; abel
  have hSx : ∀ x, S x = Q 0 x - κ (ι x) := fun x => rfl
  -- Gårding for `S`
  set C' : ℝ := max C 0 with hC'
  have hKK : IsCompactOperator (fun x : X => ((2 * C') • K x, (2 : ℝ) • K0 x)) :=
    compact_prod (hKc.smul _) (hK0.smul _)
  let K2 : X →L[ℝ] H × G :=
    ((2 * C') • K).prod ((2 : ℝ) • K0)
  have hK2 : IsCompactOperator K2 := hKK
  have hb2 : ∀ x, ‖x‖ ≤ C' * ‖S x‖ + ‖K2 x‖ := by
    intro x
    have h1 : ‖Q 0 x‖ ≤ ‖S x‖ + ‖K x‖ := by
      have : Q 0 x = S x + K x := by rw [hQ0]; rfl
      rw [this]; exact norm_add_le _ _
    have h2 : (2 * C') * ‖K x‖ ≤ ‖K2 x‖ := by
      have := norm_fst_le (K2 x)
      have e : (K2 x).1 = (2 * C') • K x := rfl
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity)] at this
      exact this
    have h3 : 2 * ‖K0 x‖ ≤ ‖K2 x‖ := by
      have := norm_snd_le (K2 x)
      have e : (K2 x).2 = (2 : ℝ) • K0 x := rfl
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity)] at this
      exact this
    calc ‖x‖ ≤ C * ‖Q 0 x‖ + ‖K0 x‖ := hb x
      _ ≤ C' * ‖Q 0 x‖ + ‖K0 x‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) _
      _ ≤ C' * (‖S x‖ + ‖K x‖) + ‖K0 x‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left h1 (le_max_right _ _)) _
      _ ≤ C' * ‖S x‖ + ‖K2 x‖ := by nlinarith [norm_nonneg (K x), norm_nonneg (K0 x), le_max_right C 0]
  have hclosed : IsClosed (S.range : Set H) := S.isClosed_range_of_compact_estimate hK2 hb2
  have hker : FiniteDimensional ℝ S.ker := S.finiteDimensional_ker_of_compact_estimate hK2 hb2
  have hmax : ∀ z h : H, (∀ x : X, ⟪z, S x⟫ = ⟪h, ι x⟫) → ∃ y : X, ι y = z ∧ S y = h := by
    intro z h hz
    obtain ⟨y, hy⟩ := hreg z (h + ContinuousLinearMap.adjoint κ z) (fun x => by
      have h1 := hz x
      have h2 : ⟪z, κ (ι x)⟫ = ⟪ContinuousLinearMap.adjoint κ z, ι x⟫ := by
        rw [ContinuousLinearMap.adjoint_inner_left]
      rw [hSx, inner_sub_right] at h1
      rw [inner_add_left, ← h2]
      linarith)
    refine ⟨y, hy, ?_⟩
    have : S y - h = 0 := by
      apply hdense
      intro x
      have e1 := hsym x y
      have e2 := hz x
      rw [← hy] at e2
      rw [inner_sub_left]
      have e3 : ⟪ι x, S y⟫ = ⟪h, ι x⟫ := by
        have e4 := e1.symm
        rw [← hSx, ← hSx] at e4
        exact e4.trans e2
      rw [real_inner_comm (ι x) (S y), e3]; ring
    exact sub_eq_zero.mp this
  exact Solv.index_nonneg_of_path_of_symmetric Q hQ hF ι hι S K hKc hQ0 hclosed hker hmax

end DiracFred
end Existence
end EinsteinSmallDiameter
