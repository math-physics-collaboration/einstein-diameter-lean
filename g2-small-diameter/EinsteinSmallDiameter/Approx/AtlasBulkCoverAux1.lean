import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux6
import EinsteinSmallDiameter.Approx.AtlasBulkJet3Aux9
import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux7

/-!
# Bulk cover clause, auxiliary 1: generic order-3 tools

* `cvr_comp3`: Faà di Bruno bound (Mathlib `norm_iteratedFDerivWithin_comp_le`) for `g ∘ a` on an open set, `g` smooth
  with `a` taking values in a compact set, in terms of a single bound `D ≥ 1` of the derivatives `1..3` of `a`.
* `cvr_holder3_of_enorm`: `C³` norm (exponent `0`) from pointwise bounds of the derivatives `0..3`.
* `cvr_iter_prod`: the norm of the iterated derivative of a pair.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

/-- **Faà di Bruno, orders `≤ 3`.** For `g` smooth and a compact set `K` there is a constant `C` such that for every
open set `U`, every `a : E7 → X` smooth on `U` with values in `K`, every `D ≥ 1` bounding the derivatives of orders
`1, 2, 3` of `a` at `x ∈ U`: `‖D^j (g ∘ a) x‖ ≤ C D³` for `j ≤ 3`. -/
theorem cvr_comp3 {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : X → W} (hg : ContDiff ℝ ∞ g) {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set E7}, IsOpen U → ∀ {a : E7 → X}, ContDiffOn ℝ 3 a U → (∀ y ∈ U, a y ∈ K) →
      ∀ {D : ℝ}, 1 ≤ D → ∀ x ∈ U, (∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i a x‖ ≤ D) →
      ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun y => g (a y)) x‖ ≤ C * D ^ 3 := by
  have hb : ∀ i : ℕ, ∃ C : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ i g z‖ ≤ C := fun i => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hg.continuous_iteratedFDeriv (m := i)
      (by exact_mod_cast le_top)).continuousOn
    exact ⟨C, hC⟩
  choose Cb hCb using hb
  set C₀ : ℝ := |Cb 0| + |Cb 1| + |Cb 2| + |Cb 3| with hC₀
  refine ⟨6 * C₀, by positivity, ?_⟩
  intro U hU a ha haK D hD x hx hDa j hj
  have hbj : ∀ i, i ≤ j → ‖iteratedFDerivWithin ℝ i g univ (a x)‖ ≤ C₀ := by
    intro i hi
    rw [iteratedFDerivWithin_univ]
    have hi3 : i ≤ 3 := hi.trans hj
    have h1 := hCb i (a x) (haK x hx)
    have : |Cb i| ≤ C₀ := by
      interval_cases i
      · linarith [abs_nonneg (Cb 1), abs_nonneg (Cb 2), abs_nonneg (Cb 3)]
      · linarith [abs_nonneg (Cb 0), abs_nonneg (Cb 2), abs_nonneg (Cb 3)]
      · linarith [abs_nonneg (Cb 0), abs_nonneg (Cb 1), abs_nonneg (Cb 3)]
      · linarith [abs_nonneg (Cb 0), abs_nonneg (Cb 1), abs_nonneg (Cb 2)]
    exact h1.trans ((le_abs_self _).trans this)
  have hDi : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDerivWithin ℝ i a U x‖ ≤ D ^ i := by
    intro i h1 hi
    rw [iteratedFDerivWithin_of_isOpen i hU hx]
    exact (hDa i h1 (hi.trans hj)).trans (le_self_pow₀ hD (by omega))
  have key := norm_iteratedFDerivWithin_comp_le (g := g) (f := a) (n := j) (s := U) (t := univ) (x := x)
    (N := 3) (hg.contDiffOn.of_le (by norm_cast)) ha (by exact_mod_cast hj) uniqueDiffOn_univ hU.uniqueDiffOn
    (fun y _ => mem_univ _) hx hbj hDi
  have e : iteratedFDerivWithin ℝ j (g ∘ a) U x = iteratedFDeriv ℝ j (fun y => g (a y)) x := by
    rw [iteratedFDerivWithin_of_isOpen j hU hx]; rfl
  rw [e] at key
  refine key.trans ?_
  have hC0 : 0 ≤ C₀ := by positivity
  have hf : (j.factorial : ℝ) ≤ 6 := by
    interval_cases j <;> simp [Nat.factorial]; norm_num
  have hDj : D ^ j ≤ D ^ 3 := pow_le_pow_right₀ hD hj
  calc (j.factorial : ℝ) * C₀ * D ^ j ≤ 6 * C₀ * D ^ 3 := by
        have : (0 : ℝ) ≤ D ^ j := by positivity
        calc (j.factorial : ℝ) * C₀ * D ^ j ≤ 6 * C₀ * D ^ j := by gcongr
          _ ≤ 6 * C₀ * D ^ 3 := by gcongr

/-- `C³` norm (exponent `0`) from pointwise bounds of the derivatives of orders `0..3`. -/
theorem cvr_holder3_of_enorm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set E7} (g : E7 → W)
    {M : ℝ≥0∞} (h : ∀ j ≤ 3, ∀ x ∈ s, ‖iteratedFDeriv ℝ j g x‖ₑ ≤ M) :
    holderENormOn 3 0 s g ≤ 6 * M := by
  have hS : ∀ j ≤ 3, (⨆ x ∈ s, ‖iteratedFDeriv ℝ j g x‖ₑ) ≤ M :=
    fun j hj => iSup₂_le fun x hx => h j hj x hx
  have hH : eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ 3 g)) ≤ 2 * M := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
    calc edist (iteratedFDeriv ℝ 3 g x) (iteratedFDeriv ℝ 3 g y)
        ≤ ‖iteratedFDeriv ℝ 3 g x‖ₑ + ‖iteratedFDeriv ℝ 3 g y‖ₑ := by
          rw [edist_eq_enorm_sub]; exact enorm_sub_le
      _ ≤ M + M := add_le_add (h 3 le_rfl x hx) (h 3 le_rfl y hy)
      _ = 2 * M := by rw [two_mul]
  unfold holderENormOn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  calc _ ≤ M + M + M + M + 2 * M := by
        gcongr
        · exact hS 0 (by norm_num)
        · exact hS 1 (by norm_num)
        · exact hS 2 (by norm_num)
        · exact hS 3 (by norm_num)
    _ = 6 * M := by ring

/-- The iterated derivative of a pair is the pair of iterated derivatives, so its norm is the maximum. -/
theorem cvr_iter_prod {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : E7 → X} {g : E7 → Y} {x : E7} {i : ℕ} (hf : ContDiffAt ℝ i f x)
    (hg : ContDiffAt ℝ i g x) :
    ‖iteratedFDeriv ℝ i (fun y => (f y, g y)) x‖ ≤ ‖iteratedFDeriv ℝ i f x‖ + ‖iteratedFDeriv ℝ i g x‖ := by
  rw [iteratedFDeriv_prodMk hf hg le_rfl, ContinuousMultilinearMap.opNorm_prod]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- A function with constant first derivative has vanishing derivatives of order `≥ 2`. -/
theorem cvr_iter_affine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E7 → V} {L : E7 →L[ℝ] V}
    (hf : ∀ y, fderiv ℝ f y = L) (m : ℕ) (x : E7) : iteratedFDeriv ℝ (m + 2) f x = 0 := by
  have e : iteratedFDeriv ℝ (m + 1 + 1) f x =
      ((continuousMultilinearCurryRightEquiv' ℝ (m + 1) E7 V).symm ∘
        iteratedFDeriv ℝ (m + 1) fun y => fderiv ℝ f y) x := iteratedFDeriv_succ_eq_comp_right
  have hf' : (fun y => fderiv ℝ f y) = fun _ => L := funext hf
  show iteratedFDeriv ℝ (m + 1 + 1) f x = 0
  rw [e, hf', iteratedFDeriv_succ_const]
  exact (continuousMultilinearCurryRightEquiv' ℝ (m + 1) E7 V).symm.map_zero

end Approx
end EinsteinSmallDiameter
