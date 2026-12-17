import EinsteinSmallDiameter.Approx.ShellReduceAux
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# More closure properties of bounded jets (helper for `ShellReduce.lean`)

Finite sums, scalar multiples of constant vectors, partial derivatives, reconstruction of a vector-valued
function from its components in an orthonormal basis, and the uniform derivative bound of a smooth map
on a compact set.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter
namespace Approx
namespace ShellReduceAux

variable {D V W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem JB.sum {ι : Type*} {n : ℕ} {s : Set D} (hs : IsOpen s) (u : Finset ι) {f : ι → D → V}
    {c : ι → ℝ} (h : ∀ i ∈ u, JB n s (f i) (c i)) :
    JB n s (fun x ↦ ∑ i ∈ u, f i x) (∑ i ∈ u, c i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simpa using (JB.const (n := n) s (0 : V))
  | insert a u ha ih =>
    have h1 := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    have h2 := (h a (Finset.mem_insert_self _ _)).add hs h1
    simpa [Finset.sum_insert ha] using h2

/-- A scalar jet times a constant vector. -/
theorem JB.smul_vec {n : ℕ} {s : Set D} (hs : IsOpen s) {f : D → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : JB n s f c) (v : V) : JB n s (fun x ↦ f x • v) (c * ‖v‖) := by
  set L : ℝ →L[ℝ] V := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v with hL
  have h := hf.clm hs L
  have hLn : ‖L‖ ≤ ‖v‖ := by
    rw [hL, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have hfun : (fun x ↦ L (f x)) = fun x ↦ f x • v := by ext x; simp [hL]
  rw [hfun] at h
  exact h.mono le_rfl (by nlinarith [norm_nonneg v])

/-- Partial derivative of a scalar jet. -/
theorem JB.partial {n : ℕ} {s : Set D} (hs : IsOpen s) {f : D → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : JB (n + 1) s f c) (v : D) : JB n s (fun x ↦ _root_.fderiv ℝ f x v) (‖v‖ * c) := by
  have h := (hf.fderiv hs).clm hs (ContinuousLinearMap.apply ℝ ℝ v)
  have hLn : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
    simpa [mul_comm] using g.le_opNorm v
  have hfun : (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ v) (_root_.fderiv ℝ f x)) =
      fun x ↦ _root_.fderiv ℝ f x v := by
    ext x; simp
  rw [hfun] at h
  exact h.mono le_rfl (mul_le_mul_of_nonneg_right hLn hc)


/-- Derivative of a scalar function from its partial derivatives along an orthonormal basis. -/
theorem JB.of_partials {ι : Type*} [Fintype ι] {E₁ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] {n : ℕ} {s : Set E₁} (hs : IsOpen s) (b : OrthonormalBasis ι ℝ E₁)
    {f : E₁ → ℝ} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, JB n s (fun x ↦ _root_.fderiv ℝ f x (b i)) (c i)) :
    JB n s (_root_.fderiv ℝ f) (∑ i, c i * ‖innerSL ℝ (b i)‖) := by
  have hfun : _root_.fderiv ℝ f = fun x ↦ ∑ i, (_root_.fderiv ℝ f x (b i)) • innerSL ℝ (b i) := by
    ext x v
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
      smul_eq_mul]
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, real_inner_comm, mul_comm]
  rw [hfun]
  exact JB.sum hs _ fun i _ ↦ (h i).smul_vec hs (hc i) _

/-- A vector-valued function from the jets of its components in an orthonormal basis. -/
theorem JB.of_components {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {s : Set D}
    (hs : IsOpen s) (b : OrthonormalBasis ι ℝ E) {f : D → E} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, JB n s (fun x ↦ inner ℝ (b i) (f x)) (c i)) : JB n s f (∑ i, c i) := by
  have hfun : f = fun x ↦ ∑ i, inner ℝ (b i) (f x) • b i := by
    ext x; exact (b.sum_repr' (f x)).symm
  rw [hfun]
  have := JB.sum hs Finset.univ fun i _ ↦ (h i).smul_vec hs (hc i) (b i)
  refine this.mono le_rfl (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Derivatives of a `Cⁿ` map on an open set are uniformly bounded on a compact subset. -/
theorem exists_jet_bound {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {Θ : U → V}
    {P K : Set U} (hP : IsOpen P) {n : ℕ} (hΘ : ContDiffOn ℝ n Θ P) (hK : IsCompact K) (hKP : K ⊆ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ K, ∀ i ≤ n, ‖iteratedFDeriv ℝ i Θ w‖ ≤ C := by
  have hcont : ∀ i ≤ n, ContinuousOn (iteratedFDeriv ℝ i Θ) K := by
    intro i hi
    have h1 := hΘ.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast hi) hP.uniqueDiffOn
    have h2 : ContinuousOn (iteratedFDeriv ℝ i Θ) P := h1.congr (fun x hx ↦
      (iteratedFDerivWithin_of_isOpen i hP hx).symm)
    exact h2.mono hKP
  have hb : ∀ i : Fin (n + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ K, ‖iteratedFDeriv ℝ i Θ w‖ ≤ M := by
    intro i
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont i (by omega))
    exact ⟨max C 0, le_max_right _ _, fun w hw ↦ (hC w hw).trans (le_max_left _ _)⟩
  choose M hM0 hM using hb
  refine ⟨∑ i, M i, Finset.sum_nonneg fun i _ ↦ hM0 i, fun w hw i hi ↦ ?_⟩
  refine (hM ⟨i, by omega⟩ w hw).trans ?_
  exact Finset.single_le_sum (f := M) (fun j _ ↦ hM0 j) (Finset.mem_univ _)

end ShellReduceAux
end Approx
end EinsteinSmallDiameter
