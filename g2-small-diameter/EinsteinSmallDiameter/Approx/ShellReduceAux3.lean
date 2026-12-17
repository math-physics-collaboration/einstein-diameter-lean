import EinsteinSmallDiameter.Approx.ShellReduceAux2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The isometry equation as a first-order system (helper for `ShellReduce.lean`)

In coordinates of an orthonormal basis: if `g¹ = Tᵀ (g²∘τ) T` (with `T = Dτ`), `g¹` is `C³`, `g²` is `C³`
and `g¹ n = 1`, then `∂_k T^a_i = Σ_{l,m} T^a_l n_{lm} Y_{ik,m}` where `Y` is the Koszul combination of the
first derivatives of `g¹` and `g²∘τ`.  This is the Christoffel-symbol formula for `D²τ`.
-/

open scoped ContDiff
open Filter Finset

namespace EinsteinSmallDiameter
namespace Approx
namespace ShellReduceAux

section Alg
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Koszul + solve, pure algebra. -/
theorem ode_alg (G1 G2 N T : Matrix ι ι ℝ) (S D1 : ι → ι → ι → ℝ) (D2 : ι → ι → ι → ℝ)
    (hG2 : ∀ a b, G2 a b = G2 b a)
    (hS : ∀ a i k, S a i k = S a k i)
    (H1 : ∀ i j, G1 i j = ∑ a, ∑ b, G2 a b * T a i * T b j)
    (Hd : ∀ k i j, D1 k i j = ∑ a, ∑ b, ((∑ c, D2 c a b * T c k) * T a i * T b j +
        G2 a b * (S a i k * T b j + T a i * S b j k)))
    (hN : G1 * N = 1) (a i k : ι) :
    S a i k = ∑ l, ∑ m, T a l * N l m *
      ((1 / 2 : ℝ) * ((D1 k i m - ∑ a', ∑ b', ∑ c', D2 c' a' b' * T c' k * T a' i * T b' m) +
        (D1 i k m - ∑ a', ∑ b', ∑ c', D2 c' a' b' * T c' i * T a' k * T b' m) -
        (D1 m k i - ∑ a', ∑ b', ∑ c', D2 c' a' b' * T c' m * T a' k * T b' i))) := by
  set σ : ι → ι → ι → ℝ := fun k i m => ∑ a, ∑ b, G2 a b * S a i k * T b m with hσ
  have hQ : ∀ k i j, D1 k i j - ∑ a', ∑ b', ∑ c', D2 c' a' b' * T c' k * T a' i * T b' j =
      σ k i j + σ k j i := by
    intro k i j
    rw [Hd k i j]
    have e1 : ∑ a, ∑ b, (∑ c, D2 c a b * T c k) * T a i * T b j =
        ∑ a', ∑ b', ∑ c', D2 c' a' b' * T c' k * T a' i * T b' j := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
    have e2 : ∑ a, ∑ b, G2 a b * (S a i k * T b j + T a i * S b j k) = σ k i j + σ k j i := by
      simp only [hσ, mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hG2 b a]; ring
    simp only [Finset.sum_add_distrib]
    linarith [e1, e2]
  have hσsym : ∀ k i m, σ k i m = σ i k m := by
    intro k i m
    simp only [hσ]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hS a i k]
  have hY : ∀ m, (1 / 2 : ℝ) * ((D1 k i m - ∑ a', ∑ b', ∑ c', D2 c' a' b' * T c' k * T a' i * T b' m) +
        (D1 i k m - ∑ a', ∑ b', ∑ c', D2 c' a' b' * T c' i * T a' k * T b' m) -
        (D1 m k i - ∑ a', ∑ b', ∑ c', D2 c' a' b' * T c' m * T a' k * T b' i)) = σ k i m := by
    intro m
    rw [hQ k i m, hQ i k m, hQ m k i]
    have h1 := hσsym k m i
    have h2 := hσsym i m k
    have h3 := hσsym k i m
    have h4 := hσsym m k i
    have h5 := hσsym i k m
    have h6 := hσsym m i k
    linarith
  simp_rw [hY]
  -- matrix part
  set M : Matrix ι ι ℝ := T.transpose * G2 with hM
  have hG1 : G1 = T.transpose * (G2 * T) := by
    ext i j
    rw [H1 i j, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hMTN : M * (T * N) = 1 := by
    rw [hM, Matrix.mul_assoc, ← Matrix.mul_assoc G2, ← Matrix.mul_assoc, ← hG1, hN]
  have hTNM : (T * N) * M = 1 := mul_eq_one_comm.mp hMTN
  set Sv : ι → ℝ := fun a ↦ S a i k with hSv
  set u : ι → ℝ := fun m ↦ σ k i m with hu
  have hMu : M.mulVec Sv = u := by
    ext m
    simp only [hM, hu, hσ, hSv, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hG2 b a]; ring
  have : Sv = (T * N).mulVec u := by
    rw [← hMu, Matrix.mulVec_mulVec, hTNM, Matrix.one_mulVec]
  have := congrFun this a
  simp only [hSv, Matrix.mulVec, dotProduct, Matrix.mul_apply] at this
  rw [this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [hu, Finset.sum_mul]
end Alg

section Calc
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The partial derivative `∂_i τ^a` of the `a`-th coordinate of `τ`. -/
noncomputable def Tc (b : OrthonormalBasis ι ℝ E) (τ : E → E) (a i : ι) (x : E) : ℝ :=
  fderiv ℝ (fun z ↦ inner ℝ (b a) (τ z)) x (b i)

theorem Tc_eq {b : OrthonormalBasis ι ℝ E} {τ : E → E} {x : E} (hτ : DifferentiableAt ℝ τ x) (a i : ι) :
    Tc b τ a i x = inner ℝ (b a) (fderiv ℝ τ x (b i)) := by
  unfold Tc
  have h := (innerSL ℝ (b a)).hasFDerivAt.comp x hτ.hasFDerivAt
  rw [show (fun z ↦ inner ℝ (b a) (τ z)) = (innerSL ℝ (b a)) ∘ τ from by ext; simp, h.fderiv]
  simp

theorem fderiv_expand {b : OrthonormalBasis ι ℝ E} {τ : E → E} {x : E} (hτ : DifferentiableAt ℝ τ x)
    (v : E) : fderiv ℝ τ x v = ∑ c, (inner ℝ (b c) (fderiv ℝ τ x v)) • b c :=
  (b.sum_repr' _).symm

theorem Tc_contDiffAt {b : OrthonormalBasis ι ℝ E} {τ : E → E} {x : E} (hτ : ContDiffAt ℝ ∞ τ x)
    (a i : ι) : ContDiffAt ℝ ∞ (Tc b τ a i) x := by
  unfold Tc
  have h1 : ContDiffAt ℝ ∞ (fun z ↦ inner ℝ (b a) (τ z)) x :=
    (innerSL ℝ (b a)).contDiff.contDiffAt.comp x hτ
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fun z ↦ inner ℝ (b a) (τ z))) x :=
    h1.fderiv_right (m := ∞) (by simp)
  exact h2.clm_apply contDiffAt_const

/-- Differentiating the isometry identity `g¹ = Tᵀ g² T` in the direction `b k`. -/
theorem Hd_at {b : OrthonormalBasis ι ℝ E} {s t : Set E} (hs : IsOpen s) (ht : IsOpen t) {τ : E → E}
    (hτ : ContDiffOn ℝ ∞ τ s) (hmap : Set.MapsTo τ s t) {g1 g2 : ι → ι → E → ℝ}
    (hg2 : ∀ a c, ContDiffOn ℝ 3 (g2 a c) t)
    (H1 : ∀ x ∈ s, ∀ i j, g1 i j x = ∑ a, ∑ c, g2 a c (τ x) * Tc b τ a i x * Tc b τ c j x)
    {x : E} (hx : x ∈ s) (k i j : ι) :
    fderiv ℝ (g1 i j) x (b k) = ∑ a, ∑ c, ((∑ d, fderiv ℝ (g2 a c) (τ x) (b d) * Tc b τ d k x) *
        Tc b τ a i x * Tc b τ c j x + g2 a c (τ x) *
        (fderiv ℝ (Tc b τ a i) x (b k) * Tc b τ c j x + Tc b τ a i x * fderiv ℝ (Tc b τ c j) x (b k))) := by
  have hxs : s ∈ nhds x := hs.mem_nhds hx
  have hτx : ContDiffAt ℝ ∞ τ x := hτ.contDiffAt hxs
  have hτd : DifferentiableAt ℝ τ x := hτx.differentiableAt (by simp)
  have hTd : ∀ a i, DifferentiableAt ℝ (Tc b τ a i) x := fun a i ↦
    (Tc_contDiffAt hτx a i).differentiableAt (by simp)
  have hgd : ∀ a c, DifferentiableAt ℝ (g2 a c) (τ x) := fun a c ↦
    ((hg2 a c).contDiffAt (ht.mem_nhds (hmap hx))).differentiableAt (by norm_num)
  have hA : ∀ a c, HasFDerivAt (fun z ↦ g2 a c (τ z)) ((fderiv ℝ (g2 a c) (τ x)).comp (fderiv ℝ τ x)) x :=
    fun a c ↦ (hgd a c).hasFDerivAt.comp x hτd.hasFDerivAt
  have hF : HasFDerivAt (fun z ↦ ∑ a, ∑ c, g2 a c (τ z) * Tc b τ a i z * Tc b τ c j z)
      (∑ a, ∑ c, ((g2 a c (τ x) * Tc b τ a i x) • fderiv ℝ (Tc b τ c j) x +
        Tc b τ c j x • (g2 a c (τ x) • fderiv ℝ (Tc b τ a i) x +
          Tc b τ a i x • ((fderiv ℝ (g2 a c) (τ x)).comp (fderiv ℝ τ x))))) x := by
    refine HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun c _ ↦ ?_
    exact (((hA a c).mul (hTd a i).hasFDerivAt).mul (hTd c j).hasFDerivAt)
  have heq : fderiv ℝ (g1 i j) x = fderiv ℝ (fun z ↦ ∑ a, ∑ c, g2 a c (τ z) * Tc b τ a i z * Tc b τ c j z) x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem hxs fun z hz ↦ H1 z hz i j)
  rw [heq, hF.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hsum : fderiv ℝ (g2 a c) (τ x) (fderiv ℝ τ x (b k)) =
      ∑ d, fderiv ℝ (g2 a c) (τ x) (b d) * Tc b τ d k x := by
    conv_lhs => rw [fderiv_expand (b := b) hτd (b k)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, smul_eq_mul, Tc_eq hτd, mul_comm, real_inner_comm]
  rw [hsum]
  ring


/-- The Koszul combination `Q_{k;i,j} = ∂_k g¹_{ij} − Σ (∂_c g²_{ab})(τ x) T^c_k T^a_i T^b_j`. -/
noncomputable def Qf (b : OrthonormalBasis ι ℝ E) (τ : E → E) (g1 g2 : ι → ι → E → ℝ) (k i j : ι) (x : E) : ℝ :=
  fderiv ℝ (g1 i j) x (b k) - ∑ a', ∑ b', ∑ c', fderiv ℝ (g2 a' b') (τ x) (b c') *
    Tc b τ c' k x * Tc b τ a' i x * Tc b τ b' j x

/-- `Y_{ik,m} = ½ (Q_{k;i,m} + Q_{i;k,m} − Q_{m;k,i})`. -/
noncomputable def Yf (b : OrthonormalBasis ι ℝ E) (τ : E → E) (g1 g2 : ι → ι → E → ℝ) (k i m : ι) (x : E) : ℝ :=
  (1 / 2 : ℝ) * (Qf b τ g1 g2 k i m x + Qf b τ g1 g2 i k m x - Qf b τ g1 g2 m k i x)

theorem Tc_symm {b : OrthonormalBasis ι ℝ E} {τ : E → E} {x : E} (hτ : ContDiffAt ℝ ∞ τ x) (a i k : ι) :
    fderiv ℝ (Tc b τ a i) x (b k) = fderiv ℝ (Tc b τ a k) x (b i) := by
  have h1 : ContDiffAt ℝ ∞ (fun z ↦ inner ℝ (b a) (τ z)) x :=
    (innerSL ℝ (b a)).contDiff.contDiffAt.comp x hτ
  set f : E → ℝ := fun z ↦ inner ℝ (b a) (τ z) with hf
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h1.fderiv_right (m := ∞) (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := h2.differentiableAt (by simp)
  have key : ∀ v w : E, fderiv ℝ (fun z ↦ fderiv ℝ f z v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
    intro v w
    have := fderiv_clm_apply (c := fderiv ℝ f) (u := fun _ : E ↦ v) (x := x) hd (differentiableAt_const v)
    rw [this]
    simp
  have hsym : IsSymmSndFDerivAt ℝ f x := h1.isSymmSndFDerivAt (by simp)
  show fderiv ℝ (fun z ↦ fderiv ℝ f z (b i)) x (b k) = fderiv ℝ (fun z ↦ fderiv ℝ f z (b k)) x (b i)
  rw [key, key]
  exact hsym _ _

/-- The pointwise ODE for `T = Dτ` in coordinates. -/
theorem ode_pt {b : OrthonormalBasis ι ℝ E} [DecidableEq ι] {s t : Set E} (hs : IsOpen s) (ht : IsOpen t)
    {τ : E → E} (hτ : ContDiffOn ℝ ∞ τ s) (hmap : Set.MapsTo τ s t) {g1 g2 n : ι → ι → E → ℝ}
    (hg2 : ∀ a c, ContDiffOn ℝ 3 (g2 a c) t)
    (hsym2 : ∀ a c y, g2 a c y = g2 c a y)
    (H1 : ∀ x ∈ s, ∀ i j, g1 i j x = ∑ a, ∑ c, g2 a c (τ x) * Tc b τ a i x * Tc b τ c j x)
    (hN : ∀ x ∈ s, ∀ j l, ∑ m, g1 j m x * n m l x = if j = l then 1 else 0)
    {x : E} (hx : x ∈ s) (a i k : ι) :
    fderiv ℝ (Tc b τ a i) x (b k) =
      ∑ l, ∑ m, Tc b τ a l x * n l m x * Yf b τ g1 g2 k i m x := by
  have hτx : ContDiffAt ℝ ∞ τ x := hτ.contDiffAt (hs.mem_nhds hx)
  have hN' : (Matrix.of fun j m ↦ g1 j m x) * (Matrix.of fun m l ↦ n m l x) = 1 := by
    ext j l
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [hN x hx j l]
    simp [Matrix.one_apply]
  have := ode_alg (Matrix.of fun j m ↦ g1 j m x) (Matrix.of fun a c ↦ g2 a c (τ x))
    (Matrix.of fun m l ↦ n m l x) (Matrix.of fun a i ↦ Tc b τ a i x)
    (fun a i k ↦ fderiv ℝ (Tc b τ a i) x (b k)) (fun k i j ↦ fderiv ℝ (g1 i j) x (b k))
    (fun d a c ↦ fderiv ℝ (g2 a c) (τ x) (b d)) (fun a c ↦ hsym2 a c _)
    (fun a i k ↦ Tc_symm hτx a i k) (fun i j ↦ H1 x hx i j)
    (fun k i j ↦ Hd_at (b := b) hs ht hτ hmap hg2 H1 hx k i j) hN' a i k
  simpa [Yf, Qf] using this

end Calc

end ShellReduceAux
end Approx
end EinsteinSmallDiameter
