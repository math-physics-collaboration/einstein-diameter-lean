import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped Matrix

/-!
# Quadratic-form algebra for `coordRm_bound` (helper file for `curv_le_of_end`)

`QF M x = ∑ M_ab x_a x_b`, `eNorm x = ∑ x_a²`, `rmv R x y w` (the vector `∑ R^l_{kij} x_i y_j w_k`), and `pointwise_bound`: if
`G` is bounded below by `(8/t) |·|²`, `P` is `ε`-close to `G` entrywise with `ε t ≤ 1`, the Riemann entries are `δ`-close
with `K δ² t⁹ ≤ 1` (`K` a bound for the entries of `G`) and the model satisfies the `t^{-6}`-bound for `QF G (rmv Rg x y w)`,
then `QF P (rmv Rp x y w) ≤ 32 (C² + 2) t^{-6} QF P x QF P y QF P w`.
-/

namespace EinsteinSmallDiameter.Construction.AHEndAux

/-- Squared Euclidean norm of a coordinate vector. -/
def eNorm (x : Fin 4 → ℝ) : ℝ := ∑ a, x a ^ 2

/-- The quadratic form of a matrix. -/
def QF (M : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ := ∑ a, ∑ b, M a b * x a * x b

theorem abs_sum_sq_le (x : Fin 4 → ℝ) : (∑ a, |x a|) ^ 2 ≤ 4 * eNorm x := by
  unfold eNorm
  simp only [Fin.sum_univ_four, sq_abs]
  nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 0| - |x 2|), sq_nonneg (|x 0| - |x 3|),
    sq_nonneg (|x 1| - |x 2|), sq_nonneg (|x 1| - |x 3|), sq_nonneg (|x 2| - |x 3|), sq_abs (x 0), sq_abs (x 1),
    sq_abs (x 2), sq_abs (x 3)]

theorem eNorm_nonneg (x : Fin 4 → ℝ) : 0 ≤ eNorm x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem QF_diff_le (M M' : Fin 4 → Fin 4 → ℝ) (ε : ℝ) (h : ∀ a b, |M a b - M' a b| ≤ ε) (x : Fin 4 → ℝ) :
    |QF M x - QF M' x| ≤ ε * (4 * eNorm x) := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (h 0 0)
  have e : QF M x - QF M' x = ∑ a, ∑ b, (M a b - M' a b) * x a * x b := by
    unfold QF; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e]
  calc |∑ a, ∑ b, (M a b - M' a b) * x a * x b| ≤ ∑ a, ∑ b, |(M a b - M' a b) * x a * x b| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a, ∑ b, ε * (|x a| * |x b|) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_mul]
        have := h a b
        nlinarith [abs_nonneg (x a), abs_nonneg (x b), mul_nonneg (abs_nonneg (x a)) (abs_nonneg (x b))]
    _ = ε * (∑ a, |x a|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ε * (4 * eNorm x) := mul_le_mul_of_nonneg_left (abs_sum_sq_le x) h0

theorem QF_le (M : Fin 4 → Fin 4 → ℝ) (K : ℝ) (h : ∀ a b, |M a b| ≤ K) (x : Fin 4 → ℝ) :
    QF M x ≤ K * (4 * eNorm x) := by
  have := QF_diff_le M (fun _ _ => 0) K (fun a b => by simpa using h a b) x
  have e : QF (fun _ _ => (0:ℝ)) x = 0 := by simp [QF]
  rw [e, sub_zero] at this
  exact (le_abs_self _).trans this

theorem QF_add_le (M : Fin 4 → Fin 4 → ℝ) (u v : Fin 4 → ℝ) (h : 0 ≤ QF M (u - v)) :
    QF M (u + v) ≤ 2 * QF M u + 2 * QF M v := by
  have e : QF M (u + v) + QF M (u - v) = 2 * QF M u + 2 * QF M v := by
    unfold QF
    simp only [Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  linarith

/-- `R(x,y,w)_l = ∑ R l k i j x_i y_j w_k`. -/
def rmv (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x y w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun l => ∑ i, ∑ j, ∑ k, R l k i j * x i * y j * w k

theorem rmv_diff_le (R R' : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (δ : ℝ) (h : ∀ l k i j, |R l k i j - R' l k i j| ≤ δ)
    (x y w : Fin 4 → ℝ) (l : Fin 4) :
    (rmv R x y w l - rmv R' x y w l) ^ 2 ≤ 64 * δ ^ 2 * (eNorm x * eNorm y * eNorm w) := by
  have h0 : 0 ≤ δ := (abs_nonneg _).trans (h 0 0 0 0)
  have e : rmv R x y w l - rmv R' x y w l = ∑ i, ∑ j, ∑ k, (R l k i j - R' l k i j) * x i * y j * w k := by
    unfold rmv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h1 : |rmv R x y w l - rmv R' x y w l| ≤ δ * ((∑ i, |x i|) * (∑ j, |y j|) * (∑ k, |w k|)) := by
    rw [e]
    calc |∑ i, ∑ j, ∑ k, (R l k i j - R' l k i j) * x i * y j * w k|
        ≤ ∑ i, ∑ j, ∑ k, |(R l k i j - R' l k i j) * x i * y j * w k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ i, ∑ j, ∑ k, δ * (|x i| * |y j| * |w k|) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_mul, abs_mul]
          have := h l k i j
          have hp : 0 ≤ |x i| * |y j| * |w k| := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this hp]
      _ = δ * ((∑ i, |x i|) * (∑ j, |y j|) * (∑ k, |w k|)) := by
          simp only [Fin.sum_univ_four]
          ring
  have h2 : (rmv R x y w l - rmv R' x y w l) ^ 2 ≤ (δ * ((∑ i, |x i|) * (∑ j, |y j|) * (∑ k, |w k|))) ^ 2 := by
    rw [← sq_abs (rmv R x y w l - rmv R' x y w l)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine h2.trans ?_
  have hx := abs_sum_sq_le x
  have hy := abs_sum_sq_le y
  have hw := abs_sum_sq_le w
  have e2 : (δ * ((∑ i, |x i|) * (∑ j, |y j|) * (∑ k, |w k|))) ^ 2 =
      δ ^ 2 * ((∑ i, |x i|) ^ 2 * (∑ j, |y j|) ^ 2 * (∑ k, |w k|) ^ 2) := by ring
  rw [e2]
  have p1 : 0 ≤ (∑ i, |x i|) ^ 2 := sq_nonneg _
  have p2 : 0 ≤ (∑ i, |y i|) ^ 2 := sq_nonneg _
  have p3 : 0 ≤ (∑ i, |w i|) ^ 2 := sq_nonneg _
  have q1 := eNorm_nonneg x
  have q2 := eNorm_nonneg y
  have q3 := eNorm_nonneg w
  have m1 : (∑ i, |x i|) ^ 2 * (∑ j, |y j|) ^ 2 * (∑ k, |w k|) ^ 2 ≤
      (4 * eNorm x) * (4 * eNorm y) * (4 * eNorm w) := by
    gcongr
  nlinarith [mul_le_mul_of_nonneg_left m1 (sq_nonneg δ)]


/-- Comparison of the `P`-norm and the model norm: pointwise form of `coordRm_bound`. -/
theorem pointwise_bound (G P : Fin 4 → Fin 4 → ℝ) (t : ℝ) (ht : 4 ≤ t)
    (hGlow : ∀ x, 8 / t * eNorm x ≤ QF G x)
    (K ε δ C2 : ℝ) (hK : ∀ a b, |G a b| ≤ K) (hε : ∀ a b, |P a b - G a b| ≤ ε) (hεt : ε * t ≤ 1)
    (Rg Rp : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (hδ : ∀ l k i j, |Rp l k i j - Rg l k i j| ≤ δ)
    (hmodel : ∀ x y w, QF G (rmv Rg x y w) ≤ C2 ^ 2 * (t ^ 6)⁻¹ * (QF G x * QF G y * QF G w))
    (hKδ : K * δ ^ 2 * t ^ 9 ≤ 1) (x y w : Fin 4 → ℝ) :
    QF P (rmv Rp x y w) ≤ 32 * (C2 ^ 2 + 2) * (t ^ 6)⁻¹ * (QF P x * QF P y * QF P w) := by
  have tpos : 0 < t := by linarith
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 0)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0)
  have hQGnn : ∀ v, 0 ≤ QF G v := fun v =>
    le_trans (mul_nonneg (by positivity) (eNorm_nonneg v)) (hGlow v)
  have hE : ∀ v, eNorm v ≤ t / 8 * QF G v := fun v => by
    have := mul_le_mul_of_nonneg_left (hGlow v) (show 0 ≤ t / 8 by positivity)
    have e : t / 8 * (8 / t * eNorm v) = eNorm v := by field_simp
    linarith
  have hPG : ∀ v, QF G v ≤ 2 * QF P v ∧ QF P v ≤ 2 * QF G v := fun v => by
    have hd := QF_diff_le P G ε hε v
    have h1 : ε * (4 * eNorm v) ≤ QF G v / 2 := by
      have := mul_le_mul_of_nonneg_left (hE v) (show 0 ≤ ε * 4 by positivity)
      have h2 : ε * 4 * (t / 8 * QF G v) = (ε * t) * (QF G v / 2) := by ring
      have h3 : (ε * t) * (QF G v / 2) ≤ 1 * (QF G v / 2) :=
        mul_le_mul_of_nonneg_right hεt (by linarith [hQGnn v])
      nlinarith
    have h4 := abs_le.1 (hd.trans h1)
    constructor <;> nlinarith [hQGnn v]
  have hQPnn : ∀ v, 0 ≤ QF P v := fun v => by nlinarith [(hPG v).1, hQGnn v]
  -- the difference of the Riemann vectors
  have hΔe : eNorm (fun l => rmv Rp x y w l - rmv Rg x y w l) ≤
      4 * (64 * δ ^ 2 * (eNorm x * eNorm y * eNorm w)) := by
    have h0 := rmv_diff_le Rp Rg δ hδ x y w 0
    have h1 := rmv_diff_le Rp Rg δ hδ x y w 1
    have h2 := rmv_diff_le Rp Rg δ hδ x y w 2
    have h3 := rmv_diff_le Rp Rg δ hδ x y w 3
    have e : eNorm (fun l => rmv Rp x y w l - rmv Rg x y w l) =
        (rmv Rp x y w 0 - rmv Rg x y w 0) ^ 2 + (rmv Rp x y w 1 - rmv Rg x y w 1) ^ 2 +
        (rmv Rp x y w 2 - rmv Rg x y w 2) ^ 2 + (rmv Rp x y w 3 - rmv Rg x y w 3) ^ 2 := by
      unfold eNorm
      simp only [Fin.sum_univ_four]
    rw [e]
    linarith
  have hΔK := QF_le G K hK (fun l => rmv Rp x y w l - rmv Rg x y w l)
  have hExyw : eNorm x * eNorm y * eNorm w ≤ (t / 8) ^ 3 * (QF G x * QF G y * QF G w) := by
    have a1 := hE x; have a2 := hE y; have a3 := hE w
    have n1 := eNorm_nonneg x; have n2 := eNorm_nonneg y; have n3 := eNorm_nonneg w
    have c1 : 0 ≤ t / 8 * QF G x := mul_nonneg (by positivity) (hQGnn x)
    have c2 : 0 ≤ t / 8 * QF G y := mul_nonneg (by positivity) (hQGnn y)
    have := mul_le_mul (mul_le_mul a1 a2 n2 c1) a3 n3 (mul_nonneg c1 c2)
    calc eNorm x * eNorm y * eNorm w ≤ (t / 8 * QF G x) * (t / 8 * QF G y) * (t / 8 * QF G w) := this
      _ = _ := by ring
  have hKd : K * δ ^ 2 * t ^ 3 ≤ (t ^ 6)⁻¹ := by
    have e : K * δ ^ 2 * t ^ 3 = (K * δ ^ 2 * t ^ 9) * (t ^ 6)⁻¹ := by field_simp
    rw [e]
    calc (K * δ ^ 2 * t ^ 9) * (t ^ 6)⁻¹ ≤ 1 * (t ^ 6)⁻¹ :=
          mul_le_mul_of_nonneg_right hKδ (by positivity)
      _ = _ := one_mul _
  have hA0 : 0 ≤ QF G x * QF G y * QF G w := mul_nonneg (mul_nonneg (hQGnn x) (hQGnn y)) (hQGnn w)
  have hQΔ : QF G (fun l => rmv Rp x y w l - rmv Rg x y w l) ≤
      2 * (t ^ 6)⁻¹ * (QF G x * QF G y * QF G w) := by
    have s1 : QF G (fun l => rmv Rp x y w l - rmv Rg x y w l) ≤
        K * (4 * (4 * (64 * δ ^ 2 * (eNorm x * eNorm y * eNorm w)))) :=
      hΔK.trans (mul_le_mul_of_nonneg_left (by linarith) hK0)
    have s2 : K * (4 * (4 * (64 * δ ^ 2 * (eNorm x * eNorm y * eNorm w)))) ≤
        K * (4 * (4 * (64 * δ ^ 2 * ((t / 8) ^ 3 * (QF G x * QF G y * QF G w))))) := by
      refine mul_le_mul_of_nonneg_left ?_ hK0
      have := mul_le_mul_of_nonneg_left hExyw (show 0 ≤ 4 * (4 * (64 * δ ^ 2)) by positivity)
      linarith
    have s3 : K * (4 * (4 * (64 * δ ^ 2 * ((t / 8) ^ 3 * (QF G x * QF G y * QF G w))))) =
        2 * (K * δ ^ 2 * t ^ 3) * (QF G x * QF G y * QF G w) := by ring
    have s4 : 2 * (K * δ ^ 2 * t ^ 3) * (QF G x * QF G y * QF G w) ≤
        2 * (t ^ 6)⁻¹ * (QF G x * QF G y * QF G w) :=
      mul_le_mul_of_nonneg_right (by linarith) hA0
    linarith
  have hpar : QF G (rmv Rp x y w) ≤ 2 * QF G (rmv Rg x y w) +
      2 * QF G (fun l => rmv Rp x y w l - rmv Rg x y w l) := by
    have := QF_add_le G (rmv Rg x y w) (fun l => rmv Rp x y w l - rmv Rg x y w l) (hQGnn _)
    have e : (rmv Rg x y w + fun l => rmv Rp x y w l - rmv Rg x y w l) = rmv Rp x y w := by
      funext l; simp
    rwa [e] at this
  have hm := hmodel x y w
  have hAB : QF G x * QF G y * QF G w ≤ 8 * (QF P x * QF P y * QF P w) := by
    have p1 := (hPG x).1; have p2 := (hPG y).1; have p3 := (hPG w).1
    have := mul_le_mul (mul_le_mul p1 p2 (hQGnn y) (by linarith [hQPnn x])) p3 (hQGnn w)
      (by nlinarith [hQPnn x, hQPnn y])
    nlinarith
  have hi : (0 : ℝ) ≤ (t ^ 6)⁻¹ := by positivity
  calc QF P (rmv Rp x y w) ≤ 2 * QF G (rmv Rp x y w) := (hPG _).2
    _ ≤ 2 * (2 * QF G (rmv Rg x y w) + 2 * QF G (fun l => rmv Rp x y w l - rmv Rg x y w l)) := by linarith
    _ ≤ 2 * (2 * (C2 ^ 2 * (t ^ 6)⁻¹ * (QF G x * QF G y * QF G w)) +
          2 * (2 * (t ^ 6)⁻¹ * (QF G x * QF G y * QF G w))) := by linarith
    _ = (4 * C2 ^ 2 + 8) * (t ^ 6)⁻¹ * (QF G x * QF G y * QF G w) := by ring
    _ ≤ (4 * C2 ^ 2 + 8) * (t ^ 6)⁻¹ * (8 * (QF P x * QF P y * QF P w)) :=
        mul_le_mul_of_nonneg_left hAB (by positivity)
    _ = _ := by ring

end EinsteinSmallDiameter.Construction.AHEndAux
