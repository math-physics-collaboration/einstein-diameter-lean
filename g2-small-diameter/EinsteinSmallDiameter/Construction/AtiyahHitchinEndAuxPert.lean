import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxModelPoly
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxLapForm
import Mathlib.Tactic.NoncommRing


/-!
# Perturbation of the coordinate Laplacian (helper file for `coordLap_close`)

Matrix lemmas (a small perturbation of a matrix with controlled inverse stays invertible with controlled inverse and
positive determinant), the `Near` calculus for `lapExpr`, and `lap_perturb`: if the coefficients `P` of a metric are
exponentially close to the model `GTN` together with their first derivatives, then `coordLap P f - coordLap GTN f`
is exponentially small (for `f` with `DPoly` gradient).
-/

open scoped ContDiff ComplexConjugate Matrix

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- A matrix `B` with inverse entries `≤ g` perturbed by `E` with entries `≤ ε`, `16 g ε ≤ 1/2`, stays invertible. -/
theorem isUnit_det_add_of_small (B E : Matrix (Fin 4) (Fin 4) ℝ) (g ε : ℝ) (hB : IsUnit B.det)
    (hg : ∀ a b, |B⁻¹ a b| ≤ g) (hε : ∀ a b, |E a b| ≤ ε) (h : 16 * g * ε ≤ 1 / 2) :
    IsUnit (B + E).det := by
  have hg0 : 0 ≤ g := (abs_nonneg _).trans (hg 0 0)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 0)
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  set u : Fin 4 → ℝ := v - w with hu
  have h0 : (B + E).mulVec u = 0 := by
    rw [hu, Matrix.mulVec_sub, hvw, sub_self]
  have h1 : B.mulVec u = -(E.mulVec u) := by
    have := h0; rw [Matrix.add_mulVec] at this; exact eq_neg_of_add_eq_zero_left this
  have h2 : u = -(B⁻¹.mulVec (E.mulVec u)) := by
    have : B⁻¹.mulVec (B.mulVec u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]
    calc u = B⁻¹.mulVec (B.mulVec u) := this.symm
      _ = B⁻¹.mulVec (-(E.mulVec u)) := by rw [h1]
      _ = _ := Matrix.mulVec_neg _ _
  -- sup norm of u
  obtain ⟨a0, -, ha0⟩ := Finset.exists_max_image Finset.univ (fun a : Fin 4 => |u a|) ⟨0, Finset.mem_univ _⟩
  set m := |u a0| with hm
  have hEu : ∀ k, |(E.mulVec u) k| ≤ 4 * ε * m := by
    intro k
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ l, E k l * u l| ≤ ∑ l, |E k l * u l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin 4, ε * m := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul (hε k l) (ha0 l (Finset.mem_univ _)) (abs_nonneg _) hε0
      _ = 4 * ε * m := by simp; ring
  have hum : m ≤ 16 * g * ε * m := by
    have e1 : u a0 = -(∑ k, B⁻¹ a0 k * (E.mulVec u) k) := by
      have := congrFun h2 a0
      rw [Pi.neg_apply] at this
      exact this
    have hb : |∑ k, B⁻¹ a0 k * (E.mulVec u) k| ≤ 16 * g * ε * m := by
      calc |∑ k, B⁻¹ a0 k * (E.mulVec u) k| ≤ ∑ k, |B⁻¹ a0 k * (E.mulVec u) k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 4, g * (4 * ε * m) := Finset.sum_le_sum fun k _ => by
            rw [abs_mul]; exact mul_le_mul (hg a0 k) (hEu k) (abs_nonneg _) hg0
        _ = 16 * g * ε * m := by simp; ring
    calc m = |u a0| := hm
      _ = |∑ k, B⁻¹ a0 k * (E.mulVec u) k| := by rw [e1, abs_neg]
      _ ≤ _ := hb
  have hm0 : 0 ≤ m := abs_nonneg _
  have hmz : m = 0 := by
    have : 16 * g * ε * m ≤ 1 / 2 * m := mul_le_mul_of_nonneg_right h hm0
    linarith
  have : u = 0 := by
    funext a
    have := ha0 a (Finset.mem_univ _)
    rw [hmz] at this
    simpa using abs_nonpos_iff.1 this
  exact sub_eq_zero.1 this

/-- Resolvent identity: `A⁻¹ - B⁻¹ = - A⁻¹ E B⁻¹` for `A = B + E`. -/
theorem inv_add_sub_inv (B E : Matrix (Fin 4) (Fin 4) ℝ) (hB : IsUnit B.det) (hA : IsUnit (B + E).det) :
    (B + E)⁻¹ - B⁻¹ = -((B + E)⁻¹ * E * B⁻¹) := by
  have h1 : (B + E)⁻¹ * (B + E) = 1 := Matrix.nonsing_inv_mul _ hA
  have h2 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hB
  calc (B + E)⁻¹ - B⁻¹ = (B + E)⁻¹ * (B * B⁻¹) - ((B + E)⁻¹ * (B + E)) * B⁻¹ := by
        rw [h1, h2]; simp
    _ = -((B + E)⁻¹ * E * B⁻¹) := by
        noncomm_ring

/-- The inverse of the perturbed matrix has entries `≤ 2 g`. -/
theorem inv_add_entry_le (B E : Matrix (Fin 4) (Fin 4) ℝ) (g ε : ℝ) (hB : IsUnit B.det)
    (hg : ∀ a b, |B⁻¹ a b| ≤ g) (hε : ∀ a b, |E a b| ≤ ε) (h : 16 * g * ε ≤ 1 / 2) :
    ∀ a b, |(B + E)⁻¹ a b| ≤ 2 * g := by
  have hg0 : 0 ≤ g := (abs_nonneg _).trans (hg 0 0)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 0)
  have hA := isUnit_det_add_of_small B E g ε hB hg hε h
  have hid := inv_add_sub_inv B E hB hA
  set Q := (B + E)⁻¹ with hQ
  obtain ⟨p0, -, hp0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4 × Fin 4))
    (fun p => |Q p.1 p.2|) ⟨(0, 0), Finset.mem_univ _⟩
  set m := |Q p0.1 p0.2| with hm
  have hentry : ∀ a b, Q a b = B⁻¹ a b - ∑ k, ∑ l, Q a k * E k l * B⁻¹ l b := by
    intro a b
    have := congrFun (congrFun hid a) b
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at this
    have e : ∑ l, (∑ k, Q a k * E k l) * B⁻¹ l b = ∑ k, ∑ l, Q a k * E k l * B⁻¹ l b := by
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    rw [e] at this
    linarith
  have hb : m ≤ g + 16 * g * ε * m := by
    have h1 := hentry p0.1 p0.2
    have h2 : |∑ k, ∑ l, Q p0.1 k * E k l * B⁻¹ l p0.2| ≤ 16 * g * ε * m := by
      calc |∑ k, ∑ l, Q p0.1 k * E k l * B⁻¹ l p0.2|
          ≤ ∑ k, |∑ l, Q p0.1 k * E k l * B⁻¹ l p0.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 4, ∑ l : Fin 4, m * ε * g := Finset.sum_le_sum fun k _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => by
              rw [abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (hp0 (p0.1, k) (Finset.mem_univ _)) (hε k l) (abs_nonneg _)
                (abs_nonneg _)) (hg l p0.2) (abs_nonneg _) (by positivity))
        _ = 16 * g * ε * m := by simp; ring
    calc m = |Q p0.1 p0.2| := hm
      _ = |B⁻¹ p0.1 p0.2 - ∑ k, ∑ l, Q p0.1 k * E k l * B⁻¹ l p0.2| := by rw [← hentry]
      _ ≤ |B⁻¹ p0.1 p0.2| + |∑ k, ∑ l, Q p0.1 k * E k l * B⁻¹ l p0.2| := abs_sub _ _
      _ ≤ g + 16 * g * ε * m := add_le_add (hg _ _) h2
  have hm0 : 0 ≤ m := abs_nonneg _
  have : m ≤ 2 * g := by
    have : 16 * g * ε * m ≤ 1 / 2 * m := mul_le_mul_of_nonneg_right h hm0
    linarith
  intro a b
  exact (hp0 (a, b) (Finset.mem_univ _)).trans this

/-- Positivity of the determinant is preserved. -/
theorem det_add_pos (B E : Matrix (Fin 4) (Fin 4) ℝ) (g ε : ℝ) (hB : 0 < B.det)
    (hg : ∀ a b, |B⁻¹ a b| ≤ g) (hε : ∀ a b, |E a b| ≤ ε) (h : 16 * g * ε ≤ 1 / 2) :
    0 < (B + E).det := by
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.2 hB.ne'
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 0)
  by_contra hneg
  push Not at hneg
  have hcont : Continuous fun s : ℝ => (B + s • E).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc ((B + (1:ℝ) • E).det) ((B + (0:ℝ) • E).det) by
      constructor
      · simpa using hneg
      · simpa using hB.le)
  have hEs : ∀ a b, |(s • E) a b| ≤ ε := by
    intro a b
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]
    rw [abs_of_nonneg hs.1]
    calc s * |E a b| ≤ 1 * ε := mul_le_mul hs.2 (hε a b) (abs_nonneg _) zero_le_one
      _ = ε := one_mul _
  have := isUnit_det_add_of_small B (s • E) g ε hBu hg hEs h
  have hs0' : (B + s • E).det = 0 := hs0
  rw [hs0'] at this
  simp at this


theorem near_lapExpr {c T : ℝ} (hc : 0 ≤ c) (hT : 1 ≤ T) (q q' : Fin 4 → Fin 4 → C2 → ℝ)
    (d d' : Fin 4 → Fin 4 → Fin 4 → C2 → ℝ) (h : Fin 4 → C2 → ℝ) (H' : Fin 4 → Fin 4 → C2 → ℝ)
    (hq : ∀ a b, Near c T (q a b) (q' a b)) (hd : ∀ i a b, Near c T (d i a b) (d' i a b))
    (hh : ∀ j, PolyB T (h j)) (hH : ∀ i j, PolyB T (H' i j)) :
    Near c T (fun z => lapExpr (fun a b => q a b z) (fun i a b => d i a b z) (fun j => h j z)
        (fun i j => H' i j z))
      (fun z => lapExpr (fun a b => q' a b z) (fun i a b => d' i a b z) (fun j => h j z)
        (fun i j => H' i j z)) := by
  unfold lapExpr
  refine Near.sum hc hT _ fun i _ => ?_
  have hN1 : Near c T (fun z => ∑ k : Fin 4, ∑ l : Fin 4, q k l z * d i l k z)
      (fun z => ∑ k : Fin 4, ∑ l : Fin 4, q' k l z * d' i l k z) :=
    Near.sum hc hT _ fun k _ => Near.sum hc hT _ fun l _ => (hq k l).mul hc hT (hd i l k)
  have hN2 : Near c T (fun z => ∑ j : Fin 4, q i j z * h j z) (fun z => ∑ j : Fin 4, q' i j z * h j z) :=
    Near.sum hc hT _ fun j _ => (hq i j).mul hc hT (Near.refl (hh j))
  have hN3 : Near c T (fun z => ∑ k : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4, q i k z * d i k l z * q l m z * h m z)
      (fun z => ∑ k : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4, q' i k z * d' i k l z * q' l m z * h m z) :=
    Near.sum hc hT _ fun k _ => Near.sum hc hT _ fun l _ => Near.sum hc hT _ fun m _ =>
      ((((hq i k).mul hc hT (hd i k l)).mul hc hT (hq l m)).mul hc hT (Near.refl (hh m)))
  have hN4 : Near c T (fun z => ∑ j : Fin 4, q i j z * H' i j z) (fun z => ∑ j : Fin 4, q' i j z * H' i j z) :=
    Near.sum hc hT _ fun j _ => (hq i j).mul hc hT (Near.refl (hH i j))
  exact ((((Near.const c T (1 / 2)).mul hc hT hN1).mul hc hT hN2).sub hT hN3).add hT hN4


theorem ExpS.congr {c T : ℝ} {φ ψ : C2 → ℝ} (h : ∀ z, T < sqNorm z → φ z = ψ z) (hφ : ExpS c T φ) :
    ExpS c T ψ := by
  obtain ⟨C, N, hC⟩ := hφ
  exact ⟨C, N, fun z hz => by rw [← h z hz]; exact hC z hz⟩

theorem PolyB.abs {T : ℝ} {φ : C2 → ℝ} (h : PolyB T φ) : PolyB T (fun z => |φ z|) := by
  obtain ⟨C, N, hC⟩ := h
  exact ⟨C, N, fun z hz => by simpa using hC z hz⟩

theorem ExpS.abs {c T : ℝ} {φ : C2 → ℝ} (h : ExpS c T φ) : ExpS c T (fun z => |φ z|) := by
  obtain ⟨C, N, hC⟩ := h
  exact ⟨C, N, fun z hz => by simpa using hC z hz⟩

theorem entry_le_sum (M : Fin 4 → Fin 4 → ℝ) (a b : Fin 4) : |M a b| ≤ ∑ a, ∑ b, |M a b| :=
  (Finset.single_le_sum (f := fun b => |M a b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, |M a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ a))

/-- **Perturbation of the coordinate Laplacian.** -/
theorem lap_perturb {c T0 : ℝ} (hc : 0 < c) (hT0 : 3 ≤ T0) (P : C2 → Fin 4 → Fin 4 → ℝ) (f : C2 → ℝ)
    (hPd : ∀ z, T0 < sqNorm z → ∀ a b, DifferentiableAt ℝ (fun w => P w a b) z)
    (hE0 : ∀ a b, ExpS c T0 (fun z => P z a b - GTN z a b))
    (hE1 : ∀ i a b, ExpS c T0 (fun z => fderiv ℝ (fun w => P w a b) z (basis i) -
      fderiv ℝ (fun w => GTN w a b) z (basis i)))
    (hh : ∀ j, DPoly T0 (fun w => fderiv ℝ f w (basis j))) :
    ∃ T1, T0 ≤ T1 ∧ ExpS c T1 (fun z => coordLap P f z - coordLap GTN f z) := by
  have hT1 : (1:ℝ) ≤ T0 := by linarith
  have hc0 : 0 ≤ c := hc.le
  -- bounding functions
  set gF : C2 → ℝ := fun z => ∑ a : Fin 4, ∑ b : Fin 4, |(Matrix.of (GTN z))⁻¹ a b| with hgF
  set eF : C2 → ℝ := fun z => ∑ a : Fin 4, ∑ b : Fin 4, |P z a b - GTN z a b| with heF
  have hgP : PolyB T0 gF := PolyB.sum hT1 _ fun a _ => PolyB.sum hT1 _ fun b _ => (PolyB.ginv hT0 a b).abs
  have heE : ExpS c T0 eF := ExpS.sum hT1 _ fun a _ => ExpS.sum hT1 _ fun b _ => (hE0 a b).abs
  have hφ : ExpS c T0 (fun z => 16 * gF z * eF z) :=
    (((PolyB.const T0 16).mul hgP).mul_expS heE)
  obtain ⟨T1, hT1le, hsmall⟩ := hφ.small hc hT1 (δ := 1 / 2) (by norm_num)
  have hT1' : (1:ℝ) ≤ T1 := le_trans hT1 hT1le
  refine ⟨T1, hT1le, ?_⟩
  -- the pointwise facts for t > T1
  have hdetB : ∀ z, T1 < sqNorm z → 0 < (Matrix.of (GTN z)).det := fun z hz => by
    rw [GTN_det z (by linarith)]
    have : sqNorm z - 2 ≠ 0 := by linarith
    positivity
  have hsm : ∀ z, T1 < sqNorm z → 16 * gF z * eF z ≤ 1 / 2 := fun z hz => by
    have := hsmall z hz
    exact (le_abs_self _).trans this
  have hdetA : ∀ z, T1 < sqNorm z → 0 < (Matrix.of (P z)).det := by
    intro z hz
    have := det_add_pos (Matrix.of (GTN z)) (Matrix.of fun a b => P z a b - GTN z a b) (gF z) (eF z)
      (hdetB z hz) (fun a b => entry_le_sum (fun a b => (Matrix.of (GTN z))⁻¹ a b) a b)
      (fun a b => entry_le_sum (fun a b => P z a b - GTN z a b) a b) (hsm z hz)
    convert this using 2
    ext a b; simp
  have hinvA : ∀ z, T1 < sqNorm z → ∀ a b, |(Matrix.of (P z))⁻¹ a b| ≤ 2 * gF z := by
    intro z hz a b
    have := inv_add_entry_le (Matrix.of (GTN z)) (Matrix.of fun a b => P z a b - GTN z a b) (gF z) (eF z)
      (isUnit_iff_ne_zero.2 (hdetB z hz).ne')
      (fun a b => entry_le_sum (fun a b => (Matrix.of (GTN z))⁻¹ a b) a b)
      (fun a b => entry_le_sum (fun a b => P z a b - GTN z a b) a b) (hsm z hz) a b
    have e : Matrix.of (GTN z) + Matrix.of (fun a b => P z a b - GTN z a b) = Matrix.of (P z) := by
      ext a b; simp
    rwa [e] at this
  have hgT : PolyB T0 gF := hgP
  set qA : Fin 4 → Fin 4 → C2 → ℝ := fun a b z => (Matrix.of (P z))⁻¹ a b with hqAdef
  set qB : Fin 4 → Fin 4 → C2 → ℝ := fun a b z => (Matrix.of (GTN z))⁻¹ a b with hqBdef
  have hqA : ∀ a b, PolyB T1 (qA a b) := by
    intro a b
    obtain ⟨C, N, hC⟩ := hgT
    refine ⟨2 * C, N, fun z hz => ?_⟩
    have h1 := hinvA z hz a b
    have h2 : gF z ≤ C * (2 * sqNorm z) ^ N := (le_abs_self _).trans (hC z (lt_of_le_of_lt hT1le hz))
    show |(Matrix.of (P z))⁻¹ a b| ≤ _
    linarith
  have hqB : ∀ a b, PolyB T1 (qB a b) := fun a b => (PolyB.ginv hT0 a b).mono hT1le
  have hqdiff : ∀ a b, ExpS c T1 (fun z => qA a b z - qB a b z) := by
    intro a b
    have hterm : ∀ k l, ExpS c T1 (fun z => (qA a k z * qB l b z) * (P z k l - GTN z k l)) := fun k l =>
      ((hqA a k).mul (hqB l b)).mul_expS ((hE0 k l).mono hT1le)
    have hsum : ExpS c T1 (fun z => -∑ k : Fin 4, ∑ l : Fin 4, (qA a k z * qB l b z) * (P z k l - GTN z k l)) :=
      (ExpS.sum hT1' _ fun k _ => ExpS.sum hT1' _ fun l _ => hterm k l).neg
    refine ExpS.congr (fun z hz => ?_) hsum
    have hid := inv_add_sub_inv (Matrix.of (GTN z)) (Matrix.of fun a b => P z a b - GTN z a b)
      (isUnit_iff_ne_zero.2 (hdetB z hz).ne') (by
        have e : Matrix.of (GTN z) + Matrix.of (fun a b => P z a b - GTN z a b) = Matrix.of (P z) := by
          ext a b; simp
        rw [e]; exact isUnit_iff_ne_zero.2 (hdetA z hz).ne')
    have e : Matrix.of (GTN z) + Matrix.of (fun a b => P z a b - GTN z a b) = Matrix.of (P z) := by
      ext a b; simp
    rw [e] at hid
    have := congrFun (congrFun hid a) b
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at this
    have e2 : ∑ l, (∑ k, (Matrix.of (P z))⁻¹ a k * (Matrix.of fun a b => P z a b - GTN z a b) k l) *
        (Matrix.of (GTN z))⁻¹ l b = ∑ k, ∑ l, ((Matrix.of (P z))⁻¹ a k * (Matrix.of (GTN z))⁻¹ l b) *
          (P z k l - GTN z k l) := by
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [Matrix.of_apply]; ring
    have goal_eq : (Matrix.of (P z))⁻¹ a b - (Matrix.of (GTN z))⁻¹ a b = -∑ k : Fin 4, ∑ l : Fin 4,
        ((Matrix.of (P z))⁻¹ a k * (Matrix.of (GTN z))⁻¹ l b) * (P z k l - GTN z k l) := by
      rw [← e2]; exact this
    exact goal_eq.symm
  have hqnear : ∀ a b, Near c T1 (qA a b) (qB a b) := fun a b => ⟨hqA a b, hqB a b, hqdiff a b⟩
  set dA : Fin 4 → Fin 4 → Fin 4 → C2 → ℝ := fun i a b z => fderiv ℝ (fun w => P w a b) z (basis i) with hdA
  set dB : Fin 4 → Fin 4 → Fin 4 → C2 → ℝ := fun i a b z => fderiv ℝ (fun w => GTN w a b) z (basis i) with hdB
  have hdnear : ∀ i a b, Near c T1 (dA i a b) (dB i a b) := by
    intro i a b
    have hB : PolyB T1 (dB i a b) := ((DPoly.gtn hT0 a b).2.2 i).mono hT1le
    have hD : ExpS c T1 (fun z => dA i a b z - dB i a b z) := (hE1 i a b).mono hT1le
    refine ⟨?_, hB, hD⟩
    refine PolyB.congr (φ := fun z => dB i a b z + (dA i a b z - dB i a b z)) (fun z _ => by ring)
      (hB.add hT1' (hD.toPoly hc0))
  have hfpoly : ∀ j, PolyB T1 (fun z => fderiv ℝ f z (basis j)) := fun j => (hh j).poly.mono hT1le
  have hHpoly : ∀ i j, PolyB T1 (fun z => fderiv ℝ (fun w => fderiv ℝ f w (basis j)) z (basis i)) :=
    fun i j => ((hh j).2.2 i).mono hT1le
  have key := near_lapExpr hc0 hT1' qA qB dA dB (fun j z => fderiv ℝ f z (basis j))
    (fun i j z => fderiv ℝ (fun w => fderiv ℝ f w (basis j)) z (basis i)) hqnear hdnear hfpoly hHpoly
  refine ExpS.congr (fun z hz => ?_) key.2.2
  have hz0 : T0 < sqNorm z := lt_of_le_of_lt hT1le hz
  have hP1 := coordLap_formula P f z (hPd z hz0) (hdetA z hz) (fun j => (hh j).1 z hz0)
  have hP2 := coordLap_formula GTN f z (fun a b => (DPoly.gtn hT0 a b).1 z hz0) (hdetB z hz)
    (fun j => (hh j).1 z hz0)
  rw [hP1, hP2]

end EinsteinSmallDiameter.Construction.AHEndAux
