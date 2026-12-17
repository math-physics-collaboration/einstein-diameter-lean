import EinsteinSmallDiameter.AHBuild.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Helpers for `MuSmooth.lean`, file 1: `lamTopOfDet` (the top root of `x³ − x/2 = d`) and `mdet`

Specification, uniqueness, smoothness (inverse function theorem, template `AHClassical.ellInv_contDiffOn`),
`3λ² − ½ > 0`, smoothness of `mdet`, of `S ↦ lamTopOfDet (mdet S)` and of `muOfS`, and `μ < 1`.
Helpers in the namespace `MuSmoothAux1`. Throughout `c = 1/√6`, `c² = 1/6`, `−1/(3√6) = −c/3`.
-/

open scoped ContDiff Topology
open Filter

namespace EinsteinSmallDiameter.AHBuild.MuSmoothAux1

theorem c_pos : 0 < 1 / Real.sqrt 6 := by positivity

theorem c_sq : (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num

theorem bnd_eq : -1 / (3 * Real.sqrt 6) = -(1 / Real.sqrt 6) / 3 := by
  have : Real.sqrt 6 ≠ 0 := by positivity
  field_simp

/-- `x ↦ x³ − x/2` exceeds its value `−c/3` at `c` for `x > c`. -/
theorem f_gt {x : ℝ} (hx : 1 / Real.sqrt 6 < x) : -(1 / Real.sqrt 6) / 3 < x ^ 3 - x / 2 := by
  have hc := c_pos
  have hc2 := c_sq
  set c := 1 / Real.sqrt 6
  have h1 : x ^ 3 - x / 2 - (-c / 3) = (x - c) * (x ^ 2 + x * c + c ^ 2 - 1 / 2) := by
    linear_combination c * hc2
  have h2 : 0 < x ^ 2 + x * c + c ^ 2 - 1 / 2 := by nlinarith
  nlinarith

/-- Strict injectivity of `x ↦ x³ − x/2` on `(c, ∞)`. -/
theorem f_inj {x y : ℝ} (hx : 1 / Real.sqrt 6 < x) (hy : 1 / Real.sqrt 6 < y)
    (h : x ^ 3 - x / 2 = y ^ 3 - y / 2) : x = y := by
  have hc := c_pos
  have hc2 := c_sq
  set c := 1 / Real.sqrt 6
  have h1 : (x - y) * (x ^ 2 + x * y + y ^ 2 - 1 / 2) = 0 := by linear_combination h
  have h2 : 0 < x ^ 2 + x * y + y ^ 2 - 1 / 2 := by nlinarith [mul_lt_mul'' hx hy hc.le hc.le]
  rcases mul_eq_zero.1 h1 with h3 | h3
  · linarith
  · linarith

theorem exists_root {d : ℝ} (hd : -1 / (3 * Real.sqrt 6) < d) :
    ∃ x : ℝ, 1 / Real.sqrt 6 < x ∧ x ^ 3 - x / 2 = d := by
  rw [bnd_eq] at hd
  have hc := c_pos
  have hc2 := c_sq
  set c := 1 / Real.sqrt 6
  have hc1 : c < 1 := by nlinarith
  set M : ℝ := 2 + 2 * |d|
  have hM : c ≤ M := by have := abs_nonneg d; linarith
  have hfc : c ^ 3 - c / 2 = -c / 3 := by linear_combination c * hc2
  have hfM : d ≤ M ^ 3 - M / 2 := by
    have h0 := abs_nonneg d
    have h1 := le_abs_self d
    have hM2 : 2 ≤ M := by linarith
    nlinarith [mul_le_mul hM2 hM2 (by norm_num) (by linarith)]
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - x / 2) (Set.Icc c M) := by fun_prop
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hM hcont ⟨by rw [hfc]; linarith, hfM⟩
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hfx⟩
  rintro rfl
  simp only at hfx
  linarith

theorem spec {d : ℝ} (hd : -1 / (3 * Real.sqrt 6) < d) :
    1 / Real.sqrt 6 < lamTopOfDet d ∧ lamTopOfDet d ^ 3 - lamTopOfDet d / 2 = d := by
  have h := exists_root hd
  unfold lamTopOfDet
  rw [dite_cond_eq_true (eq_true h)]
  exact h.choose_spec

theorem unique {d x : ℝ} (hx : 1 / Real.sqrt 6 < x) (hxd : x ^ 3 - x / 2 = d) :
    lamTopOfDet d = x := by
  have hd : -1 / (3 * Real.sqrt 6) < d := by rw [bnd_eq, ← hxd]; exact f_gt hx
  obtain ⟨h1, h2⟩ := spec hd
  exact f_inj h1 hx (h2.trans hxd.symm)

/-- `lamTopOfDet d = 0` when there is no root (`d ≤ −1/(3√6)`). -/
theorem eq_zero_of_le {d : ℝ} (hd : d ≤ -1 / (3 * Real.sqrt 6)) : lamTopOfDet d = 0 := by
  have h : ¬ ∃ x : ℝ, 1 / Real.sqrt 6 < x ∧ x ^ 3 - x / 2 = d := by
    rintro ⟨x, hx, hxd⟩
    have := f_gt hx
    rw [bnd_eq] at hd
    linarith
  unfold lamTopOfDet
  rw [dite_cond_eq_false (eq_false h)]

theorem denom_pos {d : ℝ} (hd : -1 / (3 * Real.sqrt 6) < d) :
    0 < 3 * lamTopOfDet d ^ 2 - 1 / 2 := by
  have h := (spec hd).1
  have hc := c_pos
  have hc2 := c_sq
  nlinarith [mul_lt_mul'' h h hc.le hc.le]

theorem contDiffOn_lam :
    ContDiffOn ℝ ∞ lamTopOfDet (Set.Ioi (-1 / (3 * Real.sqrt 6))) := by
  intro t₀ ht₀
  obtain ⟨hk₀, hkt₀⟩ := spec ht₀
  have hU : Set.Ioi (1 / Real.sqrt 6) ∈ 𝓝 (lamTopOfDet t₀) := isOpen_Ioi.mem_nhds hk₀
  have hf : ContDiffAt ℝ ∞ (fun x : ℝ => x ^ 3 - x / 2) (lamTopOfDet t₀) := by
    have : ContDiff ℝ ∞ (fun x : ℝ => x ^ 3 - x / 2) := by fun_prop
    exact this.contDiffAt
  set d : ℝ := 3 * lamTopOfDet t₀ ^ 2 - 1 / 2 with hd_def
  have hd : HasDerivAt (fun x : ℝ => x ^ 3 - x / 2) d (lamTopOfDet t₀) := by
    have := (hasDerivAt_pow 3 (lamTopOfDet t₀)).sub ((hasDerivAt_id (lamTopOfDet t₀)).div_const 2)
    convert this using 1
    rfl
  have hdpos : 0 < d := denom_pos ht₀
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hstrict : HasStrictDerivAt (fun x : ℝ => x ^ 3 - x / 2) d (lamTopOfDet t₀) :=
    hf.hasStrictDerivAt hd hn
  have hF := (hstrict.hasStrictFDerivAt_equiv hdpos.ne').hasFDerivAt
  have hg := hf.to_localInverse hF hn
  have hgk := hf.localInverse_apply_image hF hn
  have hright := (hf.hasStrictFDerivAt hF hn).eventually_right_inverse
  simp only [hkt₀] at hg hgk hright
  have hgmem : ∀ᶠ y in 𝓝 t₀, hf.localInverse hF hn y ∈ Set.Ioi (1 / Real.sqrt 6) := by
    have hc := hg.continuousAt
    rw [← hgk] at hU
    exact hc.preimage_mem_nhds hU
  have heq : lamTopOfDet =ᶠ[𝓝 t₀] hf.localInverse hF hn := by
    filter_upwards [hright, hgmem] with y h1 h2
    exact unique h2 h1
  exact (hg.congr_of_eventuallyEq heq).contDiffWithinAt

theorem mdet_eq (A : M3) : mdet A = A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
    - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1
    - A 0 2 * A 1 1 * A 2 0 := by
  unfold mdet
  rw [Matrix.det_fin_three]
  rfl

theorem mdet_contDiff : ContDiff ℝ ∞ mdet := by
  have h : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun A : M3 => A i j) := fun i j => contDiff_apply_apply ℝ i j
  have : mdet = fun A : M3 => A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
      - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1
      - A 0 2 * A 1 1 * A 2 0 := funext mdet_eq
  rw [this]
  exact (((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
    (((h 0 2).mul (h 1 0)).mul (h 2 1))).sub (((h 0 2).mul (h 1 1)).mul (h 2 0))

theorem lam_mdet_contDiffAt {S : M3} (hS : -1 / (3 * Real.sqrt 6) < mdet S) :
    ContDiffAt ℝ ∞ (fun S' : M3 => lamTopOfDet (mdet S')) S :=
  (contDiffOn_lam.contDiffAt (isOpen_Ioi.mem_nhds hS)).comp S mdet_contDiff.contDiffAt

theorem muOfS_contDiffAt {S : M3} (hS : -1 / (3 * Real.sqrt 6) < mdet S) :
    ContDiffAt ℝ ∞ muOfS S := by
  have h := lam_mdet_contDiffAt hS
  have : muOfS = fun S' : M3 => 4 / 3 - 2 * lamTopOfDet (mdet S') ^ 2 := rfl
  rw [this]
  exact contDiffAt_const.sub (contDiffAt_const.mul (h.pow 2))

theorem muOfS_lt_one {S : M3} (hd : -1 / (3 * Real.sqrt 6) < mdet S) : muOfS S < 1 := by
  have h := (spec hd).1
  have hc := c_pos
  have hc2 := c_sq
  unfold muOfS
  nlinarith [mul_lt_mul'' h h hc.le hc.le]

end EinsteinSmallDiameter.AHBuild.MuSmoothAux1
