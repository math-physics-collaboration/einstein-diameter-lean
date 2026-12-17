import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Arsinh
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Generic potential theory for the approximate solution

Everything is dimensionless (unit scales); the dimensional statements follow by scaling
`X ↦ X/L_T` (array) and `x ↦ x/L_b` (base Green function), which multiplies `k`-th derivatives by
`L^{-k}`. Only the bounds stated here are used downstream (in the potentials lemma).

What the libraries provide: Mathlib has the Laplacian (`InnerProductSpace.laplacian`, notation `Δ`),
harmonic functions, Poisson summation (`Real.tsum_eq_tsum_fourier`,
`Real.tsum_eq_tsum_fourier_of_rpow_decay`), the Euler–Mascheroni constant
(`Real.eulerMascheroniConstant`), Fourier series on `AddCircle`. It has **no** modified Bessel function
`K₀` and no Green function of a torus; Tau Ceti has the Newtonian kernel (`newtonianKernel`).
The lemmas below avoid `K₀` as an object: its only use (decay of the oscillating
part of the array) is stated directly.
-/

open Real InnerProductSpace Laplacian Filter Topology Metric
open scoped InnerProductSpace

namespace EinsteinSmallDiameter
namespace Assembly
namespace Potentials

/-- The plane `ℝ²` and space `ℝ³` of the potentials. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The rectangular lattice `aℤ × bℤ` (base lattice `Λ_σ = 2L₂ℤ × 2L₃ℤ`, after scaling). -/
def rectLattice (a b : ℝ) : Set E2 := {x | ∃ m n : ℤ, x 0 = m * a ∧ x 1 = n * b}

/-- The unit vector `e_z` of `ℝ³` (the array direction). -/
noncomputable def ez : E3 := EuclideanSpace.single 2 1

/-- The charges of the unit array: `2j e_z`, `j ∈ ℤ`. -/
def charges : Set E3 := {X | ∃ j : ℤ, X = (2 * j : ℝ) • ez}

/-- **The array potential** at unit scale (with `ℓ = 1`, `g_s = 1`, without the
constant `−2γ_E`): `𝔥(X) = −2 (1/|X| + Σ_{j≥1} (1/|X − 2j e_z| + 1/|X + 2j e_z| − 1/j))`. -/
noncomputable def arrayPot (X : E3) : ℝ :=
  -2 * (1 / ‖X‖ + ∑' j : ℕ, (1 / ‖X - (2 * (j + 1) : ℝ) • ez‖ + 1 / ‖X + (2 * (j + 1) : ℝ) • ez‖ -
    1 / (j + 1 : ℝ)))

/-! ### Helper lemmas for the array potential -/

/-- `Y ↦ 1/‖Y − c‖` is harmonic at every `X ≠ c` (a multiple of the translated Newtonian kernel). -/
theorem harmonicAt_inv_norm_sub (c X : E3) (hX : X ≠ c) :
    HarmonicAt (fun Y : E3 => 1 / ‖Y - c‖) X := by
  have h := TauCeti.harmonicAt_newtonianKernel 3 (x := X - c) (sub_ne_zero.2 hX)
  have h2 := (TauCeti.harmonicAt_comp_sub_right_iff (f := TauCeti.newtonianKernel 3) (x := X) (a := c)).2 h
  set k : ℝ := (((3:ℕ):ℝ) * (((3:ℕ):ℝ) - 2) * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) with hk
  have hkpos : 0 < k := by
    have := Metric.measureReal_ball_pos (MeasureTheory.volume (α := EuclideanSpace ℝ (Fin 3))) (0 : EuclideanSpace ℝ (Fin 3)) one_pos
    rw [hk]; norm_num; exact this
  have h3 := h2.const_smul (c := k)
  refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun Y => ?_)).2 h3
  simp only [Pi.smul_apply, smul_eq_mul, TauCeti.newtonianKernel_def]
  have : (2 : ℝ) - ((3:ℕ):ℝ) = -1 := by norm_num
  rw [this, Real.rpow_neg_one, ← hk]
  field_simp

noncomputable def arrTerm (j : ℕ) (X : E3) : ℝ :=
  1 / ‖X - (2 * ((j:ℝ) + 1)) • ez‖ + 1 / ‖X + (2 * ((j:ℝ) + 1)) • ez‖ - 1 / ((j:ℝ) + 1)

theorem arrayPot_eq (X : E3) : arrayPot X = -2 * (1 / ‖X‖ + ∑' j : ℕ, arrTerm j X) := rfl

theorem norm_ez : ‖ez‖ = 1 := by simp [ez]

theorem inv_sub_le (a t R : ℝ) (ht : 0 < t) (hR : 0 ≤ R) (hRt : 2 * R ≤ t)
    (ha : |a - 2 * t| ≤ R) : |1 / a - 1 / (2 * t)| ≤ R / t ^ 2 := by
  have ha1 : 3 * t / 2 ≤ a := by
    have := (abs_le.1 ha).1
    linarith
  have ha0 : 0 < a := by linarith
  have h2t : (2 * t) ≠ 0 := by positivity
  have : 1 / a - 1 / (2 * t) = (2 * t - a) / (a * (2 * t)) := by field_simp
  rw [this, abs_div, abs_of_pos (mul_pos ha0 (by positivity : 0 < 2 * t)), abs_sub_comm]
  rw [div_le_div_iff₀ (mul_pos ha0 (by positivity)) (by positivity)]
  have : |a - 2 * t| * t ^ 2 ≤ R * t ^ 2 := by gcongr
  nlinarith [mul_pos ha0 ht, abs_nonneg (a - 2 * t), sq_nonneg t, mul_nonneg hR (sq_nonneg t)]

theorem abs_norm_sub_ez_sub_le (X : E3) (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    |‖X - (s * (2 * t)) • ez‖ - 2 * t| ≤ ‖X‖ := by
  have h1 := abs_norm_sub_norm_le (X - (s * (2 * t)) • ez) (-((s * (2 * t)) • ez))
  have hn : ‖(s * (2 * t)) • ez‖ = 2 * t := by
    rw [norm_smul, norm_ez]; rcases hs with rfl | rfl <;> simp [abs_of_nonneg ht]
  simpa [hn] using h1

theorem abs_arrTerm_le (R : ℝ) (j : ℕ) (hj : 2 * R ≤ (j : ℝ) + 1) (X : E3) (hX : ‖X‖ ≤ R) :
    |arrTerm j X| ≤ 2 * R / ((j : ℝ) + 1) ^ 2 := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hX
  set t : ℝ := (j : ℝ) + 1 with ht
  have htp : 0 < t := by positivity
  have h1 := abs_norm_sub_ez_sub_le X t htp.le 1 (Or.inl rfl)
  have h2 := abs_norm_sub_ez_sub_le X t htp.le (-1) (Or.inr rfl)
  simp only [one_mul, neg_mul, neg_smul, sub_neg_eq_add] at h1 h2
  have e1 := inv_sub_le _ t R htp hR hj (h1.trans hX)
  have e2 := inv_sub_le _ t R htp hR hj (h2.trans hX)
  have : arrTerm j X = (1 / ‖X - (2 * t) • ez‖ - 1 / (2 * t)) + (1 / ‖X + (2 * t) • ez‖ - 1 / (2 * t)) := by
    unfold arrTerm; rw [← ht]; field_simp; ring
  rw [this]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ R / t ^ 2 + R / t ^ 2 := add_le_add e1 e2
    _ = _ := by ring

theorem abs_arrTerm_le_ball (j : ℕ) (X : E3) (hX : ‖X‖ ≤ 3 / 2) :
    |arrTerm j X| ≤ 20 / ((j : ℝ) + 1) ^ 2 := by
  by_cases hj : 3 ≤ (j : ℝ) + 1
  · have := abs_arrTerm_le (3 / 2) j (by linarith) X hX
    refine this.trans ?_
    have hp : 0 < ((j : ℝ) + 1) ^ 2 := by positivity
    gcongr; norm_num
  · have hj' : j ≤ 1 := by
      by_contra h; push Not at h
      have : (2 : ℝ) ≤ j := by exact_mod_cast h
      linarith
    have h1 := abs_norm_sub_ez_sub_le X ((j:ℝ)+1) (by positivity) 1 (Or.inl rfl)
    have h2 := abs_norm_sub_ez_sub_le X ((j:ℝ)+1) (by positivity) (-1) (Or.inr rfl)
    simp only [one_mul, neg_mul, neg_smul, sub_neg_eq_add] at h1 h2
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have ha : 1 / 2 ≤ ‖X - (2 * ((j:ℝ)+1)) • ez‖ := by
      have := (abs_le.1 h1).1; linarith
    have hb : 1 / 2 ≤ ‖X + (2 * ((j:ℝ)+1)) • ez‖ := by
      have := (abs_le.1 h2).1; linarith
    have ia : 1 / ‖X - (2 * ((j:ℝ)+1)) • ez‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have ib : 1 / ‖X + (2 * ((j:ℝ)+1)) • ez‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have ic : 1 / ((j:ℝ)+1) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have pa : 0 ≤ 1 / ‖X - (2 * ((j:ℝ)+1)) • ez‖ := by positivity
    have pb : 0 ≤ 1 / ‖X + (2 * ((j:ℝ)+1)) • ez‖ := by positivity
    have pc : 0 ≤ 1 / ((j:ℝ)+1) := by positivity
    have h5 : |arrTerm j X| ≤ 5 := by
      unfold arrTerm; rw [abs_le]; constructor <;> linarith
    refine h5.trans ?_
    rw [le_div_iff₀ (by positivity)]
    interval_cases j <;> norm_num


/-- `Σ c/(j+1)²` converges. -/
theorem summable_inv_sq_succ (c : ℝ) : Summable fun j : ℕ => c / ((j : ℝ) + 1) ^ 2 := by
  have h : Summable fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  refine (h.mul_left c).congr fun j => ?_
  push_cast; ring

/-- Each term of the regularised image sum is harmonic away from its two poles. -/
theorem harmonicAt_arrTerm (j : ℕ) (X : E3) (h1 : X ≠ (2 * ((j:ℝ) + 1)) • ez)
    (h2 : X ≠ -((2 * ((j:ℝ) + 1)) • ez)) : HarmonicAt (arrTerm j) X := by
  have a := harmonicAt_inv_norm_sub ((2 * ((j:ℝ) + 1)) • ez) X h1
  have b := harmonicAt_inv_norm_sub (-((2 * ((j:ℝ) + 1)) • ez)) X h2
  have c : HarmonicAt (fun _ : E3 => 1 / ((j:ℝ) + 1)) X := harmonicAt_const _
  have e : arrTerm j = fun Y : E3 => (1 / ‖Y - (2 * ((j:ℝ) + 1)) • ez‖ +
      1 / ‖Y - -((2 * ((j:ℝ) + 1)) • ez)‖) - 1 / ((j:ℝ) + 1) := by
    funext Y; simp [arrTerm, sub_neg_eq_add]
  rw [e]
  exact (a.add b).sub c

/-- The partial sums of the regularised image sum converge locally uniformly (Weierstrass M-test with the bound `2R/(j+1)²` for `j+1 ≥ 2R`). -/
theorem tendstoLocallyUniformlyOn_arrTerm {U : Set E3} (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun (t : Finset ℕ) (X : E3) => ∑ n ∈ t, arrTerm n X)
      (fun X => ∑' n, arrTerm n X) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
  have hu := summable_inv_sq_succ (2 * (|R|))
  refine tendstoUniformlyOn_tsum_of_cofinite_eventually (s := K) hu ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (⌈2 * |R|⌉₊)] with j hj X hX
  have hXR : ‖X‖ ≤ |R| := (mem_closedBall_zero_iff.1 (hR hX)).trans (le_abs_self R)
  have h2 : 2 * |R| ≤ (j : ℝ) + 1 := by
    have := Nat.le_ceil (2 * |R|)
    have : (⌈2 * |R|⌉₊ : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  rw [Real.norm_eq_abs]
  exact abs_arrTerm_le _ j h2 X hXR

/-- The regularised image sum `Σ_j arrTerm j` is harmonic on every open set avoiding the poles (locally uniform limit of harmonic functions). -/
theorem harmonicOnNhd_arrSum {U : Set E3} (hU : IsOpen U)
    (hne : ∀ X ∈ U, ∀ j : ℕ, X ≠ (2 * ((j:ℝ) + 1)) • ez ∧ X ≠ -((2 * ((j:ℝ) + 1)) • ez)) :
    HarmonicOnNhd (fun X => ∑' j, arrTerm j X) U := by
  refine TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn (p := (atTop : Filter (Finset ℕ))) hU
    (Filter.Eventually.of_forall fun t => ?_) (tendstoLocallyUniformlyOn_arrTerm hU)
  intro X hX
  exact HarmonicAt.sum (u := t) (f := fun n => arrTerm n) (x := X)
    (fun n _ => harmonicAt_arrTerm n X (hne X hX n).1 (hne X hX n).2)

/-- `r ↦ r e_z` is an isometry `ℝ → ℝ³`. -/
theorem isometry_ray : Isometry (fun r : ℝ => r • ez) := by
  refine Isometry.of_dist_eq fun r s => ?_
  rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, norm_ez]; simp

/-- The set of charges is closed (image of `ℤ` under a closed embedding). -/
theorem isClosed_charges : IsClosed charges := by
  have h1 : Topology.IsClosedEmbedding (fun r : ℝ => r • ez) := isometry_ray.isClosedEmbedding
  have h2 : Topology.IsClosedEmbedding (fun j : ℤ => (2 : ℝ) * (j : ℝ)) :=
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isClosedEmbedding.comp Int.isClosedEmbedding_coe_real
  have h3 := (h1.comp h2).isClosed_range
  convert h3 using 1
  ext X
  simp [charges, eq_comm]

/-- A point that is not a charge differs from all the poles `±2(j+1)e_z`. -/
theorem ne_of_not_mem_charges {X : E3} (hX : X ∉ charges) (j : ℕ) :
    X ≠ (2 * ((j:ℝ) + 1)) • ez ∧ X ≠ -((2 * ((j:ℝ) + 1)) • ez) := by
  constructor
  · rintro rfl
    exact hX ⟨(j : ℤ) + 1, by push_cast; rfl⟩
  · rintro rfl
    refine hX ⟨-((j : ℤ) + 1), ?_⟩
    push_cast
    rw [← neg_smul]; congr 1; ring

/-- The origin is a charge. -/
theorem zero_mem_charges : (0 : E3) ∈ charges := ⟨0, by simp⟩

/-- `arrayPot` is harmonic on the complement of the charges. -/
theorem harmonicOnNhd_arrayPot : HarmonicOnNhd arrayPot chargesᶜ := by
  have hU : IsOpen chargesᶜ := isClosed_charges.isOpen_compl
  have hS := harmonicOnNhd_arrSum hU (fun X hX j => ne_of_not_mem_charges hX j)
  intro X hX
  have hX0 : X ≠ 0 := fun h => hX (h ▸ zero_mem_charges)
  have h1 := harmonicAt_inv_norm_sub 0 X hX0
  have h2 := ((h1.add (hS X hX)).const_smul (c := (-2 : ℝ)))
  refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun Y => ?_)).2 h2
  simp [arrayPot_eq]

/-- The regularised image sum converges at every point (terms are `O(1/j²)`). -/
theorem summable_arrTerm (X : E3) : Summable fun j => arrTerm j X := by
  have hu := summable_inv_sq_succ (2 * ‖X‖)
  refine Summable.of_norm_bounded_eventually hu ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (⌈2 * ‖X‖⌉₊)] with j hj
  have h2 : 2 * ‖X‖ ≤ (j : ℝ) + 1 := by
    have := Nat.le_ceil (2 * ‖X‖)
    have : (⌈2 * ‖X‖⌉₊ : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  rw [Real.norm_eq_abs]
  exact abs_arrTerm_le _ j h2 X le_rfl

/-- Telescoping identity for the shifted partial sums: `P_n(X+2e) − P_n(X) = 1/|X+2(n+1)e| − 1/|X−2ne|`. -/
theorem partial_diff (X : E3) (n : ℕ) :
    (1 / ‖X + (2 : ℝ) • ez‖ + ∑ j ∈ Finset.range n, arrTerm j (X + (2 : ℝ) • ez)) -
      (1 / ‖X‖ + ∑ j ∈ Finset.range n, arrTerm j X) =
    1 / ‖X + (2 * ((n : ℝ) + 1)) • ez‖ - 1 / ‖X - (2 * (n : ℝ)) • ez‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have e1 : X + (2 : ℝ) • ez - (2 * ((n : ℝ) + 1)) • ez = X - (2 * (n : ℝ)) • ez := by module
    have e2 : X + (2 : ℝ) • ez + (2 * ((n : ℝ) + 1)) • ez = X + (2 * (((n + 1 : ℕ) : ℝ) + 1)) • ez := by
      push_cast; module
    have e3 : X - (2 * ((n + 1 : ℕ) : ℝ)) • ez = X - (2 * ((n : ℝ) + 1)) • ez := by push_cast; rfl
    have e4 : X + (2 * ((n : ℝ) + 1)) • ez = X + (2 * (((n : ℝ) + 1))) • ez := rfl
    unfold arrTerm at *
    rw [e1, e2]
    rw [e3]
    linarith [ih]

/-- `1/‖X + c_n e_z‖ → 0` when `|c_n| → ∞`. -/
theorem tendsto_inv_norm_add (X : E3) (c : ℕ → ℝ) (hc : Tendsto (fun n => |c n|) atTop atTop) :
    Tendsto (fun n => 1 / ‖X + c n • ez‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ‖X + c n • ez‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ (-‖X‖) hc)
    have h0 := abs_norm_sub_norm_le (c n • ez) (-X)
    have h2 : ‖c n • ez‖ = |c n| := by rw [norm_smul, norm_ez]; simp
    have h3 : ‖c n • ez - -X‖ = ‖X + c n • ez‖ := by rw [sub_neg_eq_add, add_comm]
    rw [h2, h3, norm_neg] at h0
    have h4 := le_trans (le_abs_self _) h0
    linarith
  exact h1.inv_tendsto_atTop.congr fun n => by simp

/-- `arrayPot` is `2e_z`-periodic (telescoping of partial sums). -/
theorem arrayPot_periodic (X : E3) : arrayPot (X + (2 : ℝ) • ez) = arrayPot X := by
  have hX := (summable_arrTerm X).hasSum.tendsto_sum_nat
  have hX' := (summable_arrTerm (X + (2 : ℝ) • ez)).hasSum.tendsto_sum_nat
  have hp : Tendsto (fun n : ℕ => |2 * ((n : ℝ) + 1)|) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    rw [abs_of_nonneg (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hm : Tendsto (fun n : ℕ => |-(2 * (n : ℝ))|) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    rw [abs_neg, abs_of_nonneg (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hlim : Tendsto (fun n : ℕ => 1 / ‖X + (2 * ((n : ℝ) + 1)) • ez‖ - 1 / ‖X - (2 * (n : ℝ)) • ez‖)
      atTop (𝓝 0) := by
    have hA := tendsto_inv_norm_add X (fun n : ℕ => 2 * ((n : ℝ) + 1)) hp
    have hB := tendsto_inv_norm_add X (fun n : ℕ => -(2 * (n : ℝ))) hm
    have := hA.sub hB
    simpa [sub_eq_add_neg, neg_smul] using this
  have hP := (tendsto_const_nhds (x := 1 / ‖X‖)).add hX
  have hP' := (tendsto_const_nhds (x := 1 / ‖X + (2 : ℝ) • ez‖)).add hX'
  have hP2 := hP.add hlim
  have hEq : (fun n : ℕ => (1 / ‖X + (2 : ℝ) • ez‖ + ∑ j ∈ Finset.range n, arrTerm j (X + (2 : ℝ) • ez))) =
      fun n : ℕ => ((1 / ‖X‖ + ∑ j ∈ Finset.range n, arrTerm j X) +
        (1 / ‖X + (2 * ((n : ℝ) + 1)) • ez‖ - 1 / ‖X - (2 * (n : ℝ)) • ez‖)) := by
    funext n; have := partial_diff X n; linarith
  rw [hEq] at hP'
  have := tendsto_nhds_unique hP' (by simpa only [add_zero] using hP2)
  rw [arrayPot_eq, arrayPot_eq]
  linarith


/-- **T2 (E2).** `𝔥` is smooth and harmonic off the charges and
`2e_z`-periodic.

Proof plan: for `|X| ≤ R` and `2j ≥ 2R` the summand and its derivatives are
`O(R²j⁻³)`, `O(Rj⁻³)`, `O_k(j^{−k−1})` (Taylor expansion of `1/|X ∓ 2je_z|` in `X/j`), so the series
converges locally uniformly with all derivatives off the charges (`contDiff_tsum`-type lemma:
`ContDiffOn` of a locally uniformly convergent series with summable derivative bounds,
`hasFDerivAt_tsum`); each term is harmonic off its pole (`1/|·|` is harmonic on `ℝ³∖0`: Tau Ceti's
Newtonian kernel lemmas, or direct computation of `Δ`), hence so is the sum. Periodicity: shifting by
`2e_z` reindexes the symmetric partial sums `Σ_{|j|≤n}`; the unmatched end terms tend to `0` and
`Σ 1/j` telescopes (`tendsto` of partial sums). -/
theorem arrayPot_props :
    ContDiffOn ℝ ⊤ arrayPot chargesᶜ ∧ (∀ X ∉ charges, Δ arrayPot X = 0) ∧
      ∀ X, arrayPot (X + (2 : ℝ) • ez) = arrayPot X := by
  have hU : IsOpen chargesᶜ := isClosed_charges.isOpen_compl
  refine ⟨?_, ?_, arrayPot_periodic⟩
  · exact (harmonicOnNhd_arrayPot.analyticOnNhd).contDiffOn hU.uniqueDiffOn
  · intro X hX
    exact (harmonicOnNhd_arrayPot X hX).2.self_of_nhds

/-- `−2 Σ_j arrTerm j` is harmonic on the ball of radius `3/2` (no pole there). -/
theorem arrSum_regular_harmonic :
    HarmonicOnNhd (fun X => (-2 : ℝ) * ∑' j, arrTerm j X) (ball (0 : E3) (3 / 2)) := by
  have hU : IsOpen (ball (0 : E3) (3 / 2)) := isOpen_ball
  have h := harmonicOnNhd_arrSum hU (U := ball (0 : E3) (3 / 2)) (fun X hX j => ?_)
  · exact h.const_smul (c := (-2 : ℝ))
  · have hX' : ‖X‖ < 3 / 2 := by simpa using hX
    have hn : ‖(2 * ((j:ℝ) + 1)) • ez‖ = 2 * ((j:ℝ) + 1) := by
      rw [norm_smul, norm_ez]; simp; positivity
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    constructor
    · rintro rfl; rw [hn] at hX'; linarith
    · rintro rfl; rw [norm_neg, hn] at hX'; linarith

/-- Uniform bound of the regularised image sum on the ball of radius `3/2`. -/
theorem arrSum_bound (X : E3) (hX : ‖X‖ ≤ 3 / 2) :
    ‖∑' j, arrTerm j X‖ ≤ ∑' j : ℕ, 20 / ((j : ℝ) + 1) ^ 2 := by
  have hu := summable_inv_sq_succ 20
  exact tsum_of_norm_bounded hu.hasSum fun j => by
    rw [Real.norm_eq_abs]; exact abs_arrTerm_le_ball j X hX


/-- **T2 (E2, first half).** Near a charge the regular part
`𝔥 + 2/|X|` is smooth with bounded derivatives on the unit ball: `|D^k(𝔥 + 2/|X|)| ≤ C` for
`k ≤ 6`.

Proof plan: on `|X| < 1` the remaining series (`j ≥ 1`) has no pole; its derivatives are bounded by
the summable bounds of `arrayPot_props` (`R = 1`). -/
theorem arrayPot_regular :
    ∃ C : ℝ, ContDiffOn ℝ ⊤ (fun X ↦ arrayPot X + 2 / ‖X‖) (Metric.ball 0 1) ∧
      ∀ k ≤ 6, ∀ X ∈ Metric.ball (0 : E3) 1,
        ‖iteratedFDeriv ℝ k (fun X ↦ arrayPot X + 2 / ‖X‖) X‖ ≤ C := by
  set M : ℝ := ∑' j : ℕ, 20 / ((j : ℝ) + 1) ^ 2 with hMdef
  have hM : 0 ≤ M := tsum_nonneg fun j => by positivity
  have hu := arrSum_regular_harmonic
  have hf : (fun X : E3 ↦ arrayPot X + 2 / ‖X‖) = fun X => (-2 : ℝ) * ∑' j, arrTerm j X := by
    funext X; rw [arrayPot_eq]; ring
  rw [hf]
  refine ⟨∑ k ∈ Finset.range 7, (2 ^ (3 + 1) * 3 * (k : ℝ) / (1 / 2)) ^ k * (2 * M), ?_, ?_⟩
  · refine (hu.analyticOnNhd.mono ?_).contDiffOn isOpen_ball.uniqueDiffOn
    exact ball_subset_ball (by norm_num)
  · intro k hk X hX
    have hX' : ‖X‖ < 1 := by simpa using hX
    have hball : ball X (1 / 2) ⊆ ball (0 : E3) (3 / 2) := by
      intro y hy
      rw [mem_ball_zero_iff]
      have h1 := mem_ball_iff_norm.1 hy
      have h2 := norm_sub_norm_le y X
      linarith
    have hb := (hu.mono hball).norm_iteratedFDeriv_le_of_norm_le (M := 2 * M)
      (fun y hy => ?_) (by norm_num : (0 : ℝ) < 1 / 2) k
    · rw [finrank_euclideanSpace_fin] at hb
      refine hb.trans ?_
      have hnn : ∀ i ∈ Finset.range 7, 0 ≤ (2 ^ (3 + 1) * 3 * (i : ℝ) / (1 / 2)) ^ i * (2 * M) :=
        fun i _ => by positivity
      have hle := Finset.single_le_sum hnn (Finset.mem_range.2 (show k < 7 by omega))
      refine le_trans (le_of_eq ?_) hle
      norm_num
    · have hy' := hball hy
      rw [mem_ball_zero_iff] at hy'
      have := arrSum_bound y hy'.le
      have h2 : ‖(-2 : ℝ)‖ = 2 := by norm_num
      rw [norm_mul, h2]; rw [← hMdef] at this; linarith

/-- The horizontal distance `ρ = |(X⁴, X⁵)|` of `X ∈ ℝ³` to the array axis. -/
noncomputable def rhoAx (X : E3) : ℝ := Real.sqrt (X 0 ^ 2 + X 1 ^ 2)

/-- Norm of a point on the vertical line through `X`. -/
theorem norm_line (X : E3) (z s : ℝ) :
    ‖X + (z - X 2) • ez + s • ez‖ = √(X 0 ^ 2 + X 1 ^ 2 + (z + s) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [ez]

/-- `ρ² = X⁴² + X⁵²`. -/
theorem rho_sq (X : E3) : rhoAx X ^ 2 = X 0 ^ 2 + X 1 ^ 2 := by
  unfold rhoAx; rw [sq_sqrt (by positivity)]

/-- `d/dz arsinh((z+s)/ρ) = 1/√(ρ²+(z+s)²)`. -/
theorem hasDerivAt_arsinh_shift (ρ s z : ℝ) (hρ : 0 < ρ) :
    HasDerivAt (fun z => Real.arsinh ((z + s) / ρ)) (1 / √(ρ ^ 2 + (z + s) ^ 2)) z := by
  have h1 : HasDerivAt (fun z : ℝ => (z + s) / ρ) (1 / ρ) z := by
    simpa using ((hasDerivAt_id z).add_const s).div_const ρ
  have h2 := (Real.hasDerivAt_arsinh ((z + s) / ρ)).comp z h1
  refine h2.congr_deriv ?_
  have hq : 0 < ρ ^ 2 + (z + s) ^ 2 := by positivity
  have : √(1 + ((z + s) / ρ) ^ 2) = √(ρ ^ 2 + (z + s) ^ 2) / ρ := by
    rw [show 1 + ((z + s) / ρ) ^ 2 = (ρ ^ 2 + (z + s) ^ 2) / ρ ^ 2 by field_simp,
      Real.sqrt_div hq.le, Real.sqrt_sq hρ.le]
  rw [this]
  have : 0 < √(ρ ^ 2 + (z + s) ^ 2) := Real.sqrt_pos.2 hq
  field_simp

/-- Continuity of `z ↦ 1/√(ρ²+(z+s)²)` for `ρ>0`. -/
theorem continuous_inv_sqrt_shift (ρ s : ℝ) (hρ : 0 < ρ) :
    Continuous fun z : ℝ => 1 / √(ρ ^ 2 + (z + s) ^ 2) := by
  refine continuous_const.div (by fun_prop) fun z => (Real.sqrt_pos.2 ?_).ne'
  positivity

/-- `∫_{-1}^{1} dz/√(ρ²+(z+s)²) = arsinh((1+s)/ρ) − arsinh((−1+s)/ρ)`. -/
theorem integral_inv_sqrt_shift (ρ s : ℝ) (hρ : 0 < ρ) :
    ∫ z in (-1 : ℝ)..1, 1 / √(ρ ^ 2 + (z + s) ^ 2) =
      Real.arsinh ((1 + s) / ρ) - Real.arsinh ((-1 + s) / ρ) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hasDerivAt_arsinh_shift ρ s z hρ)
    ((continuous_inv_sqrt_shift ρ s hρ).intervalIntegrable _ _)

/-- The partial sum, written in the coordinates `(ρ, z)`. -/
noncomputable def gTerm (ρ : ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  1 / √(ρ ^ 2 + (z + -(2 * ((j : ℝ) + 1))) ^ 2) + 1 / √(ρ ^ 2 + (z + 2 * ((j : ℝ) + 1)) ^ 2) -
    1 / ((j : ℝ) + 1)

/-- Continuity of `gTerm`. -/
theorem continuous_gTerm (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) : Continuous (gTerm ρ j) := by
  unfold gTerm
  exact (((continuous_inv_sqrt_shift ρ _ hρ).add (continuous_inv_sqrt_shift ρ _ hρ)).sub
    continuous_const)

/-- Integral of one regularised pair of image terms over a period. -/
theorem integral_gTerm (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) :
    ∫ z in (-1 : ℝ)..1, gTerm ρ j z =
      2 * (Real.arsinh ((2 * ((j : ℝ) + 1) + 1) / ρ) - Real.arsinh ((2 * (j : ℝ) + 1) / ρ)) -
        2 / ((j : ℝ) + 1) := by
  unfold gTerm
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add,
    integral_inv_sqrt_shift ρ _ hρ, integral_inv_sqrt_shift ρ _ hρ]
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    have h1 : (1 + -(2 * ((j : ℝ) + 1))) / ρ = -((2 * (j : ℝ) + 1) / ρ) := by ring
    have h2 : (-1 + -(2 * ((j : ℝ) + 1))) / ρ = -((2 * ((j : ℝ) + 1) + 1) / ρ) := by ring
    have h3 : (-1 + 2 * ((j : ℝ) + 1)) / ρ = (2 * (j : ℝ) + 1) / ρ := by ring
    have h4 : (1 + 2 * ((j : ℝ) + 1)) / ρ = (2 * ((j : ℝ) + 1) + 1) / ρ := by ring
    rw [h1, h2, h3, h4, Real.arsinh_neg, Real.arsinh_neg]
    ring
  all_goals first
    | exact (continuous_inv_sqrt_shift ρ _ hρ).intervalIntegrable _ _
    | exact ((continuous_inv_sqrt_shift ρ _ hρ).add (continuous_inv_sqrt_shift ρ _ hρ)).intervalIntegrable _ _
    | exact intervalIntegrable_const

/-- Closed form of the integral over a period of the partial sums: `2(arsinh((2n+1)/ρ) − H_n)`. -/
theorem integral_partial (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) :
    ∫ z in (-1 : ℝ)..1, (1 / √(ρ ^ 2 + (z + 0) ^ 2) + ∑ j ∈ Finset.range n, gTerm ρ j z) =
      2 * (Real.arsinh ((2 * (n : ℝ) + 1) / ρ) - ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1)) := by
  have hc : Continuous fun z : ℝ => ∑ j ∈ Finset.range n, gTerm ρ j z :=
    continuous_finsetSum _ fun j _ => continuous_gTerm ρ hρ j
  have hi : IntervalIntegrable (fun z : ℝ => 1 / √(ρ ^ 2 + (z + 0) ^ 2)) MeasureTheory.volume (-1) 1 :=
    (continuous_inv_sqrt_shift ρ 0 hρ).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi (hc.intervalIntegrable _ _),
    integral_inv_sqrt_shift ρ 0 hρ, intervalIntegral.integral_finsetSum
      (fun j _ => (continuous_gTerm ρ hρ j).intervalIntegrable _ _)]
  simp only [integral_gTerm ρ hρ]
  have : ∀ m : ℕ, ∑ j ∈ Finset.range m, (2 * (Real.arsinh ((2 * ((j : ℝ) + 1) + 1) / ρ) -
      Real.arsinh ((2 * (j : ℝ) + 1) / ρ)) - 2 / ((j : ℝ) + 1)) =
      2 * (Real.arsinh ((2 * (m : ℝ) + 1) / ρ) - Real.arsinh (1 / ρ)) -
        2 * ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      push_cast
      ring
  rw [this n]
  have h1 : (1 + 0) / ρ = 1 / ρ := by ring
  have h2 : (-1 + 0) / ρ = -(1 / ρ) := by ring
  rw [h1, h2, Real.arsinh_neg]
  ring

/-- `arsinh((2n+1)/ρ) − H_n → log(4/ρ) − γ_E`. -/
theorem tendsto_arsinh_sub_harmonic (ρ : ℝ) (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => Real.arsinh ((2 * (n : ℝ) + 1) / ρ) - ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1))
      atTop (𝓝 (Real.log (4 / ρ) - Real.eulerMascheroniConstant)) := by
  have hH := Real.tendsto_harmonic_sub_log
  have hH' : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    refine hH.congr fun n => ?_
    simp [harmonic]
  set φ : ℝ → ℝ := fun t => (2 + t) / ρ + √(t ^ 2 + ((2 + t) / ρ) ^ 2) with hφ
  have hφc : Continuous φ := by fun_prop
  have hφ0 : φ 0 = 4 / ρ := by
    simp only [hφ]
    have : √(0 ^ 2 + ((2 + 0) / ρ) ^ 2) = 2 / ρ := by
      rw [show (0:ℝ) ^ 2 + ((2 + 0) / ρ) ^ 2 = (2 / ρ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [this]; ring
  have hv : Tendsto (fun n : ℕ => φ (1 / (n : ℝ))) atTop (𝓝 (4 / ρ)) := by
    rw [← hφ0]
    exact (hφc.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  have hlog := (Real.continuousAt_log (by positivity : (4 / ρ) ≠ 0)).tendsto.comp hv
  have hkey : ∀ᶠ n : ℕ in atTop, Real.arsinh ((2 * (n : ℝ) + 1) / ρ) - Real.log n =
      Real.log (φ (1 / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set y : ℝ := (2 * (n : ℝ) + 1) / ρ with hy
    have h1 : φ (1 / (n : ℝ)) = (y + √(1 + y ^ 2)) / n := by
      simp only [hφ]
      have e1 : (2 + 1 / (n : ℝ)) / ρ = y / n := by rw [hy]; field_simp
      have e2 : √((1 / (n : ℝ)) ^ 2 + ((2 + 1 / (n : ℝ)) / ρ) ^ 2) = √(1 + y ^ 2) / n := by
        rw [e1, show (1 / (n : ℝ)) ^ 2 + (y / n) ^ 2 = (1 + y ^ 2) / (n : ℝ) ^ 2 by field_simp,
          Real.sqrt_div (by positivity), Real.sqrt_sq hn0.le]
      rw [e2, e1]; ring
    have hy0 : 0 < y := by rw [hy]; positivity
    have hne : y + √(1 + y ^ 2) ≠ 0 := by
      have := Real.sqrt_nonneg (1 + y ^ 2); exact ne_of_gt (by linarith)
    have : Real.arsinh y = Real.log (y + √(1 + y ^ 2)) := by
      rw [← Real.exp_arsinh y, Real.log_exp]
    rw [h1, Real.log_div hne hn0.ne', this]
  have h2 := (hlog.congr' (hkey.mono fun n hn => hn.symm))
  have h3 := h2.sub hH'
  refine (h3.congr fun n => ?_)
  ring

/-- `arrTerm` on the vertical line through `X` equals `gTerm ρ`. -/
theorem arrTerm_line (X : E3) (z : ℝ) (j : ℕ) :
    arrTerm j (X + (z - X 2) • ez) = gTerm (rhoAx X) j z := by
  unfold arrTerm gTerm
  have e1 := norm_line (X + 0) z (-(2 * ((j : ℝ) + 1)))
  have e2 := norm_line (X + 0) z (2 * ((j : ℝ) + 1))
  simp only [add_zero] at e1 e2
  have e0 : X + (z - X 2) • ez - (2 * ((j : ℝ) + 1)) • ez =
      X + (z - X 2) • ez + (-(2 * ((j : ℝ) + 1))) • ez := by module
  rw [e0, e1, e2, rho_sq X]

/-- `1/‖Y(z)‖` on the vertical line through `X`. -/
theorem inv_norm_line (X : E3) (z : ℝ) :
    1 / ‖X + (z - X 2) • ez‖ = 1 / √(rhoAx X ^ 2 + (z + 0) ^ 2) := by
  have e := norm_line X z 0
  simp only [zero_smul, add_zero] at e
  rw [e, rho_sq X, add_zero]

/-- `arrayPot` on the vertical line through `X`, in the coordinates `(ρ,z)`. -/
theorem arrayPot_line (X : E3) (z : ℝ) :
    arrayPot (X + (z - X 2) • ez) =
      -2 * (1 / √(rhoAx X ^ 2 + (z + 0) ^ 2) + ∑' j : ℕ, gTerm (rhoAx X) j z) := by
  rw [arrayPot_eq, inv_norm_line]
  simp_rw [arrTerm_line]

/-- Mean over a period (auxiliary form of `arrayPot_mean`). -/
theorem arrayPot_mean_aux (X : E3) (hρ : 0 < rhoAx X) :
    (1 / 2) * ∫ z in (-1 : ℝ)..1, arrayPot (X + (z - X 2) • ez) =
      2 * Real.log (rhoAx X / 4) + 2 * Real.eulerMascheroniConstant := by
  set ρ := rhoAx X with hρdef
  -- uniform convergence of the partial sums of `gTerm`
  have hbound : ∀ z ∈ Set.uIcc (-1 : ℝ) 1, ‖X + (z - X 2) • ez‖ ≤ ρ + 1 := by
    intro z hz
    have hz' : |z| ≤ 1 := by
      rw [Set.uIcc_of_le (by norm_num)] at hz; exact abs_le.2 ⟨hz.1, hz.2⟩
    have e := norm_line X z 0
    simp only [zero_smul, add_zero] at e
    have h := rho_sq X
    rw [← hρdef] at h
    rw [e, show X 0 ^ 2 + X 1 ^ 2 + z ^ 2 = ρ ^ 2 + z ^ 2 by rw [← h]]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg z, sq_abs z, abs_le.1 hz', hρ]
  have hu := summable_inv_sq_succ (2 * (ρ + 1))
  have hunif : TendstoUniformlyOn (fun (N : ℕ) (z : ℝ) => ∑ j ∈ Finset.range N, gTerm ρ j z)
      (fun z => ∑' j, gTerm ρ j z) atTop (Set.uIcc (-1 : ℝ) 1) := by
    refine tendstoUniformlyOn_tsum_nat_eventually hu ?_
    filter_upwards [eventually_ge_atTop (⌈2 * (ρ + 1)⌉₊)] with j hj z hz
    have h2 : 2 * (ρ + 1) ≤ (j : ℝ) + 1 := by
      have := Nat.le_ceil (2 * (ρ + 1))
      have : (⌈2 * (ρ + 1)⌉₊ : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    rw [Real.norm_eq_abs, ← arrTerm_line X z j]
    exact abs_arrTerm_le _ j h2 _ (hbound z hz)
  -- the approximating functions
  set F : ℕ → ℝ → ℝ := fun n z =>
    -2 * (1 / √(ρ ^ 2 + (z + 0) ^ 2) + ∑ j ∈ Finset.range n, gTerm ρ j z) with hF
  have hFu : TendstoUniformlyOn F (fun z => arrayPot (X + (z - X 2) • ez)) atTop (Set.uIcc (-1 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif (ε / 2) (by positivity)] with n hn z hz
    have := hn z hz
    rw [arrayPot_line, Real.dist_eq] at *
    simp only [hF]
    rw [show -2 * (1 / √(ρ ^ 2 + (z + 0) ^ 2) + ∑' j : ℕ, gTerm ρ j z) -
        -2 * (1 / √(ρ ^ 2 + (z + 0) ^ 2) + ∑ j ∈ Finset.range n, gTerm ρ j z) =
        -2 * (∑' j : ℕ, gTerm ρ j z - ∑ j ∈ Finset.range n, gTerm ρ j z) by ring, abs_mul]
    norm_num
    linarith
  have hFc : ∀ᶠ n in atTop, ContinuousOn (F n) (Set.uIcc (-1 : ℝ) 1) := by
    refine Filter.Eventually.of_forall fun n => Continuous.continuousOn ?_
    have hc : Continuous fun z : ℝ => ∑ j ∈ Finset.range n, gTerm ρ j z :=
      continuous_finsetSum _ fun j _ => continuous_gTerm ρ hρ j
    exact continuous_const.mul ((continuous_inv_sqrt_shift ρ 0 hρ).add hc)
  have hlim := hFu.tendsto_intervalIntegral_of_continuousOn (μ := MeasureTheory.volume) hFc
  have hint : ∀ n, ∫ z in (-1 : ℝ)..1, F n z =
      -4 * (Real.arsinh ((2 * (n : ℝ) + 1) / ρ) - ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1)) := by
    intro n
    simp only [hF]
    rw [intervalIntegral.integral_const_mul, integral_partial ρ hρ n]
    ring
  simp_rw [hint] at hlim
  have hlim2 := (tendsto_arsinh_sub_harmonic ρ hρ).const_mul (-4)
  have := tendsto_nhds_unique hlim hlim2
  have h4 : Real.log (4 / ρ) = Real.log 4 - Real.log ρ := Real.log_div (by norm_num) hρ.ne'
  have h5 : Real.log (ρ / 4) = Real.log ρ - Real.log 4 := Real.log_div hρ.ne' (by norm_num)
  rw [this, h4, h5]
  ring

/-- **T2 (normalisation).** The `z`-average of `𝔥` over a
period is `2 log(ρ/4) + 2γ_E` for `ρ > 0` (so `arrayPot − 2γ_E` has mean
`2 log(ρ/(4ℓ))`, the coefficient that enters the curvature lemma and the size `ε log(1/ε)` of
`h̄^reg`).

Proof plan: the average over `z ∈ [−1,1]` of the symmetric partial sum `Σ_{|j|≤n}` of
`1/|X − 2je_z|` is `∫_{−(2n+1)}^{2n+1} dz/√(ρ²+z²) / 2 = arsinh((2n+1)/ρ)`; subtract `Σ_{j≤n} 1/j`
and let `n → ∞`: `arsinh((2n+1)/ρ) − H_n → log(4/ρ) − γ_E` (`Real.arsinh`, `log` asymptotics,
`Real.tendsto_harmonic_sub_log`-type lemma of `Mathlib.NumberTheory.Harmonic.EulerMascheroni`);
exchange sum and integral by uniform convergence on `{ρ} × [−1,1]`. Multiply by `−2`. -/
theorem arrayPot_mean (X : E3) (hρ : 0 < rhoAx X) :
    (1 / 2) * ∫ z in (-1 : ℝ)..1, arrayPot (X + (z - X 2) • ez) =
      2 * Real.log (rhoAx X / 4) + 2 * Real.eulerMascheroniConstant := by
  exact arrayPot_mean_aux X hρ

/-! The exponential decay of the oscillating part, `arrayPot_osc_decay`,
is proved in `EinsteinSmallDiameter/Assembly/PotentialDecay.lean` (which imports this
file) and restated there under the name `Potentials.arrayPot_osc_decay`. Import that file to use it. -/

end Potentials
end Assembly
end EinsteinSmallDiameter
