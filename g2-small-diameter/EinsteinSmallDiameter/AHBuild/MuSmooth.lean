import EinsteinSmallDiameter.AHBuild.Defs
import EinsteinSmallDiameter.AHBuild.MuSmoothAux1
import EinsteinSmallDiameter.AHBuild.MuSmoothAux2
import EinsteinSmallDiameter.AHBuild.MuSmoothAux3
import EinsteinSmallDiameter.AHBuild.MuSmoothAux4
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The top eigenvalue, the orbit variable `μ`, and the complete integrals in `μ`

Statements for the lemma M1 (`gField_contDiffAt`, smoothness of the metric across the bolt) and for the
lemmas that need `μ ∈ [0, 1)` or positivity of the coefficient functions.

* (i) `lamTopOfDet`: the top root of `x³ − x/2 = d` for `d > −1/(3√6)`: specification, uniqueness,
  `C^∞` on `(−1/(3√6), ∞)`, `3λ₁² − ½ > 0` (no pole of `projP`); `mdet` is `C^∞`; `S ↦ lamTopOfDet (mdet S)`
  and `muOfS` are `C^∞` at every `S` with `det S > −1/(3√6)`.
* (ii) `muOfS S ∈ [0, 1)` for `S` symmetric, traceless, `tr S² = 1`, `det S > −1/(3√6)` (via
  `det S ≤ 1/(3√6)` on that sphere).
* (iii) `Kmu, Emu, Dmu, Bmu` are `C^∞` on `(−∞, 1)` (negative `μ` and `μ = 0` included); the identities
  `K − E = μD`, `E − (1 − μ)K = μB`, `K = D + B`; positivity of `K, E, D, B, Δ` for `μ < 1` and of `P_c` for
  `μ ∈ (−1, 1)` (`P_c < 0` for `μ ≤ −10`, so the interval matters); the coefficient
  functions `cNu, c8, c3, c6` are `C^∞` on `(−1, 1)`.

Proofs in `MuSmoothAux1` (`lamTopOfDet`, `mdet`), `MuSmoothAux2` (the integrals), `MuSmoothAux3` (the sphere
bound), `MuSmoothAux4` (coefficients).
-/

open scoped ContDiff
open EinsteinSmallDiameter.Construction

namespace EinsteinSmallDiameter.AHBuild

/-! ### (i) The top eigenvalue as a function of the determinant -/

/-- **Specification of `lamTopOfDet`.** For `d > −1/(3√6)`, `λ = lamTopOfDet d` satisfies `λ > 1/√6` and
`λ³ − λ/2 = d` (intermediate value theorem on `[1/√6, 2 + 2|d|]`). -/
theorem lamTopOfDet_spec {d : ℝ} (hd : -1 / (3 * Real.sqrt 6) < d) :
    1 / Real.sqrt 6 < lamTopOfDet d ∧ lamTopOfDet d ^ 3 - lamTopOfDet d / 2 = d :=
  MuSmoothAux1.spec hd

/-- **Uniqueness.** `x ↦ x³ − x/2` is strictly increasing on `[1/√6, ∞)`, so a root `x > 1/√6` of
`x³ − x/2 = d` is `lamTopOfDet d`. -/
theorem lamTopOfDet_unique {d x : ℝ} (hx : 1 / Real.sqrt 6 < x) (hxd : x ^ 3 - x / 2 = d) :
    lamTopOfDet d = x :=
  MuSmoothAux1.unique hx hxd

/-- **Smoothness.** `lamTopOfDet` is `C^∞` on `(−1/(3√6), ∞)` (inverse function theorem: the derivative
`3x² − ½` of `x³ − x/2` is positive for `x > 1/√6`; template `AHClassical.ellInv_contDiffOn`). -/
theorem lamTopOfDet_contDiffOn :
    ContDiffOn ℝ ∞ lamTopOfDet (Set.Ioi (-1 / (3 * Real.sqrt 6))) :=
  MuSmoothAux1.contDiffOn_lam

/-- `3λ₁² − ½ > 0` for `λ₁ = lamTopOfDet d`, `d > −1/(3√6)`: the denominator of `projP` does not vanish. -/
theorem lamTopOfDet_denom_pos {d : ℝ} (hd : -1 / (3 * Real.sqrt 6) < d) :
    0 < 3 * lamTopOfDet d ^ 2 - 1 / 2 :=
  MuSmoothAux1.denom_pos hd

/-- The determinant `mdet` is `C^∞` on `M3` (a polynomial in the entries). -/
theorem mdet_contDiff : ContDiff ℝ ∞ mdet :=
  MuSmoothAux1.mdet_contDiff

/-- `S ↦ λ₁(S) = lamTopOfDet (det S)` is `C^∞` at every `S` with `det S > −1/(3√6)`. -/
theorem lamTopOfDet_mdet_contDiffAt {S : M3} (hS : -1 / (3 * Real.sqrt 6) < mdet S) :
    ContDiffAt ℝ ∞ (fun S' : M3 => lamTopOfDet (mdet S')) S :=
  MuSmoothAux1.lam_mdet_contDiffAt hS

/-- `muOfS` is `C^∞` at every `S` with `det S > −1/(3√6)`. -/
theorem muOfS_contDiffAt {S : M3} (hS : -1 / (3 * Real.sqrt 6) < mdet S) :
    ContDiffAt ℝ ∞ muOfS S :=
  MuSmoothAux1.muOfS_contDiffAt hS

/-! ### (ii) `μ ∈ [0, 1)` on `S⁴ ∩ Y` -/

/-- `μ < 1` wherever `det S > −1/(3√6)` (since `λ₁ > 1/√6`). -/
theorem muOfS_lt_one {S : M3} (hd : -1 / (3 * Real.sqrt 6) < mdet S) : muOfS S < 1 :=
  MuSmoothAux1.muOfS_lt_one hd

/-- On the unit sphere of `Sym₀(3)`, `det S ≤ 1/(3√6)` (equality at `diag(−1, −1, 2)/√6`).
Route: `λ = lamTopOfDet (det S)` is an eigenvalue (`det(λ − S) = λ³ − λ/2 − det S = 0`), with eigenvector `v`;
`T = |v|² S + (λ/2)(|v|² − 3vvᵀ)` has `Σ T_ij² = |v|⁴(1 − 3λ²/2) ≥ 0`, so `λ² ≤ 2/3`. -/
theorem mdet_le_of_sphere {S : M3} (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0)
    (hn : mtr (mmul S S) = 1) : mdet S ≤ 1 / (3 * Real.sqrt 6) :=
  MuSmoothAux3.mdet_le_of_sphere hsym htr hn

/-- `μ ≥ 0` on the unit sphere of `Sym₀(3)` (`μ = 0` exactly on the bolt `λ₂ = λ₃`). -/
theorem muOfS_nonneg {S : M3} (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0)
    (hn : mtr (mmul S S) = 1) : 0 ≤ muOfS S :=
  MuSmoothAux3.muOfS_nonneg hsym htr hn

/-- **`μ ∈ [0, 1)` on `S⁴ ∩ Y`.** (The hypotheses are the three components of `OnS4 S` of `Stereo.lean`.) -/
theorem muOfS_mem_Ico {S : M3} (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0)
    (hn : mtr (mmul S S) = 1) (hd : -1 / (3 * Real.sqrt 6) < mdet S) : muOfS S ∈ Set.Ico 0 1 :=
  ⟨muOfS_nonneg hsym htr hn, muOfS_lt_one hd⟩

/-- The form used by M1: `μ ∈ (−1, 1)` on `S⁴ ∩ Y` (the open interval on which the coefficients are `C^∞`). -/
theorem muOfS_mem_Ioo {S : M3} (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0)
    (hn : mtr (mmul S S) = 1) (hd : -1 / (3 * Real.sqrt 6) < mdet S) :
    muOfS S ∈ Set.Ioo (-1) 1 :=
  ⟨by linarith [muOfS_nonneg hsym htr hn], muOfS_lt_one hd⟩

/-- **Composition (the form for M1).** If `f` is `C^∞` on `(−1, 1)` (for instance `cNu, c8, c3, c6`), then
`S ↦ f (muOfS S)` is `C^∞` at every `S ∈ S⁴ ∩ Y`. -/
theorem contDiffAt_comp_muOfS {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioo (-1) 1)) {S : M3}
    (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0) (hn : mtr (mmul S S) = 1)
    (hd : -1 / (3 * Real.sqrt 6) < mdet S) : ContDiffAt ℝ ∞ (fun S' : M3 => f (muOfS S')) S :=
  (hf.contDiffAt (isOpen_Ioo.mem_nhds (muOfS_mem_Ioo hsym htr hn hd))).comp S (muOfS_contDiffAt hd)

/-! ### (iii) The complete integrals in the parameter `μ < 1` -/

/-- `K(μ)` is `C^∞` on `(−∞, 1)` (parametric integral; the integrand is `C^∞` on `{μ < 1} × ℝ`
since `1 − μ sin²θ ≥ min(1, 1 − μ) > 0`). -/
theorem Kmu_contDiffOn : ContDiffOn ℝ ∞ Kmu (Set.Iio 1) :=
  MuSmoothAux2.Kmu_contDiffOn

/-- `E(μ)` is `C^∞` on `(−∞, 1)`. -/
theorem Emu_contDiffOn : ContDiffOn ℝ ∞ Emu (Set.Iio 1) :=
  MuSmoothAux2.Emu_contDiffOn

/-- `D(μ)` is `C^∞` on `(−∞, 1)`. -/
theorem Dmu_contDiffOn : ContDiffOn ℝ ∞ Dmu (Set.Iio 1) :=
  MuSmoothAux2.Dmu_contDiffOn

/-- `B(μ)` is `C^∞` on `(−∞, 1)`. -/
theorem Bmu_contDiffOn : ContDiffOn ℝ ∞ Bmu (Set.Iio 1) :=
  MuSmoothAux2.Bmu_contDiffOn

/-- `K − E = μD` (integrand: `1/√s − √s = μ sin²θ/√s`, `s = 1 − μ sin²θ`). -/
theorem Kmu_sub_Emu {μ : ℝ} (hμ : μ < 1) : Kmu μ - Emu μ = μ * Dmu μ :=
  MuSmoothAux2.Kmu_sub_Emu hμ

/-- `E − (1 − μ)K = μB`. -/
theorem Emu_sub_mul_Kmu {μ : ℝ} (hμ : μ < 1) : Emu μ - (1 - μ) * Kmu μ = μ * Bmu μ :=
  MuSmoothAux2.Emu_sub_mul_Kmu hμ

/-- `K = D + B`. -/
theorem Kmu_eq_Dmu_add_Bmu {μ : ℝ} (hμ : μ < 1) : Kmu μ = Dmu μ + Bmu μ :=
  MuSmoothAux2.Kmu_eq_Dmu_add_Bmu hμ

/-- `K(μ) > 0` for `μ < 1`. -/
theorem Kmu_pos {μ : ℝ} (hμ : μ < 1) : 0 < Kmu μ :=
  MuSmoothAux2.Kmu_pos hμ

/-- `E(μ) > 0` for `μ < 1`. -/
theorem Emu_pos {μ : ℝ} (hμ : μ < 1) : 0 < Emu μ :=
  MuSmoothAux2.Emu_pos hμ

/-- `D(μ) > 0` for `μ < 1`. -/
theorem Dmu_pos {μ : ℝ} (hμ : μ < 1) : 0 < Dmu μ :=
  MuSmoothAux2.Dmu_pos hμ

/-- `B(μ) > 0` for `μ < 1`. -/
theorem Bmu_pos {μ : ℝ} (hμ : μ < 1) : 0 < Bmu μ :=
  MuSmoothAux2.Bmu_pos hμ

/-- `P_c = 4K((1 + μ)B + (1 − μ)D)`. -/
theorem Pc_eq {μ : ℝ} (hμ : μ < 1) :
    Pc μ = 4 * Kmu μ * ((1 + μ) * Bmu μ + (1 - μ) * Dmu μ) :=
  MuSmoothAux4.Pc_eq hμ

/-- `P_c > 0` for `μ ∈ (−1, 1)`. -/
theorem Pc_pos {μ : ℝ} (hμ₁ : -1 < μ) (hμ : μ < 1) : 0 < Pc μ :=
  MuSmoothAux4.Pc_pos hμ₁ hμ

/-- `Δ = K² − μD² > 0` for `μ < 1` (`μD² ≤ max(0, D²) < K²` since `0 < D < K`). -/
theorem Dl_pos {μ : ℝ} (hμ : μ < 1) : 0 < Dl μ :=
  MuSmoothAux4.Dl_pos hμ

/-- `1 − μ > 0` for `μ < 1` (recorded for the list of positivity facts). -/
theorem one_sub_mu_pos {μ : ℝ} (hμ : μ < 1) : 0 < 1 - μ := by
  linarith

/-- `α = √(3/8) > 0`. -/
theorem alphaC_pos : 0 < alphaC :=
  MuSmoothAux4.alphaC_pos

/-- `ℓ² − α²μ = (3/2)(1 − μ)` for `μ ≤ 4/3`. -/
theorem ellC_sq_sub {μ : ℝ} (hμ : μ ≤ 4 / 3) : ellC μ ^ 2 - alphaC ^ 2 * μ = 3 / 2 * (1 - μ) :=
  MuSmoothAux4.ellC_sq_sub hμ

/-- `P_c` is `C^∞` on `(−∞, 1)`. -/
theorem Pc_contDiffOn : ContDiffOn ℝ ∞ Pc (Set.Iio 1) :=
  MuSmoothAux4.Pc_contDiffOn

/-- `Δ` is `C^∞` on `(−∞, 1)`. -/
theorem Dl_contDiffOn : ContDiffOn ℝ ∞ Dl (Set.Iio 1) :=
  MuSmoothAux4.Dl_contDiffOn

/-- `ℓ = (3/2)√(2/3 − μ/2)` is `C^∞` on `(−∞, 4/3)`. -/
theorem ellC_contDiffOn : ContDiffOn ℝ ∞ ellC (Set.Iio (4 / 3)) :=
  MuSmoothAux4.ellC_contDiffOn

/-- `u = Kℓ − αμD` is `C^∞` on `(−∞, 1)`. -/
theorem uC_contDiffOn : ContDiffOn ℝ ∞ uC (Set.Iio 1) :=
  MuSmoothAux4.uC_contDiffOn

/-- `v = αK − Dℓ` is `C^∞` on `(−∞, 1)`. -/
theorem vC_contDiffOn : ContDiffOn ℝ ∞ vC (Set.Iio 1) :=
  MuSmoothAux4.vC_contDiffOn

/-- **`c_ν` is `C^∞` on `(−1, 1)`** (denominator `P_c > 0`). -/
theorem cNu_contDiffOn : ContDiffOn ℝ ∞ cNu (Set.Ioo (-1) 1) :=
  MuSmoothAux4.cNu_contDiffOn

/-- **`c₈` is `C^∞` on `(−1, 1)`** (denominator `(1 − μ)² K P_c > 0`). -/
theorem c8_contDiffOn : ContDiffOn ℝ ∞ c8 (Set.Ioo (-1) 1) :=
  MuSmoothAux4.c8_contDiffOn

/-- **`c₃` is `C^∞` on `(−1, 1)`** (denominator `Δ (ℓ² − α²μ)² > 0`). -/
theorem c3_contDiffOn : ContDiffOn ℝ ∞ c3 (Set.Ioo (-1) 1) :=
  MuSmoothAux4.c3_contDiffOn

/-- **`c₆` is `C^∞` on `(−1, 1)`** (denominator `α Δ (ℓ² − α²μ)² > 0`). -/
theorem c6_contDiffOn : ContDiffOn ℝ ∞ c6 (Set.Ioo (-1) 1) :=
  MuSmoothAux4.c6_contDiffOn

end EinsteinSmallDiameter.AHBuild
