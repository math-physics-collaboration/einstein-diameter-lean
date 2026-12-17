import EinsteinSmallDiameter.AHBuild.Defs
import EinsteinSmallDiameter.AHBuild.MuSmooth
import EinsteinSmallDiameter.AHClassical.EllipticBridge
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import EinsteinSmallDiameter.AHBuild.LandenAux2
import EinsteinSmallDiameter.AHBuild.LandenAux3

/-!
# The classical variables and the Landen variable `k₁`

The bridge between the classical description (`t = 2K(k)`, `E = E(k)`, `q = 1 − k²`; `kOf`, `Eof`, `qOf`,
`aSqT`, `bSqT`, `cSqT` of `AHClassical/Defs.lean`, `aSq`, `bSq`, `cSq` of `AHClassical/Package.lean`) and the
Landen variable of the construction, `k₁ = (1 − k')/(1 + k')`, `k' = √(1 − k²)`, `μ = k₁²`
(`k1OfT`, `Kmu`, `Emu`, `Dmu`, `Bmu`, `Pc`, `Dl`, `cNu`, `c8`, `c3`, `c6` of `AHBuild/Defs.lean`).

Write `K₁ = Kmu μ`, `E₁ = Emu μ`, `D₁ = Dmu μ`, `B₁ = Bmu μ`, `Δ = Dl μ`, `P_c = Pc μ`.

* bridges: `Kmu (k²) = ellipticK k = legendreK k`, the same for `E`;
* Landen (Tau Ceti `legendreK_eq_one_add_mul_legendreK`, `legendreEc_eq_one_add_mul_legendreEc`): for `t > π`,
  `k₁ ∈ (0, 1)`, `k = 2√k₁/(1 + k₁)`, `q = ((1 − k₁)/(1 + k₁))²`, `t = 2(1 + k₁)K₁`,
  `E = (2E₁ − (1 − μ)K₁)/(1 + k₁)`;
* closed forms: `t − 2E = 4k₁(K₁ + k₁D₁)/(1 + k₁)`, `2E − qt = 4k₁(K₁ − k₁D₁)/(1 + k₁)`, `2Et = P_c`,
  `a² = 64μK₁²Δ/P_c`, `b² = P_c(K₁ + k₁D₁)/(K₁ − k₁D₁)`, `c² = P_c(K₁ − k₁D₁)/(K₁ + k₁D₁)`,
  `dk₁/dt = (1 − k₁)/(2(K₁ − k₁D₁))`, `b²/t² = h (dk₁/dt)²` with `h = P_cΔ/((1 − μ)²K₁²)`, and the cone
  identity `h = a²/(4μ) + μ · 8K₁B₁Δ(P_c + 4(1 − μ)K₁²)/((1 − μ)²K₁²P_c)` (as functions of `μ`);
* the radial function `rOfMu`: `rOfMu (k₁²) = t`, `rOfMu μ = 2K(2√√μ/(1 + √μ))`, its inverse `k1OfT`,
  monotonicity and limits (for F9, P3, P4);
* the profile `t ↦ LamK1 (k1OfT t)`: derivative and smoothness (for P1, P8 with G-frame `hasFDerivAt_PhiZ`);
* **for P8 `metric_eq`**: the four coefficient identities in the form of G-eqv's `Gform_diag`
  (`metric_coeff_sigma1`, `metric_coeff_sigma2`, `metric_coeff_sigma3`, `metric_coeff_dt`), stated with the
  hypotheses of `metric_eq` (`0 < k < 1`, `2K(k) = t`) and the coefficients `aSq t (ellipticE k) (1 − k²)` etc.

The identities `K − E = μD`, `E − (1 − μ)K = μB`, positivity: `MuSmooth.lean`.
-/

open scoped ContDiff Topology
open Filter EinsteinSmallDiameter.Construction EinsteinSmallDiameter.AHClassical

namespace EinsteinSmallDiameter.AHBuild

/-! ### Bridges between the three definitions of `K` and `E` -/

/-- `K` in the parameter at `μ = k²` is `K` in the modulus: `Kmu (k²) = ellipticK k` (all `k`). -/
theorem Kmu_sq_eq_ellipticK (k : ℝ) : Kmu (k ^ 2) = ellipticK k := by
  exact LandenAux1.Kmu_sq k

/-- `Emu (k²) = ellipticE k` (all `k`). -/
theorem Emu_sq_eq_ellipticE (k : ℝ) : Emu (k ^ 2) = ellipticE k := by
  exact LandenAux1.Emu_sq k

/-- The project's `K` is Tau Ceti's: `ellipticK k = legendreK k` (all `k`; `legendreF_integrand_eq_inv_sqrt`). -/
theorem ellipticK_eq_legendreK (k : ℝ) : ellipticK k = TauCeti.Real.legendreK k := by
  exact LandenAux1.K_eq_legendre k

/-- The project's `E` is Tau Ceti's: `ellipticE k = legendreEc k` (all `k`). -/
theorem ellipticE_eq_legendreEc (k : ℝ) : ellipticE k = TauCeti.Real.legendreEc k := by
  exact LandenAux1.E_eq_legendre k

/-- Uniqueness of the modulus: `0 < k < 1` and `2K(k) = t` give `kOf t = k`. -/
theorem kOf_eq_of_ellipticK {t k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 2 * ellipticK k = t) :
    kOf t = k := by
  exact LandenAux1.kOf_eq hk0 hk1 ht

/-- `2K(k) > π` for `0 < k < 1`. -/
theorem pi_lt_two_mul_ellipticK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : Real.pi < 2 * ellipticK k := by
  exact LandenAux1.pi_lt_twoK hk0 hk1

/-! ### Landen's transformation at `t > π` -/

/-- `k₁ = k1OfT t ∈ (0, 1)` for `t > π`. -/
theorem k1OfT_mem {t : ℝ} (ht : Real.pi < t) : 0 < k1OfT t ∧ k1OfT t < 1 := by
  exact LandenAux1.k1_mem ht

/-- `k = 2√k₁/(1 + k₁)` (the ascending Landen map inverts `k1OfT`). -/
theorem kOf_eq_landen {t : ℝ} (ht : Real.pi < t) :
    kOf t = 2 * Real.sqrt (k1OfT t) / (1 + k1OfT t) := by
  exact LandenAux1.kOf_landen ht

/-- `q = 1 − k² = ((1 − k₁)/(1 + k₁))²`. -/
theorem qOf_eq_landen {t : ℝ} (ht : Real.pi < t) :
    qOf t = ((1 - k1OfT t) / (1 + k1OfT t)) ^ 2 := by
  exact LandenAux1.qOf_landen ht

/-- **Landen for `K`.** `t = 2K(k) = 2(1 + k₁)K₁`, `K₁ = Kmu (k₁²)`. -/
theorem t_eq_landen {t : ℝ} (ht : Real.pi < t) :
    t = 2 * (1 + k1OfT t) * Kmu (k1OfT t ^ 2) := by
  exact LandenAux1.t_landen ht

/-- **Landen for `E`.** `E(k) = (2E₁ − (1 − μ)K₁)/(1 + k₁)`, `μ = k₁²`. -/
theorem Eof_eq_landen {t : ℝ} (ht : Real.pi < t) :
    Eof t = (2 * Emu (k1OfT t ^ 2) - (1 - k1OfT t ^ 2) * Kmu (k1OfT t ^ 2)) / (1 + k1OfT t) := by
  exact LandenAux1.E_landen ht

/-- The radial function at the Landen variable: `rOfMu (k₁²) = 2(1 + k₁)K₁ = t` (lemma P3). -/
theorem rOfMu_k1OfT_sq {t : ℝ} (ht : Real.pi < t) : rOfMu (k1OfT t ^ 2) = t := by
  exact LandenAux1.rOfMu_k1 ht

/-- `K₁ − k₁D₁ > 0` for `|k₁| < 1`, `μ = k₁²` (`0 < D₁ < K₁`). -/
theorem landen_K_sub_kD_pos {k1 : ℝ} (h0 : -1 < k1) (h1 : k1 < 1) :
    0 < Kmu (k1 ^ 2) - k1 * Dmu (k1 ^ 2) := by
  exact LandenAux1.KsubD_pos h0 h1

/-- `K₁ + k₁D₁ > 0` for `|k₁| < 1`. -/
theorem landen_K_add_kD_pos {k1 : ℝ} (h0 : -1 < k1) (h1 : k1 < 1) :
    0 < Kmu (k1 ^ 2) + k1 * Dmu (k1 ^ 2) := by
  exact LandenAux1.KaddD_pos h0 h1

/-! ### Closed forms of the coefficients in the Landen variable -/

/-- `t − 2E = 4k₁(K₁ + k₁D₁)/(1 + k₁)`. -/
theorem t_sub_two_Eof_landen {t : ℝ} (ht : Real.pi < t) :
    t - 2 * Eof t =
      4 * k1OfT t * (Kmu (k1OfT t ^ 2) + k1OfT t * Dmu (k1OfT t ^ 2)) / (1 + k1OfT t) := by
  exact (LandenAux1.core_at ht).1

/-- `2E − qt = 4k₁(K₁ − k₁D₁)/(1 + k₁)`. -/
theorem two_Eof_sub_landen {t : ℝ} (ht : Real.pi < t) :
    2 * Eof t - qOf t * t =
      4 * k1OfT t * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)) / (1 + k1OfT t) := by
  exact (LandenAux1.core_at ht).2.1

/-- `2Et = P_c(μ) = −bc`. -/
theorem two_Eof_mul_landen {t : ℝ} (ht : Real.pi < t) : 2 * Eof t * t = Pc (k1OfT t ^ 2) := by
  exact (LandenAux1.core_at ht).2.2

/-- `a² = 64μK₁²Δ/P_c`. -/
theorem aSqT_landen {t : ℝ} (ht : Real.pi < t) :
    aSqT t = 64 * k1OfT t ^ 2 * Kmu (k1OfT t ^ 2) ^ 2 * Dl (k1OfT t ^ 2) / Pc (k1OfT t ^ 2) := by
  exact LandenAux1.aSqT_closed ht

/-- `b² = P_c(K₁ + k₁D₁)/(K₁ − k₁D₁)`. -/
theorem bSqT_landen {t : ℝ} (ht : Real.pi < t) :
    bSqT t = Pc (k1OfT t ^ 2) * (Kmu (k1OfT t ^ 2) + k1OfT t * Dmu (k1OfT t ^ 2)) /
      (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)) := by
  exact LandenAux1.bSqT_closed ht

/-- `c² = P_c(K₁ − k₁D₁)/(K₁ + k₁D₁)`. -/
theorem cSqT_landen {t : ℝ} (ht : Real.pi < t) :
    cSqT t = Pc (k1OfT t ^ 2) * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)) /
      (Kmu (k1OfT t ^ 2) + k1OfT t * Dmu (k1OfT t ^ 2)) := by
  exact LandenAux1.cSqT_closed ht

/-- **The derivative of the Landen variable.** `dk₁/dt = (1 − k₁)/(2(K₁ − k₁D₁))` for `t > π`
(chain rule through `kOf`, `AHClassical.kOfB_hasDerivAt`). -/
theorem k1OfT_hasDerivAt {t : ℝ} (ht : Real.pi < t) :
    HasDerivAt k1OfT
      ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)))) t := by
  exact LandenAux2.k1_hasDerivAt ht

/-- `k1OfT` is `C^∞` on `(π, ∞)`. -/
theorem k1OfT_contDiffOn : ContDiffOn ℝ ∞ k1OfT (Set.Ioi Real.pi) := by
  exact LandenAux2.k1_contDiffOn

/-- `b²/t² = h · (dk₁/dt)²` with `h = (b²/t²)(dt/dk₁)² = P_cΔ/((1 − μ)²K₁²)`. -/
theorem bSqT_div_sq_landen {t : ℝ} (ht : Real.pi < t) :
    bSqT t / t ^ 2 =
      Pc (k1OfT t ^ 2) * Dl (k1OfT t ^ 2) / ((1 - k1OfT t ^ 2) ^ 2 * Kmu (k1OfT t ^ 2) ^ 2) *
        ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)))) ^ 2 := by
  exact LandenAux1.bSqT_div_closed ht

/-- **The cone identity** (as functions of `μ ∈ (−1, 1)`, also at `μ = 0`):
`h = a²/(4μ) + μ · 8K B Δ(P_c + 4(1 − μ)K²)/((1 − μ)²K²P_c)`, with `h = P_cΔ/((1 − μ)²K²)` and
`a²/(4μ) = 16K²Δ/P_c`. Equivalently `(h − a²/(4μ))/μ = (9/16) c₈ · …`, the numerator of `c8`. -/
theorem landen_cone_identity {μ : ℝ} (h0 : -1 < μ) (h1 : μ < 1) :
    Pc μ * Dl μ / ((1 - μ) ^ 2 * Kmu μ ^ 2) =
      16 * Kmu μ ^ 2 * Dl μ / Pc μ +
        μ * (8 * Kmu μ * Bmu μ * Dl μ * (Pc μ + 4 * (1 - μ) * Kmu μ ^ 2) /
          ((1 - μ) ^ 2 * Kmu μ ^ 2 * Pc μ)) := by
  exact LandenAux1.cone h0 h1

/-! ### The radial function `rOfMu` (lemmas F9, P3, P4) -/

/-- `rOfMu μ = 2K(k)` with `k = 2√k₁/(1 + k₁)`, `k₁ = √μ`, for `μ ∈ [0, 1)`. -/
theorem rOfMu_eq_two_mul_ellipticK {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ < 1) :
    rOfMu μ = 2 * ellipticK (2 * Real.sqrt (Real.sqrt μ) / (1 + Real.sqrt μ)) := by
  exact LandenAux2.rOfMu_eq_K h0 h1

/-- `rOfMu 0 = π` (the bolt). -/
theorem rOfMu_zero : rOfMu 0 = Real.pi := by
  exact LandenAux2.rOfMu_zero'

/-- `rOfMu μ > π` for `μ ∈ (0, 1)`. -/
theorem pi_lt_rOfMu {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) : Real.pi < rOfMu μ := by
  exact LandenAux2.pi_lt_rOfMu' h0 h1

/-- **`k1OfT` inverts `rOfMu`**: `k1OfT (rOfMu μ) = √μ` for `μ ∈ (0, 1)` (lemma P4). -/
theorem k1OfT_rOfMu {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) : k1OfT (rOfMu μ) = Real.sqrt μ := by
  exact LandenAux2.k1_rOfMu h0 h1

/-- `rOfMu` is strictly increasing on `[0, 1)`. -/
theorem rOfMu_strictMonoOn : StrictMonoOn rOfMu (Set.Ico 0 1) := by
  exact LandenAux2.rOfMu_strictMono

/-- `rOfMu μ → ∞` as `μ → 1⁻`. -/
theorem rOfMu_tendsto_one : Tendsto rOfMu (𝓝[<] 1) atTop := by
  exact LandenAux2.rOfMu_tendsto

/-! ### The profile `t ↦ Λ(k₁(t))` (lemmas P1, P8; G-frame `hasFDerivAt_PhiZ`) -/

/-- **Derivative of the profile.** For `t > π`, with `k₁ = k1OfT t`, `μ = k₁²`, `λ₁ = lamTop μ`,
`d = dk₁/dt = (1 − k₁)/(2(K₁ − k₁D₁))` and `λ₁' = −k₁d/(2λ₁)`:
`d/dt LamK1 (k1OfT t) = diag(λ₁', −λ₁'/2 + αd, −λ₁'/2 − αd)`. -/
theorem hasDerivAt_LamK1_k1OfT {t : ℝ} (ht : Real.pi < t) :
    HasDerivAt (fun s => LamK1 (k1OfT s))
      (mdiag (-(k1OfT t * ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2))))) /
          (2 * lamTop (k1OfT t ^ 2)))
        (-(-(k1OfT t * ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2))))) /
            (2 * lamTop (k1OfT t ^ 2))) / 2 +
          alphaC * ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)))))
        (-(-(k1OfT t * ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2))))) /
            (2 * lamTop (k1OfT t ^ 2))) / 2 -
          alphaC * ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2))))))
      t := by
  exact LandenAux2.LamK1_hasDerivAt ht

/-- The profile `t ↦ LamK1 (k1OfT t)` is `C^∞` at every `t > π`. -/
theorem contDiffAt_LamK1_k1OfT {t : ℝ} (ht : Real.pi < t) :
    ContDiffAt ℝ ∞ (fun s => LamK1 (k1OfT s)) t := by
  exact LandenAux2.LamK1_contDiffAt ht

/-! ### The coefficient identities for P8 `metric_eq`

Hypotheses as in `metric_eq`: `0 < k < 1`, `2K(k) = t` (`t = sqNorm z`); `k₁ = k1OfT t`, `μ = k₁²`,
`n = αk₁`, `d = (1 − k₁)/(2(K₁ − k₁D₁))` (`= dk₁/dt`). In G-eqv's `Gform_diag` at `Λ = LamK1 k₁`, with
`X = Λ'dt + [σ̂, Λ]` (G-frame): the `σ₁²` coefficient is `2c_ν(2n)²`, the `σ₂²` coefficient
`(c₃ − nc₆)(λ₁ − λ₃)²`, the `σ₃²` coefficient `(c₃ + nc₆)(λ₁ − λ₂)²`, the `dt²` coefficient
`(c_ν/2 + c₈n²)(2αd)²` (`λ₂' − λ₃' = 2αd`, and `λ₂'² + λ₃'² − λ₁'²/2 = (2αd)²/2`). -/

/-- `σ₁²`: `a² = 2c_ν(2αk₁)²`. -/
theorem metric_coeff_sigma1 {t k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 2 * ellipticK k = t) :
    aSq t (ellipticE k) (1 - k ^ 2) = 2 * cNu (k1OfT t ^ 2) * (2 * (alphaC * k1OfT t)) ^ 2 := by
  exact LandenAux3.coeff_sigma1 hk0 hk1 ht

/-- `σ₂²`: `b² = (c₃ − αk₁c₆)(λ₁ − λ₃)²`, `λ₃ = −λ₁/2 − αk₁`. -/
theorem metric_coeff_sigma2 {t k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 2 * ellipticK k = t) :
    bSq t (ellipticE k) (1 - k ^ 2) =
      (c3 (k1OfT t ^ 2) - alphaC * k1OfT t * c6 (k1OfT t ^ 2)) *
        (lamTop (k1OfT t ^ 2) - (-lamTop (k1OfT t ^ 2) / 2 - alphaC * k1OfT t)) ^ 2 := by
  exact LandenAux3.coeff_sigma2 hk0 hk1 ht

/-- `σ₃²`: `c² = (c₃ + αk₁c₆)(λ₁ − λ₂)²`, `λ₂ = −λ₁/2 + αk₁`. -/
theorem metric_coeff_sigma3 {t k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 2 * ellipticK k = t) :
    cSq t (ellipticE k) (1 - k ^ 2) =
      (c3 (k1OfT t ^ 2) + alphaC * k1OfT t * c6 (k1OfT t ^ 2)) *
        (lamTop (k1OfT t ^ 2) - (-lamTop (k1OfT t ^ 2) / 2 + alphaC * k1OfT t)) ^ 2 := by
  exact LandenAux3.coeff_sigma3 hk0 hk1 ht

/-- `dt²`: `b²/t² = (c_ν/2 + c₈(αk₁)²)(2αd)²`, `d = (1 − k₁)/(2(K₁ − k₁D₁)) = dk₁/dt`. -/
theorem metric_coeff_dt {t k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 2 * ellipticK k = t) :
    bSq t (ellipticE k) (1 - k ^ 2) / t ^ 2 =
      (cNu (k1OfT t ^ 2) / 2 + c8 (k1OfT t ^ 2) * (alphaC * k1OfT t) ^ 2) *
        (2 * (alphaC * ((1 - k1OfT t) /
          (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)))))) ^ 2 := by
  exact LandenAux3.coeff_dt hk0 hk1 ht

end EinsteinSmallDiameter.AHBuild
