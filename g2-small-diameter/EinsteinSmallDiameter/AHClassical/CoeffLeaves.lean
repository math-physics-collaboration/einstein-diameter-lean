import EinsteinSmallDiameter.AHClassical.Defs
import EinsteinSmallDiameter.AHClassical.EllipticBridge
import EinsteinSmallDiameter.AHClassical.CoeffC13Aux
import EinsteinSmallDiameter.AHClassical.CoeffC2Aux
import EinsteinSmallDiameter.AHClassical.CoeffC4Aux2
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Lemmas of blocks B (interface) and C: the coefficient functions of `t`

Section *Interface to block B*: the facts about `K` and `E` that the derivation uses, stated for the
functions `kOf`, `Eof`, `qOf` of `Defs.lean`. Block B (`AHClassical/EllipticFacts.lean`) proves the
corresponding statements about `ellipticK`, `ellipticE`; each lemma here is then closed by a short
proof from them (`kOf` is `Classical.choose` of the existence statement).

Section *Block C*: algebraic consequences (signs, products, derivative formulas) and the decay of the
differences to Taub–NUT.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter.AHClassical.CoeffLeaves

open EinsteinSmallDiameter.AHClassical

/-! ### Interface to block B -/

/-- **Lemma B1.** For `t > π`, `k(t)` is the modulus: `0 < k(t) < 1` and `2K(k(t)) = t`.
(Block B: `K(0) = π/2`, `K` continuous and strictly increasing on `[0, 1)`, `K → ∞`; intermediate values.) -/
theorem kOf_spec {t : ℝ} (ht : Real.pi < t) :
    0 < kOf t ∧ kOf t < 1 ∧ 2 * ellipticK (kOf t) = t := by
  exact ellBridge_kOf_spec ht

/-- **Lemma B2.** The inequalities `K > E > qK > 0` at `k = k(t)`, in the form used: for `t > π`,
`0 < q < 1`, `0 < E`, `t − 2E > 0`, `2E − qt > 0` (with `t = 2K`). -/
theorem coeff_ineq {t : ℝ} (ht : Real.pi < t) :
    0 < qOf t ∧ qOf t < 1 ∧ 0 < Eof t ∧ 0 < t - 2 * Eof t ∧ 0 < 2 * Eof t - qOf t * t := by
  exact ellBridge_coeff_ineq ht

/-- **Lemma B3.** The Atiyah–Hitchin ODE system: on `t > π`,
`dq/dt = −(1 − q)q/(E − qt/2)`, `dE/dt = q(E − t/2)/(2(E − qt/2))`
(Legendre's `K' = (E − qK)/(kq)`, `E' = (E − K)/k` and the inverse function theorem for `t = 2K(k)`). -/
theorem hasDerivAt_qOf_Eof {t : ℝ} (ht : Real.pi < t) :
    HasDerivAt qOf (-(1 - qOf t) * qOf t / (Eof t - qOf t * t / 2)) t ∧
      HasDerivAt Eof (qOf t * (Eof t - t / 2) / (2 * (Eof t - qOf t * t / 2))) t := by
  exact ellBridge_hasDerivAt_qOf_Eof ht

/-- **Lemma B4.** Smoothness of `q` and `E` on `(π, ∞)`. -/
theorem contDiffOn_qOf_Eof :
    ContDiffOn ℝ ∞ qOf (Set.Ioi Real.pi) ∧ ContDiffOn ℝ ∞ Eof (Set.Ioi Real.pi) := by
  exact ellBridge_contDiffOn_qOf_Eof

/-- **Lemma B5.** Decay: `q` and `E − 1` with all their derivatives are `O((1 + t)^N e^{−t})` on `t ≥ 4`
(`0 ≤ E − 1 ≤ qK`, `K ≤ ½ log(1/q) + C`, then induction on the
order through the Atiyah–Hitchin ODE system). `iteratedDeriv` is global, but `q`, `E` are smooth near every `t ≥ 4`
(B4), so it is the true derivative there. -/
theorem decay_qOf_Eof (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), ∀ t : ℝ, 4 ≤ t →
      |iteratedDeriv n qOf t| + |iteratedDeriv n (fun s ↦ Eof s - 1) t| ≤
        C * (1 + t) ^ N * Real.exp (-t) := by
  exact ellBridge_decay_qOf_Eof n

/-! ### Block C -/

/-- **Lemma C1.** Signs and products: for `t > π`,
`a² , b², c² > 0`, `a = √a² > 0`, `b > 0`, `c < 0`, `ab = t(t − 2E)`, `bc = −2tE`, `ca = −2tE + t²q`,
`b² = bSqT`. From B2 by `field_simp`/`Real.sqrt` algebra. -/
theorem coeff_products {t : ℝ} (ht : Real.pi < t) :
    0 < aSqT t ∧ 0 < bSqT t ∧ 0 < cSqT t ∧ 0 < aT t ∧ 0 < bT t ∧ cT t < 0 ∧
      aT t * bT t = abT t ∧ bT t * cT t = bcT t ∧ cT t * aT t = caT t ∧
      aT t ^ 2 = aSqT t ∧ bT t ^ 2 = bSqT t ∧ cT t ^ 2 = cSqT t := by
  exact c13_coeff_products ht

/-- **Lemma C2.** The derivatives of the coefficient functions, in a form without square roots
(`(bc)' = a − b − c` and cyclically with `' = d/ds`, `ds = −(b/t) dt`, and
the Atiyah–Hitchin ODE system multiplied by `2a`): for `t > π`,
`d(a²)/dt = −(ab/(t·bc))(b² − 2bc + c² − a²)`, `d(b²)/dt = −(b²/(t·ca))(c² − 2ca + a² − b²)`,
`d(c²)/dt = −(bc/(t·ab))(a² − 2ab + b² − c²)`, `d(ab)/dt = −(bc − ab − b²)/t`,
`d(bc)/dt = −(ab − b² − bc)/t`, `d(ca)/dt = −(b² − bc − ab)/t`.
From B3 by the chain rule and `field_simp` (B2 for the denominators). -/
theorem hasDerivAt_coeffs {t : ℝ} (ht : Real.pi < t) :
    HasDerivAt aSqT (-(abT t / (t * bcT t)) * (bSqT t - 2 * bcT t + cSqT t - aSqT t)) t ∧
    HasDerivAt bSqT (-(bSqT t / (t * caT t)) * (cSqT t - 2 * caT t + aSqT t - bSqT t)) t ∧
    HasDerivAt cSqT (-(bcT t / (t * abT t)) * (aSqT t - 2 * abT t + bSqT t - cSqT t)) t ∧
    HasDerivAt abT (-(bcT t - abT t - bSqT t) / t) t ∧
    HasDerivAt bcT (-(abT t - bSqT t - bcT t) / t) t ∧
    HasDerivAt caT (-(bSqT t - bcT t - abT t) / t) t := by
  exact CoeffC2Aux.hasDerivAt_coeffs' ht

/-- **Lemma C3.** Smoothness of the coefficient functions on `(π, ∞)` (from B4; they are rational in
`t, E, q` with non-vanishing denominators by B2). -/
theorem contDiffOn_coeffs :
    ContDiffOn ℝ ∞ aSqT (Set.Ioi Real.pi) ∧ ContDiffOn ℝ ∞ bSqT (Set.Ioi Real.pi) ∧
      ContDiffOn ℝ ∞ cSqT (Set.Ioi Real.pi) ∧ ContDiffOn ℝ ∞ abT (Set.Ioi Real.pi) ∧
      ContDiffOn ℝ ∞ bcT (Set.Ioi Real.pi) ∧ ContDiffOn ℝ ∞ caT (Set.Ioi Real.pi) := by
  exact c13_contDiffOn_coeffs

/-- The Taub–NUT values of the coefficient functions: `a₀² = b₀² = t²V = t(t − 2)`, `c₀² = 4/V`,
`a₀b₀ = t(t − 2)`, `b₀c₀ = c₀a₀ = −2t` (`V = 1 − 2/t`). -/
noncomputable def tnCoeff (i : Fin 7) (t : ℝ) : ℝ :=
  ![t * (t - 2), t * (t - 2), 4 * t / (t - 2), t * (t - 2), -2 * t, -2 * t, (t - 2) / t] i

/-- The classical coefficient functions in the order of `tnCoeff`: `a², b², c², ab, bc, ca, b²/t²`. -/
noncomputable def clCoeff (i : Fin 7) (t : ℝ) : ℝ :=
  ![aSqT t, bSqT t, cSqT t, abT t, bcT t, caT t, bSqT t / t ^ 2] i

/-- **Lemma C4.** The coefficient functions differ from their Taub–NUT values by `O((1 + t)^N e^{−t})`
with all derivatives, on `t ≥ 4` (the ratios are
`1 + (polynomial)·e^{−t}`). From B4, B5 by the Leibniz and quotient rules (denominators
`2E`, `2E − qt`, `t − 2E` bounded below on `t ≥ 4`). -/
theorem decay_coeffs (i : Fin 7) (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), ∀ t : ℝ, 4 ≤ t →
      |iteratedDeriv n (fun s ↦ clCoeff i s - tnCoeff i s) t| ≤ C * (1 + t) ^ N * Real.exp (-t) := by
  exact coeffC4_decay_coeffs i n

end EinsteinSmallDiameter.AHClassical.CoeffLeaves
