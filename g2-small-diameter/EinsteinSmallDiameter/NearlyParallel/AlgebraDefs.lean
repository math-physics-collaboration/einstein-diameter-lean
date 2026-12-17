import EinsteinSmallDiameter.G2.StandardCoeff
import EinsteinSmallDiameter.G2.StandardCoeffIdentities
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Pointwise algebra for L1 (nearly parallel G₂ ⇒ Einstein), in coordinates

Everything here is finite linear algebra on real arrays indexed by `Fin 7`, with the integer
tables `G2.phiC`, `G2.psiC` of the standard forms `φ₀`, `ψ₀ = ⋆φ₀` (`StandardCoeff.lean`;
`vol = -e⁰¹²³⁴⁵⁶`). No manifolds. The geometric files turn tensors at a point into
such arrays by evaluating them on a G₂ frame.

Conventions: `phiR i j k = φ₀(e_i, e_j, e_k)`, `psiR i j k l = ψ₀(e_i, …, e_l)`, `dl` = Kronecker,
`W m a b c d = (e^m ∧ φ₀)(e_a, e_b, e_c, e_d)`.

**Cost rule**: no `decide` over more than a few thousand
cases; split table identities per outer index (generate the lemmas by script), or expand sums
with `Fin.sum_univ_succ` and close with `norm_num`/`linear_combination`.

Lemmas (all pointwise algebra): `psi_psi_contract`, `phi_phi_contract1`, `phi_phi_contract2`,
`phi_psi_contract_eq_neg_W`, `eq_iota_psi_of_linT1` (P1), `torsion_eq_smul_id` (P2),
`g2_contract_of_derivation` (P3a), `ricci_eq_zero_of_g2` (P3b).
-/

namespace EinsteinSmallDiameter
namespace NearlyParallel
namespace Alg

open G2

/-- The coefficients `φ₀(e_i, e_j, e_k)` of the standard 3-form, as reals. -/
def phiR (i j k : Fin 7) : ℝ := (phiC i j k : ℝ)

/-- The coefficients `ψ₀(e_i, e_j, e_k, e_l)` of `ψ₀ = ⋆φ₀`, as reals. -/
def psiR (i j k l : Fin 7) : ℝ := (psiC i j k l : ℝ)

/-- Kronecker delta, real-valued. -/
def dl (i j : Fin 7) : ℝ := if i = j then 1 else 0

/-- `W m a b c d = (e^m ∧ φ₀)(e_a, e_b, e_c, e_d)
= δ_{ma} φ_{bcd} - δ_{mb} φ_{acd} + δ_{mc} φ_{abd} - δ_{md} φ_{abc}`. -/
def W (m a b c d : Fin 7) : ℝ :=
  dl m a * phiR b c d - dl m b * phiR a c d + dl m c * phiR a b d - dl m d * phiR a b c

end Alg
end NearlyParallel
end EinsteinSmallDiameter
