import EinsteinSmallDiameter.AHClassical.EllipticDefs

/-!
# Block B: the inverse modulus `k(t)` with `2 K(k(t)) = t`, and `q(t)`, `E(t)`

Definitions only (no proofs), so that the lemma files about the inverse can be stated against them.
`kOfB t` is *some* `k` with `0 < k < 1`, `2 K(k) = t` (`Exists.choose`) when one exists (that is, for
`t > π`, see `EllipticFacts.kOfB_mem`, `EllipticFacts.two_mul_ellipticK_kOf`), and `0` otherwise.
Uniqueness (`kOfB_eq_of`) comes from strict monotonicity of `K`. The body is literally that of
`AHClassical.kOf` in `Defs.lean` (block A); the name `kOfB` avoids the clash, and
`EllipticBridge.lean` proves `kOf = kOfB`, `qOf = qT`, `Eof = ET`.

In the notation of the Atiyah–Hitchin ODE system: `t = 2K(k)`, `q = 1 − k²`, `E = E(k)`.
-/

namespace EinsteinSmallDiameter.AHClassical

/-- The modulus `k ∈ (0,1)` with `2 K(k) = t` (meaningful for `t > π`). -/
noncomputable def kOfB (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ k : ℝ, 0 < k ∧ k < 1 ∧ 2 * ellipticK k = t then h.choose else 0

/-- `q(t) = 1 − k(t)²`, the complementary parameter as a function of `t = 2K`. -/
noncomputable def qT (t : ℝ) : ℝ := 1 - kOfB t ^ 2

/-- `E(t) = E(k(t))`, the complete elliptic integral of the second kind as a function of `t = 2K`. -/
noncomputable def ET (t : ℝ) : ℝ := ellipticE (kOfB t)

end EinsteinSmallDiameter.AHClassical
