import EinsteinSmallDiameter.AHBuild.Defs
import EinsteinSmallDiameter.AHClassical.ModelD8Aux1
import EinsteinSmallDiameter.AHBuild.SpectralAux1
import EinsteinSmallDiameter.AHBuild.SpectralAux2

/-!
# L7: spectral normal form on `S⁴ ∩ Y` and the lift `SO(3) ∋ Q = R(z₀)`

Consumers: M3 `bilY_pos` (diagonalise `S = Q Λ Qᵀ`, including at the bolt `μ = 0`), P4 `param_surj`,
P7 `principal_dense`.

Conventions: the hypotheses on `S` are the three components of G-stereo's `OnS4 S`
(`(∀ i j, S i j = S j i) ∧ mtr S = 0 ∧ mtr (mmul S S) = 1`), so `spec_exists_SO3 h.1 h.2.1 h.2.2 hdet`;
the top eigenvalue is simple iff `−1/(3√6) < mdet S` (the definition of `Yset`). The conclusion
`mmul (mmul (ofSO3 Q) Λ) (mT (ofSO3 Q))` is G-eqv's `cjg (ofSO3 Q) Λ` unfolded. Facts about conjugates of
`Λ` (determinant, `μ`, `S⁴`) are in G-eqv (`mdet_cjg`, `muOfS_cjg`, `mdet_LamK1`, `muOfS_LamK1`) and
G-stereo (`onS4_conj`, `onS4_LamK1`), not here.

Route of (ii) (`spec_exists_RzM_unit`): NOT the quaternion identification; the construction inside the
proof of `AHClassical.ModelD8Aux1.exists_su2_lift_aux` (Hopf section for the third column, then a rotation
about `e₃`), whose lemmas `hopf_section`, `Mz_smul`, `stab_e3` are public.
-/

open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical

namespace EinsteinSmallDiameter.AHBuild

/-- **Uniqueness of `λ₁`.** If `x > 1/√6` and `x³ − x/2 = d` then `lamTopOfDet d = x`
(`x ↦ x³ − x/2` is strictly increasing on `(1/√6, ∞)`). Same statement as G-eqv `lamTopOfDet_eq`. -/
theorem spec_lamTopOfDet_eq {x d : ℝ} (hx : 1 / Real.sqrt 6 < x) (h : x ^ 3 - x / 2 = d) :
    lamTopOfDet d = x := by
  exact SpectralAux2.lamTopOfDet_eq' hx h

/-- **(i) Spectral normal form.** Every traceless symmetric unit `3 × 3` matrix whose top eigenvalue is simple
(`det S > −1/(3√6)`) is `Q Λ(√μ(S)) Qᵀ` with `Q ∈ SO(3)`. Includes the bolt (`μ = 0`, `λ₂ = λ₃`). -/
theorem spec_exists_SO3 {S : M3} (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0)
    (hn : mtr (mmul S S) = 1) (hdet : -1 / (3 * Real.sqrt 6) < mdet S) :
    ∃ Q : SO3, S = mmul (mmul (ofSO3 Q) (LamK1 (Real.sqrt (muOfS S)))) (mT (ofSO3 Q)) := by
  exact (SpectralAux2.spectral_main hsym htr hn hdet).2.2

/-- On `S⁴ ∩ Y`, `λ₁ = lamTopOfDet (det S)` is a root `> 1/√6` of `x³ − x/2 = det S`. -/
theorem spec_lamTopOfDet_spec {S : M3} (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0)
    (hn : mtr (mmul S S) = 1) (hdet : -1 / (3 * Real.sqrt 6) < mdet S) :
    1 / Real.sqrt 6 < lamTopOfDet (mdet S) ∧
      lamTopOfDet (mdet S) ^ 3 - lamTopOfDet (mdet S) / 2 = mdet S := by
  exact (SpectralAux2.spectral_main hsym htr hn hdet).1

/-- On `S⁴ ∩ Y`, `μ(S) ∈ [0, 1)`. -/
theorem spec_muOfS_mem {S : M3} (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0)
    (hn : mtr (mmul S S) = 1) (hdet : -1 / (3 * Real.sqrt 6) < mdet S) :
    0 ≤ muOfS S ∧ muOfS S < 1 := by
  exact (SpectralAux2.spectral_main hsym htr hn hdet).2.1

/-- **(ii) Every rotation is `R(z₀)`** for some `z₀` with `|z₀| = 1`. -/
theorem spec_exists_RzM_unit (Q : SO3) : ∃ z0 : C2, sqNorm z0 = 1 ∧ RzM z0 = ofSO3 Q := by
  exact SpectralAux1.exists_RzM_unit Q

/-- `R(z)` is homogeneous of degree `0` under real scalings: `R(cz) = R(z)` for `c ≠ 0`. -/
theorem spec_RzM_smul {c : ℝ} (hc : c ≠ 0) (z : C2) : RzM (c • z) = RzM z := by
  exact SpectralAux1.RzM_smul hc z

/-- **(ii') Every rotation is `R(z)` on every sphere** `|z|² = t`, `t > 0` (for P4: `z = √t z₀`). -/
theorem spec_exists_RzM (Q : SO3) {t : ℝ} (ht : 0 < t) : ∃ z : C2, sqNorm z = t ∧ RzM z = ofSO3 Q := by
  exact SpectralAux1.exists_RzM Q ht

end EinsteinSmallDiameter.AHBuild
