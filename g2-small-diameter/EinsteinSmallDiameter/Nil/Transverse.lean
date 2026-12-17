import EinsteinSmallDiameter.Nil.Group
import Mathlib.Logic.Equiv.Prod

/-!
# The transverse-coordinates lemma (algebraic core, for the plane `P = N_σ`)

For `P = N_σ = {y⁴=y⁵=y⁶=0}` the map `(n,X) ↦ n·exp(X)` is a polynomial bijection with polynomial
inverse, and the transverse coordinates are `X_P = (L₂y⁴, L₃y⁵, L_T(y⁶-y²y⁵-y³y⁴))`.  Not formalised:
smoothness (diffeomorphism), the general plane `P = g_P N_F` (which reduces to `N_σ` by
left-invariance and the affine transport lemma), the identification with the transverse frame.
-/

namespace EinsteinSmallDiameter.Nil

open H

noncomputable section

/-- The one-parameter subgroup with initial velocity `x⁴∂₄ + x⁵∂₅ + x⁶∂₆`:
`t ↦ (½t²x⁴x⁵, 0, 0, tx⁴, tx⁵, tx⁶)` (proof of the transverse-coordinates lemma). -/
def expT (x4 x5 x6 t : ℝ) : H := ⟨t ^ 2 * x4 * x5 / 2, 0, 0, t * x4, t * x5, t * x6⟩

/-- `expT` is a one-parameter subgroup: `exp((s+t)x) = exp(sx)·exp(tx)`, `exp(0) = 1`. -/
theorem expT_add (x4 x5 x6 s t : ℝ) :
    expT x4 x5 x6 (s + t) = expT x4 x5 x6 s * expT x4 x5 x6 t := by
  ext <;> simp [expT] <;> ring

theorem expT_zero (x4 x5 x6 : ℝ) : expT x4 x5 x6 0 = 1 := by
  ext <;> simp [expT]

/-- `(n¹,n²,n³,0,0,0)·(½x⁴x⁵, 0, 0, x⁴, x⁵, x⁶) = (n¹+½x⁴x⁵, n², n³, x⁴, x⁵, x⁶+n²x⁵+n³x⁴)`. -/
theorem transverse_product (n1 n2 n3 x4 x5 x6 : ℝ) :
    (⟨n1, n2, n3, 0, 0, 0⟩ : H) * expT x4 x5 x6 1 =
      ⟨n1 + x4 * x5 / 2, n2, n3, x4, x5, x6 + n2 * x5 + n3 * x4⟩ := by
  ext <;> simp [expT]

/-- The map `(n, X) ↦ n·exp(X)` from `N_σ × ℝ³` (with `n = (n¹,n²,n³)`, `X = (x⁴,x⁵,x⁶)`) to `H`,
together with its polynomial inverse: a bijection `(ℝ³) × (ℝ³) ≃ H`
(the transverse-coordinates lemma for `P = N_σ`: "a polynomial bijection of `ℝ⁶` with polynomial inverse"). -/
def transvEquiv : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ≃ H where
  toFun p := ⟨p.1.1 + p.2.1 * p.2.2.1 / 2, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1,
    p.2.2.2 + p.1.2.1 * p.2.2.1 + p.1.2.2 * p.2.1⟩
  invFun y := ((y.y1 - y.y4 * y.y5 / 2, y.y2, y.y3),
    (y.y4, y.y5, y.y6 - y.y2 * y.y5 - y.y3 * y.y4))
  left_inv p := by
    obtain ⟨⟨n1, n2, n3⟩, ⟨x4, x5, x6⟩⟩ := p
    simp only [Prod.mk.injEq]
    exact ⟨⟨by ring, trivial⟩, trivial, trivial, by ring⟩
  right_inv y := by ext <;> simp <;> ring

/-- `transvEquiv (n, X) = n·exp(X)`. -/
theorem transvEquiv_eq (n1 n2 n3 x4 x5 x6 : ℝ) :
    transvEquiv ((n1, n2, n3), (x4, x5, x6)) = ⟨n1, n2, n3, 0, 0, 0⟩ * expT x4 x5 x6 1 := by
  rw [transverse_product]; rfl

/-- Transverse-coordinates lemma: for `P = N_σ`, the transverse coordinates
`X_P = (L₂ y⁴, L₃ y⁵, L_T (y⁶ - y²y⁵ - y³y⁴))`, as a function on `H`. -/
def XP (L2 L3 LT : ℝ) (y : H) : ℝ × ℝ × ℝ :=
  (L2 * y.y4, L3 * y.y5, LT * (y.y6 - y.y2 * y.y5 - y.y3 * y.y4))

/-- `X_P(n·exp(X)) = (L₂x⁴, L₃x⁵, L_Tx⁶)`: with `X = (x⁴,x⁵,x⁶)` identified with the transverse
frame coefficients `(L₂x⁴, L₃x⁵, L_Tx⁶)` (proof of the transverse-coordinates lemma). -/
theorem XP_transvEquiv (L2 L3 LT : ℝ) (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    XP L2 L3 LT (transvEquiv p) = (L2 * p.2.1, L3 * p.2.2.1, LT * p.2.2.2) := by
  obtain ⟨⟨n1, n2, n3⟩, ⟨x4, x5, x6⟩⟩ := p
  simp only [XP, transvEquiv, Equiv.coe_fn_mk]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only []
  ring

/-- The subgroup `N_σ = {y⁴ = y⁵ = y⁶ = 0}` (the lemma on the planes, (b)). -/
def N0 : Subgroup H where
  carrier := {y | y.y4 = 0 ∧ y.y5 = 0 ∧ y.y6 = 0}
  mul_mem' := by
    rintro a b ⟨a4, a5, a6⟩ ⟨b4, b5, b6⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [a4, a5, a6, b4, b5, b6]
  one_mem' := ⟨rfl, rfl, rfl⟩
  inv_mem' := by
    rintro a ⟨a4, a5, a6⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [a4, a5, a6]

/-- The elements of `N_σ` are the `(n¹,n²,n³,0,0,0)`, i.e. the first component of `transvEquiv`. -/
theorem mem_N0_iff (y : H) : y ∈ N0 ↔ ∃ n1 n2 n3 : ℝ, y = ⟨n1, n2, n3, 0, 0, 0⟩ := by
  constructor
  · rintro ⟨h4, h5, h6⟩
    exact ⟨y.y1, y.y2, y.y3, by ext <;> simp [h4, h5, h6]⟩
  · rintro ⟨n1, n2, n3, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

end

end EinsteinSmallDiameter.Nil
