import EinsteinSmallDiameter.Construction.AtiyahHitchin
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Einstein
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# The abstract Atiyah-Hitchin factor `Y` and the analysis on it
The Kato-type lemma, the cylinder lemma, and Steps 1, 4, 5 of the core Liouville proposition, with
exactly the hypotheses (Y0), (Y1'), (Y2').

`CoreY` = L3's `Construction.AtiyahHitchinData` (which gives (Y0) as clauses AH1, AH2 and (Y2') as
clause AH5) plus the fields of (Y1') that AH4 will imply once it is stated in full (exponential
convergence to Taub-NUT): smoothness of `r` on the end, comparison of `r` with the distance, the
curvature decay `|Rm| ≤ C r⁻³`, the barrier `Δ(r^{-β}) ≤ -c r^{-β-2}`, cubic volume growth.
Fields of `AtiyahHitchinData` NOT used here: the `SO(3)` action (AH3: `rot`, …, `W_rot`) and
`r_rot`.

Hitchin's lemma `Ric = 0` is `CoreRicciFlatAux4.ricciFlat'`. Proved here: `kato_asd` (the Kato-type lemma, pointwise),
`cylinder` (the cylinder lemma, with the field `Φ`), `barrier_comparison` (Step 4 of the core Liouville proposition), `integrable_sq_of_decay`
(Step 4 → 5).
-/

open Filter Set Bundle MeasureTheory
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

open Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The metric of `Y` is continuous (from smooth), so its Riemannian volume is defined. -/
noncomputable instance (AH : AtiyahHitchinData) :
    IsContinuousRiemannianBundle E4 (fun y : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞)

/-- The core factor `Y`: the Atiyah-Hitchin package of L3 plus the (Y1') consequences of its end
clause AH4 (to be derived from AH4 once stated; until then these fields are the hypothesis). -/
structure CoreY where
  /-- (Y0), (Y2') and the radial function: L3's package. -/
  ah : AtiyahHitchinData
  [noncompact : NoncompactSpace ah.Y]
  /-- (Y1'): `r` is smooth on the end `{r > R₀}`, `R₀ > 0`. -/
  R₀ : ℝ
  R₀_pos : 0 < R₀
  r_smooth : ContMDiffOn 𝓘₄ 𝓘(ℝ, ℝ) ∞ ah.r {y | R₀ < ah.r y}
  /-- (Y1'): `dist(y₀, ·) ≤ C(1 + r)`. -/
  y₀ : ah.Y
  Cd : ℝ
  dist_le : ∀ y, dist y₀ y ≤ Cd * (1 + ah.r y)
  /-- (Y1'): `|Rm| ≤ C r⁻³` on the end, all norms being the RIEMANNIAN norms of the tangent spaces
  (this field uses the Riemannian norm, not the norm of the model space `E4`, which depends on the atlas). -/
  Crm : ℝ
  curv_le : ∀ y, R₀ ≤ ah.r y → ∀ u v w : TangentSpace 𝓘₄ y,
    ‖(CovariantDerivative.leviCivitaConnection 𝓘₄ ah.Y).curvatureTensor y u v w‖ ≤
      Crm * ah.r y ^ (-3 : ℝ) * ‖u‖ * ‖v‖ * ‖w‖
  /-- (Y1'): the barrier `Δ(r^{-β}) ≤ -c r^{-β-2}` far out, for each `β ∈ (0,1)`
  (`Δ = div grad`, Tau Ceti's `laplaceBeltrami`). -/
  barrier : ∀ β ∈ Ioo (0 : ℝ) 1, ∃ R c : ℝ, R₀ ≤ R ∧ 0 < c ∧ ∀ y, R ≤ ah.r y →
    TauCeti.Manifold.laplaceBeltrami 𝓘₄ (fun z => ah.r z ^ (-β)) y ≤ -c * ah.r y ^ (-β - 2)
  /-- (Y1'): cubic volume growth. -/
  Cvol : ℝ
  vol_le : ∀ R : ℝ, 1 ≤ R →
    TauCeti.riemannianVolume 𝓘₄ ah.Y {y | ah.r y ≤ R} ≤ ENNReal.ofReal (Cvol * R ^ 3)
  /-- (Y1'') **a strictly subharmonic function** `Φ` on `Y` (`ΔΦ > 0` everywhere).
  It is used in the proof of the cylinder lemma in place of a first Dirichlet eigenfunction (spectral
  theory on bounded domains is not in the libraries). True for the Atiyah–Hitchin manifold:
  `Φ = s²`, `s` the distance to the bolt `ℝP²`, has `Δ s² = 2 + 2 s H ≥ 2`, where `H = (abc)'/(abc)`
  is the mean curvature of the orbits, non-increasing by the Riccati equation (`Ric = 0`) and `→ 0`
  at infinity, hence `≥ 0`. True for every connected non-compact Riemannian manifold (Greene–Wu,
  Ann. Inst. Fourier 25 (1975): a harmonic embedding `h : Y → ℝᴺ` gives `Φ = ∑ hᵢ²`,
  `ΔΦ = 2∑|∇hᵢ|² > 0`). -/
  Φ : ah.Y → ℝ
  Φ_smooth : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ Φ
  Φ_subharmonic : ∀ y, 0 < TauCeti.Manifold.laplaceBeltrami 𝓘₄ Φ y

attribute [instance] CoreY.noncompact

variable (Y : CoreY)

/- Hitchin's lemma (a closed hyperkähler triple is parallel, hence Ricci-flat) is proved in
`CoreRicciFlatAux4.lean`: `CoreRicciFlatAux4.ricciFlat'` (`Ric = 0`) and `CoreRicciFlatAux4.W_parallel'`
(`∇W_i = 0`; also `CoreParallel.W_parallel`). It cannot be stated here: that file imports this one. -/

/-- Algebraic core of `kato_asd`: in the coordinates `(x,y,z)` of the anti-self-dual `ν` and
`t_a = (u_a, v_a, w_a)` of `T a` (components along `e01-e23`, `e02+e13`, `e03-e12`), after solving the
closed/co-closed constraints, `∑ₐ (t_a·ν)² ≤ (2/3)|ν|² ∑ₐ |t_a|²`. Proof: rotate `ν` to an axis; for
`x²+y² > 0` the identity `3 (R-L) (x²+y²)² |ν|² = V₀²+V₁²+V₂²+V₃²` (checked by `ring`), for
`x = y = 0` the identity `3 (R-L) = z² ∑ Wᵢ²`. -/
theorem katoCore (x y z u0 v0 w0 u1 v1 w1 u2 v2 w2 u3 v3 w3 : ℝ)
    (h0 : u0 = v3 - w2) (h1 : v0 = w1 - u3) (h2 : w0 = u2 - v1) (h3 : u1 = -v2 - w3) :
    (x*u0+y*v0+z*w0)^2 + (x*u1+y*v1+z*w1)^2 + (x*u2+y*v2+z*w2)^2 + (x*u3+y*v3+z*w3)^2 ≤
      2/3*(x^2+y^2+z^2)*(u0^2+v0^2+w0^2+u1^2+v1^2+w1^2+u2^2+v2^2+w2^2+u3^2+v3^2+w3^2) := by
  suffices hD : 0 ≤ (2/3*(x^2+y^2+z^2)*((v3 - w2)^2+(w1 - u3)^2+(u2 - v1)^2+(-v2 - w3)^2+v1^2+w1^2+u2^2+v2^2+w2^2+u3^2+v3^2+w3^2)) - ((x*(v3 - w2)+y*(w1 - u3)+z*(u2 - v1))^2 + (x*(-v2 - w3)+y*v1+z*w1)^2 + (x*u2+y*v2+z*w2)^2 + (x*u3+y*v3+z*w3)^2) by
    subst h0 h1 h2 h3
    linarith
  subst h0 h1 h2 h3
  obtain ⟨D, hD⟩ : ∃ D, D = (2/3*(x^2+y^2+z^2)*((v3 - w2)^2+(w1 - u3)^2+(u2 - v1)^2+(-v2 - w3)^2+v1^2+w1^2+u2^2+v2^2+w2^2+u3^2+v3^2+w3^2)) - ((x*(v3 - w2)+y*(w1 - u3)+z*(u2 - v1))^2 + (x*(-v2 - w3)+y*v1+z*w1)^2 + (x*u2+y*v2+z*w2)^2 + (x*u3+y*v3+z*w3)^2) := ⟨_, rfl⟩
  rw [← hD]
  by_cases hρ : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx hy
    have key : 3 * D = z ^ 2 * ((2*v3 + (-1)*w2) ^ 2 + (2*u3 + (-1)*w1) ^ 2 + ((-1)*u2 + (-1)*v1) ^ 2 + ((-1)*w3 + (-2)*v2) ^ 2) := by
      rw [hD]; ring
    have hS : 0 ≤ z ^ 2 * ((2*v3 + (-1)*w2) ^ 2 + (2*u3 + (-1)*w1) ^ 2 + ((-1)*u2 + (-1)*v1) ^ 2 + ((-1)*w3 + (-2)*v2) ^ 2) := by positivity
    linarith
  · have hρ' : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hρ)
    have hn : 0 < (x ^ 2 + y ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by positivity
    have key : 3 * D * ((x ^ 2 + y ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)) = (2*y^2*z^2*v3 + (-1)*y^2*z^2*w2 + (-1)*y^3*z*w3 + 1*y^3*z*v2 + 1*y^4*v3 + (-2)*y^4*w2 + 4*x*y*z^2*u3 + (-2)*x*y*z^2*w1 + 2*x*y^2*z*u2 + (-1)*x*y^2*z*v1 + 2*x*y^3*u3 + (-1)*x*y^3*w1 + (-2)*x^2*z^2*v3 + 1*x^2*z^2*w2 + (-1)*x^2*y*z*w3 + 1*x^2*y*z*v2 + (-3)*x^2*y^2*w2 + 2*x^3*z*u2 + (-1)*x^3*z*v1 + 2*x^3*y*u3 + (-1)*x^3*y*w1 + (-1)*x^4*v3 + (-1)*x^4*w2) ^ 2 + (2*y^2*z^2*u3 + (-1)*y^2*z^2*w1 + 1*y^3*z*u2 + (-2)*y^3*z*v1 + 1*y^4*u3 + 1*y^4*w1 + (-4)*x*y*z^2*v3 + 2*x*y*z^2*w2 + 2*x*y^2*z*w3 + 1*x*y^2*z*v2 + (-2)*x*y^3*v3 + 1*x*y^3*w2 + (-2)*x^2*z^2*u3 + 1*x^2*z^2*w1 + 1*x^2*y*z*u2 + (-2)*x^2*y*z*v1 + 3*x^2*y^2*w1 + 2*x^3*z*w3 + 1*x^3*z*v2 + (-2)*x^3*y*v3 + 1*x^3*y*w2 + (-1)*x^4*u3 + 2*x^4*w1) ^ 2 + ((-1)*y^2*z^2*u2 + (-1)*y^2*z^2*v1 + (-1)*y^3*z*u3 + 2*y^3*z*w1 + (-2)*y^4*u2 + 1*y^4*v1 + 2*x*y*z^2*w3 + 4*x*y*z^2*v2 + 1*x*y^2*z*v3 + (-2)*x*y^2*z*w2 + 1*x*y^3*w3 + 2*x*y^3*v2 + 1*x^2*z^2*u2 + 1*x^2*z^2*v1 + (-1)*x^2*y*z*u3 + 2*x^2*y*z*w1 + (-3)*x^2*y^2*u2 + 3*x^2*y^2*v1 + 1*x^3*z*v3 + (-2)*x^3*z*w2 + 1*x^3*y*w3 + 2*x^3*y*v2 + (-1)*x^4*u2 + 2*x^4*v1) ^ 2 + ((-1)*y^2*z^2*w3 + (-2)*y^2*z^2*v2 + 1*y^3*z*v3 + 1*y^3*z*w2 + (-2)*y^4*w3 + (-1)*y^4*v2 + (-2)*x*y*z^2*u2 + (-2)*x*y*z^2*v1 + 1*x*y^2*z*u3 + 1*x*y^2*z*w1 + (-1)*x*y^3*u2 + (-1)*x*y^3*v1 + 1*x^2*z^2*w3 + 2*x^2*z^2*v2 + 1*x^2*y*z*v3 + 1*x^2*y*z*w2 + (-3)*x^2*y^2*w3 + 1*x^3*z*u3 + 1*x^3*z*w1 + (-1)*x^3*y*u2 + (-1)*x^3*y*v1 + (-1)*x^4*w3 + 1*x^4*v2) ^ 2 := by
      rw [hD]; ring
    have hS : 0 ≤ (2*y^2*z^2*v3 + (-1)*y^2*z^2*w2 + (-1)*y^3*z*w3 + 1*y^3*z*v2 + 1*y^4*v3 + (-2)*y^4*w2 + 4*x*y*z^2*u3 + (-2)*x*y*z^2*w1 + 2*x*y^2*z*u2 + (-1)*x*y^2*z*v1 + 2*x*y^3*u3 + (-1)*x*y^3*w1 + (-2)*x^2*z^2*v3 + 1*x^2*z^2*w2 + (-1)*x^2*y*z*w3 + 1*x^2*y*z*v2 + (-3)*x^2*y^2*w2 + 2*x^3*z*u2 + (-1)*x^3*z*v1 + 2*x^3*y*u3 + (-1)*x^3*y*w1 + (-1)*x^4*v3 + (-1)*x^4*w2) ^ 2 + (2*y^2*z^2*u3 + (-1)*y^2*z^2*w1 + 1*y^3*z*u2 + (-2)*y^3*z*v1 + 1*y^4*u3 + 1*y^4*w1 + (-4)*x*y*z^2*v3 + 2*x*y*z^2*w2 + 2*x*y^2*z*w3 + 1*x*y^2*z*v2 + (-2)*x*y^3*v3 + 1*x*y^3*w2 + (-2)*x^2*z^2*u3 + 1*x^2*z^2*w1 + 1*x^2*y*z*u2 + (-2)*x^2*y*z*v1 + 3*x^2*y^2*w1 + 2*x^3*z*w3 + 1*x^3*z*v2 + (-2)*x^3*y*v3 + 1*x^3*y*w2 + (-1)*x^4*u3 + 2*x^4*w1) ^ 2 + ((-1)*y^2*z^2*u2 + (-1)*y^2*z^2*v1 + (-1)*y^3*z*u3 + 2*y^3*z*w1 + (-2)*y^4*u2 + 1*y^4*v1 + 2*x*y*z^2*w3 + 4*x*y*z^2*v2 + 1*x*y^2*z*v3 + (-2)*x*y^2*z*w2 + 1*x*y^3*w3 + 2*x*y^3*v2 + 1*x^2*z^2*u2 + 1*x^2*z^2*v1 + (-1)*x^2*y*z*u3 + 2*x^2*y*z*w1 + (-3)*x^2*y^2*u2 + 3*x^2*y^2*v1 + 1*x^3*z*v3 + (-2)*x^3*z*w2 + 1*x^3*y*w3 + 2*x^3*y*v2 + (-1)*x^4*u2 + 2*x^4*v1) ^ 2 + ((-1)*y^2*z^2*w3 + (-2)*y^2*z^2*v2 + 1*y^3*z*v3 + 1*y^3*z*w2 + (-2)*y^4*w3 + (-1)*y^4*v2 + (-2)*x*y*z^2*u2 + (-2)*x*y*z^2*v1 + 1*x*y^2*z*u3 + 1*x*y^2*z*w1 + (-1)*x*y^3*u2 + (-1)*x*y^3*v1 + 1*x^2*z^2*w3 + 2*x^2*z^2*v2 + 1*x^2*y*z*v3 + 1*x^2*y*z*w2 + (-3)*x^2*y^2*w3 + 1*x^3*z*u3 + 1*x^3*z*w1 + (-1)*x^3*y*u2 + (-1)*x^3*y*v1 + (-1)*x^4*w3 + 1*x^4*v2) ^ 2 := by positivity
    have hnn : 0 ≤ D * ((x ^ 2 + y ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)) := by linarith
    exact nonneg_of_mul_nonneg_left hnn hn

/-- **Lemma (refined Kato inequality for closed anti-self-dual 2-forms, pointwise).**
Coordinates on `ℝ⁴`, orientation `e⁰¹²³`, anti-self-dual: `ν₀₁ = -ν₂₃`, `ν₀₂ = ν₁₃`, `ν₀₃ = -ν₁₂`.
Let `ν` be an ASD 2-form and `T a = ∇_a ν` (`a = 0..3`) ASD 2-forms with `dν = 0`
(`T a b c + T b c a + T c a b = 0`) and `d*ν = 0` (`∑ₐ T a a b = 0`). Then
`∑ₐ ⟨T_a, ν⟩² ≤ (2/3) |ν|² |T|²` (written with full index sums, which doubles each inner
product).
Proof: the constraints cut the 12-dimensional space of ASD-valued `T` to 8 dimensions; for fixed
`ν` (wlog `ν ∝ ` one basis element, by `SO(4)`-invariance or by direct computation) the quadratic
form `T ↦ ∑ₐ⟨T_a,ν⟩²` relative to `|T|²` has largest eigenvalue `2/3 |ν|²` on that subspace;
prove by an explicit sum-of-squares identity `(2/3)|ν|²|T|² - ∑ₐ⟨T_a,ν⟩² = ∑ (linear forms)²`
modulo the constraints (`nlinarith`/`linear_combination` after expanding the 6 + 12 coordinates).
-/
theorem kato_asd (ν : Fin 4 → Fin 4 → ℝ) (T : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hν : ∀ b c, ν b c = -ν c b) (hνasd : ν 0 1 = -ν 2 3 ∧ ν 0 2 = ν 1 3 ∧ ν 0 3 = -ν 1 2)
    (hT : ∀ a b c, T a b c = -T a c b)
    (hTasd : ∀ a, T a 0 1 = -T a 2 3 ∧ T a 0 2 = T a 1 3 ∧ T a 0 3 = -T a 1 2)
    (hclosed : ∀ a b c, T a b c + T b c a + T c a b = 0)
    (hcoclosed : ∀ b, ∑ a, T a a b = 0) :
    ∑ a, (∑ b, ∑ c, T a b c * ν b c) ^ 2 ≤
      (2 / 3) * (∑ b, ∑ c, ν b c ^ 2) * (∑ a, ∑ b, ∑ c, T a b c ^ 2) := by
  obtain ⟨hν1, hν2, hν3⟩ := hνasd
  have hνd : ∀ b, ν b b = 0 := fun b => by have := hν b b; linarith
  have hTd : ∀ a b, T a b b = 0 := fun a b => by have := hT a b b; linarith
  -- rewriting rules for `ν`
  have n10 : ν 1 0 = -ν 0 1 := by linarith [hν 1 0]
  have n20 : ν 2 0 = -ν 0 2 := by linarith [hν 2 0]
  have n30 : ν 3 0 = -ν 0 3 := by linarith [hν 3 0]
  have n23 : ν 2 3 = -ν 0 1 := by linarith
  have n32 : ν 3 2 = ν 0 1 := by linarith [hν 3 2]
  have n13 : ν 1 3 = ν 0 2 := by linarith
  have n31 : ν 3 1 = -ν 0 2 := by linarith [hν 3 1]
  have n12 : ν 1 2 = -ν 0 3 := by linarith
  have n21 : ν 2 1 = ν 0 3 := by linarith [hν 2 1]
  -- rewriting rules for `T`
  have t10 : ∀ a, T a 1 0 = -T a 0 1 := fun a => by linarith [hT a 1 0]
  have t20 : ∀ a, T a 2 0 = -T a 0 2 := fun a => by linarith [hT a 2 0]
  have t30 : ∀ a, T a 3 0 = -T a 0 3 := fun a => by linarith [hT a 3 0]
  have t23 : ∀ a, T a 2 3 = -T a 0 1 := fun a => by linarith [(hTasd a).1]
  have t32 : ∀ a, T a 3 2 = T a 0 1 := fun a => by linarith [(hTasd a).1, hT a 3 2]
  have t13 : ∀ a, T a 1 3 = T a 0 2 := fun a => by linarith [(hTasd a).2.1]
  have t31 : ∀ a, T a 3 1 = -T a 0 2 := fun a => by linarith [(hTasd a).2.1, hT a 3 1]
  have t12 : ∀ a, T a 1 2 = -T a 0 3 := fun a => by linarith [(hTasd a).2.2]
  have t21 : ∀ a, T a 2 1 = T a 0 3 := fun a => by linarith [(hTasd a).2.2, hT a 2 1]
  -- the constraints
  have c0 : T 0 0 1 = T 3 0 2 - T 2 0 3 := by
    have := hcoclosed 1
    simp only [Fin.sum_univ_four, hTd, t12, t13, t21, t31, t10, t20, t30, t23, t32] at this
    linarith [hT 2 2 1, hT 3 3 1, t12 2, t13 3, hT 1 1 1]
  have c1 : T 0 0 2 = T 1 0 3 - T 3 0 1 := by
    have := hcoclosed 2
    simp only [Fin.sum_univ_four, hTd, t12, t13, t21, t31, t10, t20, t30, t23, t32] at this
    linarith [hT 1 1 2, hT 3 3 2, t12 1, t23 3]
  have c2 : T 0 0 3 = T 2 0 1 - T 1 0 2 := by
    have := hcoclosed 3
    simp only [Fin.sum_univ_four, hTd, t12, t13, t21, t31, t10, t20, t30, t23, t32] at this
    linarith [hT 1 1 3, hT 2 2 3, t13 1, t23 2]
  have c3 : T 1 0 1 = -T 2 0 2 - T 3 0 3 := by
    have := hcoclosed 0
    simp only [Fin.sum_univ_four, hTd, t12, t13, t21, t31, t10, t20, t30, t23, t32] at this
    linarith [hT 1 1 0, hT 2 2 0, hT 3 3 0]
  have hL : ∀ a, (∑ b, ∑ c, T a b c * ν b c) =
      4 * (ν 0 1 * T a 0 1 + ν 0 2 * T a 0 2 + ν 0 3 * T a 0 3) := by
    intro a
    simp only [Fin.sum_univ_four, hνd, hTd, n10, n20, n30, n23, n32, n13, n31, n12, n21,
      t10 a, t20 a, t30 a, t23 a, t32 a, t13 a, t31 a, t12 a, t21 a]
    ring
  have hN : (∑ a, ∑ b, ∑ c, T a b c ^ 2) =
      4 * ∑ a, (T a 0 1 ^ 2 + T a 0 2 ^ 2 + T a 0 3 ^ 2) := by
    simp only [Fin.sum_univ_four, hTd, t10, t20, t30, t23, t32, t13, t31, t12, t21]
    ring
  have hV : (∑ b, ∑ c, ν b c ^ 2) = 4 * (ν 0 1 ^ 2 + ν 0 2 ^ 2 + ν 0 3 ^ 2) := by
    simp only [Fin.sum_univ_four, hνd, n10, n20, n30, n23, n32, n13, n31, n12, n21]
    ring
  have h1 : ∑ a, (∑ b, ∑ c, T a b c * ν b c) ^ 2 =
      16 * ((ν 0 1 * T 0 0 1 + ν 0 2 * T 0 0 2 + ν 0 3 * T 0 0 3) ^ 2 +
        (ν 0 1 * T 1 0 1 + ν 0 2 * T 1 0 2 + ν 0 3 * T 1 0 3) ^ 2 +
        (ν 0 1 * T 2 0 1 + ν 0 2 * T 2 0 2 + ν 0 3 * T 2 0 3) ^ 2 +
        (ν 0 1 * T 3 0 1 + ν 0 2 * T 3 0 2 + ν 0 3 * T 3 0 3) ^ 2) := by
    rw [Fin.sum_univ_four, hL 0, hL 1, hL 2, hL 3]
    ring
  have h2 : (∑ a, (T a 0 1 ^ 2 + T a 0 2 ^ 2 + T a 0 3 ^ 2)) =
      T 0 0 1 ^ 2 + T 0 0 2 ^ 2 + T 0 0 3 ^ 2 + T 1 0 1 ^ 2 + T 1 0 2 ^ 2 + T 1 0 3 ^ 2 +
        T 2 0 1 ^ 2 + T 2 0 2 ^ 2 + T 2 0 3 ^ 2 + T 3 0 1 ^ 2 + T 3 0 2 ^ 2 + T 3 0 3 ^ 2 := by
    simp only [Fin.sum_univ_four]; ring
  have := katoCore (ν 0 1) (ν 0 2) (ν 0 3) (T 0 0 1) (T 0 0 2) (T 0 0 3) (T 1 0 1) (T 1 0 2)
    (T 1 0 3) (T 2 0 1) (T 2 0 2) (T 2 0 3) (T 3 0 1) (T 3 0 2) (T 3 0 3)
    c0 c1 c2 c3
  rw [h1, hN, hV, h2]
  linarith

/- `max_principle_decay` (the cylinder lemma for `p = 0`) is
not stated here; nothing used it. -/

/-- The Laplacian of `ℝᵖ × Y` on functions of two variables:
`Δu(x,y) = ∑ᵢ ∂²ₓᵢ u(·,y)(x) + Δ_Y u(x,·)(y)`. -/
noncomputable def prodLaplacian {p : ℕ} (u : EuclideanSpace ℝ (Fin p) → Y.ah.Y → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : Y.ah.Y) : ℝ :=
  (∑ i, iteratedFDeriv ℝ 2 (fun x' => u x' y) x
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) +
    TauCeti.Manifold.laplaceBeltrami 𝓘₄ (u x) y

/-- `{r ≤ R₁}` is compact. -/
theorem isCompact_r_le (Y : CoreY) (R₁ : ℝ) : IsCompact {y : Y.ah.Y | Y.ah.r y ≤ R₁} := by
  have h : {y : Y.ah.Y | R₁ < Y.ah.r y} ∈ cocompact Y.ah.Y :=
    Y.ah.r_tendsto (Ioi_mem_atTop R₁)
  obtain ⟨L, hL, hLs⟩ := mem_cocompact.1 h
  refine hL.of_isClosed_subset (isClosed_le Y.ah.r_continuous continuous_const) ?_
  intro y hy
  by_contra hyL
  have := hLs hyL
  exact absurd (show Y.ah.r y ≤ R₁ from hy) (not_le.2 this)

/-- Second derivative of `‖x - x₀‖²`. -/
theorem iteratedFDeriv_two_norm_sub_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x₀ x v w : F) :
    iteratedFDeriv ℝ 2 (fun x : F => ‖x - x₀‖ ^ 2) x ![v, w] = 2 * ⟪v, w⟫_ℝ := by
  rw [iteratedFDeriv_two_apply]
  have h1 : fderiv ℝ (fun x : F => ‖x - x₀‖ ^ 2) = fun x => (2 • innerSL ℝ (E := F)) (x - x₀) := by
    funext x
    rw [fderiv_comp_sub (f := fun x : F => ‖x‖ ^ 2), fderiv_norm_sq]
    rfl
  rw [h1, fderiv_comp_sub (f := fun z : F => (2 • innerSL ℝ (E := F)) z)]
  rw [ContinuousLinearMap.fderiv]
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rfl

/-- The flat Laplacian of `‖x - x₀‖²` in coordinates. -/
theorem sum_iteratedFDeriv_two_norm_sub_sq {p : ℕ} (x₀ x : EuclideanSpace ℝ (Fin p)) :
    ∑ i, iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin p) => ‖x - x₀‖ ^ 2) x
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = 2 * p := by
  simp [iteratedFDeriv_two_norm_sub_sq, mul_comm]

/-- At a local maximum of `f - a ‖x - x₀‖²` (`f` of class `C²` on `ℝᵖ`),
`∑ᵢ ∂ᵢ²f ≤ 2 p a`. -/
theorem sum_iteratedFDeriv_le_of_isLocalMax {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ContDiff ℝ 2 f) (a : ℝ) (x₀ x : EuclideanSpace ℝ (Fin p))
    (hmax : IsLocalMax (fun z => f z + (-a) * ‖z - x₀‖ ^ 2) x) :
    ∑ i, iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] ≤
      2 * p * a := by
  have hq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin p) => ‖x - x₀‖ ^ 2) := by
    exact (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have h := TauCeti.Manifold.laplaceBeltrami_add_mul_nonpos_of_isLocalMax
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin p))) (hf.contMDiff.contMDiffAt) (hq.contMDiff.contMDiffAt)
    BoundarylessManifold.isInteriorPoint hmax
  rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian hf,
    TauCeti.Manifold.laplaceBeltrami_eq_laplacian hq,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin p) ℝ),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin p) ℝ)] at h
  simp only [EuclideanSpace.basisFun_apply] at h
  rw [sum_iteratedFDeriv_two_norm_sub_sq] at h
  linarith


/-- Key step of `cylinder`: with a strictly subharmonic `Φ` (`Δ Φ ≥ c > 0` on `{r ≤ R}`), for
`a > 0` and `κ c > 2 p a`, the bound `u + κ Φ ≤ ε + κ max Φ` at `(x₀, y₀)`. -/
theorem cylinder_step {p : ℕ} (Φ : Y.ah.Y → ℝ) (hΦ : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) 2 Φ)
    (u : EuclideanSpace ℝ (Fin p) → Y.ah.Y → ℝ)
    (hjoint : Continuous fun q : EuclideanSpace ℝ (Fin p) × Y.ah.Y => u q.1 q.2)
    (hux : ∀ y, ContDiff ℝ 2 (fun x => u x y)) (huy : ∀ x, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) 2 (u x))
    (hsub : ∀ x y, 0 ≤ prodLaplacian Y u x y)
    {B ε R c MΦ a κ : ℝ} (hB : ∀ x y, u x y ≤ B) (hR : ∀ x y, R ≤ Y.ah.r y → u x y ≤ ε)
    (hε : 0 ≤ ε) (hc : ∀ y, Y.ah.r y ≤ R → c ≤ TauCeti.Manifold.laplaceBeltrami 𝓘₄ Φ y)
    (hM : ∀ y, Y.ah.r y ≤ R → Φ y ≤ MΦ) (ha : 0 < a) (hκ : 0 ≤ κ) (hκc : 2 * p * a < κ * c)
    (x₀ : EuclideanSpace ℝ (Fin p)) (y₀ : Y.ah.Y) (hy₀ : Y.ah.r y₀ ≤ R) :
    u x₀ y₀ + κ * Φ y₀ ≤ ε + κ * MΦ := by
  classical
  set B' : ℝ := max B 0 with hB'
  set A : ℝ := Real.sqrt ((B' + 1) / a) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hAa : a * A ^ 2 = B' + 1 := by
    rw [hA, Real.sq_sqrt (div_nonneg (by positivity) ha.le)]
    field_simp
  set KY : Set Y.ah.Y := {y | Y.ah.r y ≤ R} with hKY
  set K : Set (EuclideanSpace ℝ (Fin p) × Y.ah.Y) := Metric.closedBall x₀ A ×ˢ KY with hK
  have hKc : IsCompact K := (isCompact_closedBall x₀ A).prod (isCompact_r_le Y R)
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin p) × Y.ah.Y → ℝ,
      v = fun q => u q.1 q.2 + (-a) * ‖q.1 - x₀‖ ^ 2 + κ * Φ q.2 := ⟨_, rfl⟩
  have hvc : Continuous v := by
    rw [hv]
    refine Continuous.add (Continuous.add hjoint (continuous_const.mul ?_))
      (continuous_const.mul ?_)
    · exact ((continuous_fst.sub continuous_const).norm).pow 2
    · exact hΦ.continuous.comp continuous_snd
  have hmemK : (x₀, y₀) ∈ K := ⟨Metric.mem_closedBall_self hA0, hy₀⟩
  obtain ⟨z, hzK, hzmax⟩ := hKc.exists_isMaxOn ⟨_, hmemK⟩ hvc.continuousOn
  -- the maximum is not in the interior
  have hzint : z ∉ interior K := by
    intro hz
    have hloc : IsLocalMax v z := hzmax.isLocalMax (mem_interior_iff_mem_nhds.1 hz)
    -- x-slice
    have hx : IsLocalMax (fun x => u x z.2 + (-a) * ‖x - x₀‖ ^ 2) z.1 := by
      have h1 : IsLocalMax (fun x => v (x, z.2)) z.1 :=
        hloc.comp_continuous (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [h1] with x hx'
      simp only [hv] at hx'
      linarith
    -- y-slice
    have hy : IsLocalMax (fun y => u z.1 y + κ * Φ y) z.2 := by
      have h1 : IsLocalMax (fun y => v (z.1, y)) z.2 :=
        hloc.comp_continuous (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [h1] with y hy'
      simp only [hv] at hy'
      linarith
    have hX := sum_iteratedFDeriv_le_of_isLocalMax (hux z.2) a x₀ z.1 hx
    have hY := TauCeti.Manifold.laplaceBeltrami_add_mul_nonpos_of_isLocalMax
      (I := 𝓘₄) ((huy z.1).contMDiffAt) (hΦ.contMDiffAt) BoundarylessManifold.isInteriorPoint hy
    have hS := hsub z.1 z.2
    have hcz := hc z.2 hzK.2
    unfold prodLaplacian at hS
    have : κ * c ≤ κ * TauCeti.Manifold.laplaceBeltrami 𝓘₄ Φ z.2 := mul_le_mul_of_nonneg_left hcz hκ
    linarith
  -- bound on the boundary
  have hbd : v z ≤ ε + κ * MΦ := by
    have hΦz : κ * Φ z.2 ≤ κ * MΦ := mul_le_mul_of_nonneg_left (hM z.2 hzK.2) hκ
    by_cases h1 : dist z.1 x₀ < A
    · by_cases h2 : Y.ah.r z.2 < R
      · exfalso; apply hzint
        refine mem_interior.2 ⟨Metric.ball x₀ A ×ˢ {y | Y.ah.r y < R}, ?_, ?_, ⟨h1, h2⟩⟩
        · exact Set.prod_mono Metric.ball_subset_closedBall (fun y (hy : Y.ah.r y < R) => show Y.ah.r y ≤ R from le_of_lt hy)
        · exact Metric.isOpen_ball.prod (isOpen_lt Y.ah.r_continuous continuous_const)
      · push Not at h2
        have hu := hR z.1 z.2 h2
        have : 0 ≤ a * ‖z.1 - x₀‖ ^ 2 := by positivity
        simp only [hv]; linarith
    · push Not at h1
      have hnorm : A ≤ ‖z.1 - x₀‖ := by rwa [← dist_eq_norm]
      have hsq : A ^ 2 ≤ ‖z.1 - x₀‖ ^ 2 := pow_le_pow_left₀ hA0 hnorm 2
      have h3 : B' + 1 ≤ a * ‖z.1 - x₀‖ ^ 2 := by
        rw [← hAa]; exact mul_le_mul_of_nonneg_left hsq ha.le
      have hu := hB z.1 z.2
      have : B ≤ B' := le_max_left _ _
      simp only [hv]; linarith
  have h : v (x₀, y₀) ≤ v z := hzmax hmemK
  have hv0 : v (x₀, y₀) = u x₀ y₀ + κ * Φ y₀ := by simp [hv]
  linarith

/-- The cylinder lemma for any strictly subharmonic `Φ` (the argument of `cylinder`). -/
theorem cylinder_of_subharmonic {p : ℕ} (Φ : Y.ah.Y → ℝ) (hΦ : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) 2 Φ)
    (hΔΦ : ∀ y, 0 < TauCeti.Manifold.laplaceBeltrami 𝓘₄ Φ y)
    (u : EuclideanSpace ℝ (Fin p) → Y.ah.Y → ℝ)
    (hu0 : ∀ x y, 0 ≤ u x y) (hub : ∃ B, ∀ x y, u x y ≤ B)
    (hjoint : Continuous fun q : EuclideanSpace ℝ (Fin p) × Y.ah.Y => u q.1 q.2)
    (hux : ∀ y, ContDiff ℝ 2 (fun x => u x y)) (huy : ∀ x, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) 2 (u x))
    (hsub : ∀ x y, 0 ≤ prodLaplacian Y u x y) (om : ℝ → ℝ) (hom : Tendsto om atTop (𝓝 0))
    (hle : ∀ x y, u x y ≤ om (Y.ah.r y)) : ∀ x y, u x y = 0 := by
  intro x₀ y₀
  obtain ⟨B, hB⟩ := hub
  refine le_antisymm ?_ (hu0 x₀ y₀)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨R₀, hR₀⟩ := (eventually_atTop.1 (hom.eventually (gt_mem_nhds hε)))
  set R : ℝ := max R₀ (Y.ah.r y₀) with hRdef
  have hy₀ : Y.ah.r y₀ ≤ R := le_max_right _ _
  have hR : ∀ x y, R ≤ Y.ah.r y → u x y ≤ ε := fun x y hy =>
    (hle x y).trans (hR₀ _ ((le_max_left _ _).trans hy)).le
  have hKc := isCompact_r_le Y R
  have hne : ({y | Y.ah.r y ≤ R} : Set Y.ah.Y).Nonempty := ⟨y₀, hy₀⟩
  obtain ⟨ym, hym, hmin⟩ := hKc.exists_isMinOn hne
    (TauCeti.Manifold.continuous_laplaceBeltrami hΦ).continuousOn
  obtain ⟨yM, hyM, hmax⟩ := hKc.exists_isMaxOn hne hΦ.continuous.continuousOn
  set c := TauCeti.Manifold.laplaceBeltrami 𝓘₄ Φ ym with hcdef
  have hc0 : 0 < c := hΔΦ ym
  have hc : ∀ y, Y.ah.r y ≤ R → c ≤ TauCeti.Manifold.laplaceBeltrami 𝓘₄ Φ y :=
    fun y hy => isMinOn_iff.1 hmin y hy
  have hM : ∀ y, Y.ah.r y ≤ R → Φ y ≤ Φ yM := fun y hy => isMaxOn_iff.1 hmax y hy
  set D : ℝ := Φ yM - Φ y₀ with hD
  have hD0 : 0 ≤ D := by have := hM y₀ hy₀; linarith
  -- for every `δ > 0`, `u x₀ y₀ ≤ ε + δ`
  have key : ∀ δ > 0, u x₀ y₀ ≤ ε + δ := by
    intro δ hδ
    set η : ℝ := δ / (2 * (D + 1)) with hη
    set a : ℝ := c * δ / (4 * (p + 1) * (D + 1)) with ha
    have hη0 : 0 < η := by positivity
    have ha0 : 0 < a := by positivity
    set κ : ℝ := 2 * p * a / c + η with hκ
    have hκ0 : 0 ≤ κ := by positivity
    have hκc : 2 * p * a < κ * c := by
      rw [hκ, add_mul, div_mul_cancel₀ _ hc0.ne']
      linarith [mul_pos hη0 hc0]
    have h := cylinder_step Y Φ hΦ u hjoint hux huy hsub hB hR hε.le hc hM ha0 hκ0 hκc x₀ y₀ hy₀
    have hκD : κ * D ≤ δ := by
      have e1 : 2 * p * a / c = p * δ / (2 * (p + 1) * (D + 1)) := by
        rw [ha]; field_simp; ring
      have e2 : κ = (p * δ / ((p + 1)) + δ) / (2 * (D + 1)) := by
        rw [hκ, e1, hη]; field_simp
      rw [e2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hp : (p : ℝ) / (p + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have : (p * δ / (p + 1) + δ) ≤ 2 * δ := by
        have : p * δ / (p + 1) = (p / (p + 1)) * δ := by ring
        rw [this]; nlinarith
      nlinarith
    nlinarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  linarith [key δ hδ]


/-- **Cylinder lemma.** Let `u ≥ 0` be bounded and jointly continuous on
`ℝᵖ × Y`, `C²` in each variable, subharmonic for the product Laplacian (`prodLaplacian u ≥ 0`), with
`u(x,y) ≤ ω(r(y))`, `ω → 0`. Then `u = 0`. (No continuity of `prodLaplacian u`
is assumed.)
Proof (with the
strictly subharmonic `Y.Φ`): fix `(x₀,y₀)`, `ε > 0`, `R` with `ω ≤ ε` beyond `R`, and compare on
`K = B̄(x₀,A) × {r ≤ R}` the function `v = u − a|x − x₀|² + κΦ` (`a A² ≥ sup u`, `κ min_K ΔΦ > 2pa`):
`v` has no interior maximum (`cylinder_step`), so `u(x₀,y₀) ≤ ε + κ(max_K Φ − Φ(y₀))`; let
`a, κ → 0`. -/
theorem cylinder {p : ℕ} (u : EuclideanSpace ℝ (Fin p) → Y.ah.Y → ℝ)
    (hu0 : ∀ x y, 0 ≤ u x y) (hub : ∃ B, ∀ x y, u x y ≤ B)
    (hjoint : Continuous fun q : EuclideanSpace ℝ (Fin p) × Y.ah.Y => u q.1 q.2)
    (hux : ∀ y, ContDiff ℝ 2 (fun x => u x y)) (huy : ∀ x, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) 2 (u x))
    (hsub : ∀ x y, 0 ≤ prodLaplacian Y u x y) (om : ℝ → ℝ) (hom : Tendsto om atTop (𝓝 0))
    (hle : ∀ x y, u x y ≤ om (Y.ah.r y)) : ∀ x y, u x y = 0 :=
  cylinder_of_subharmonic Y Y.Φ (Y.Φ_smooth.of_le (by norm_num)) Y.Φ_subharmonic u hu0 hub hjoint
    hux huy hsub om hom hle

/-- **Lemma (barrier comparison, Step 4 of the core Liouville proposition).** Let `β ∈ (0,1)`, `R > 0` with
`Δ(r^{-β}) ≤ -c r^{-β-2}` on `{r ≥ R}` (`c > 0`). Let `v ≥ 0`, bounded by `M`, `C²` on
`{r > R/2}`, with `v → 0` at infinity and `Δv ≥ -K r⁻³ v` on `{r ≥ R}`. If
`K M ≤ A c R^{1-β}` and `M ≤ A R^{-β}`, then `v ≤ A r^{-β}` on `{r ≥ R}`.
Proof: `w = v - A r^{-β}` has `Δw ≥ -KMr⁻³ + A c r^{-β-2} ≥ 0` on `{r ≥ R}` (as `r⁻³ ≤ R^{β-1}r^{-β-2}`),
`w ≤ 0` on `{r = R}`, and `limsup w ≤ 0` at infinity; maximum principle on the compact sets
`{R ≤ r ≤ R₁}` (as in `max_principle_decay`), then `R₁ → ∞`. In the application `v` is the
regularisation `(|ν|² + κ²)^{1/4}`, and `κ → 0` at the end (constants independent of `κ`).
-/
theorem barrier_comparison {β R c K M A : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hR : 0 < R) (hc : 0 < c)
    (hbar : ∀ y, R ≤ Y.ah.r y →
      TauCeti.Manifold.laplaceBeltrami 𝓘₄ (fun z => Y.ah.r z ^ (-β)) y ≤ -c * Y.ah.r y ^ (-β - 2))
    (hrs : ContMDiffOn 𝓘₄ 𝓘(ℝ, ℝ) 2 Y.ah.r {y | R / 2 < Y.ah.r y})
    (v : Y.ah.Y → ℝ) (hv0 : ∀ y, 0 ≤ v y) (hvM : ∀ y, v y ≤ M)
    (hvs : ContMDiffOn 𝓘₄ 𝓘(ℝ, ℝ) 2 v {y | R / 2 < Y.ah.r y})
    (hvlim : ∀ ε > 0, ∃ R₁, ∀ y, R₁ ≤ Y.ah.r y → v y ≤ ε)
    (hΔ : ∀ y, R ≤ Y.ah.r y →
      -K * Y.ah.r y ^ (-3 : ℝ) * v y ≤ TauCeti.Manifold.laplaceBeltrami 𝓘₄ v y)
    (hK : 0 ≤ K) (hKM : K * M ≤ A * c * R ^ (1 - β)) (hMA : M ≤ A * R ^ (-β)) :
    ∀ y, R ≤ Y.ah.r y → v y ≤ A * Y.ah.r y ^ (-β) := by
  obtain ⟨hβ0, hβ1⟩ := hβ
  have hr := Y.ah.r_continuous
  have hRh : R / 2 < R := by linarith
  have hopen : IsOpen {y : Y.ah.Y | R / 2 < Y.ah.r y} := isOpen_lt continuous_const hr
  have hM0 : 0 ≤ M := by
    obtain ⟨y⟩ : Nonempty Y.ah.Y := inferInstance
    exact (hv0 y).trans (hvM y)
  have hA0 : 0 ≤ A := by
    by_contra h
    push Not at h
    have : A * R ^ (-β) < 0 := mul_neg_of_neg_of_pos h (Real.rpow_pos_of_pos hR _)
    linarith
  -- the barrier function
  set g : Y.ah.Y → ℝ := fun z => Y.ah.r z ^ (-β) with hg
  have hgs : ∀ x, R / 2 < Y.ah.r x → ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) 2 g x := by
    intro x hx
    have h1 : ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) 2 Y.ah.r x := hrs.contMDiffAt (hopen.mem_nhds hx)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (fun t : ℝ => t ^ (-β)) (Y.ah.r x) :=
      (Real.contDiffAt_rpow_const_of_ne (by
        have : 0 < Y.ah.r x := by linarith
        exact this.ne')).contMDiffAt
    exact h2.comp x h1
  have hsm : ∀ (k : ℝ) x, R / 2 < Y.ah.r x → ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) 2 (k • g) x := by
    intro k x hx
    exact (contMDiffAt_const (c := k)).mul (hgs x hx)
  have hvsAt : ∀ x, R / 2 < Y.ah.r x → ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) 2 v x :=
    fun x hx => hvs.contMDiffAt (hopen.mem_nhds hx)
  -- the key inequality for the Laplacian of `v - A g`
  have hkey : ∀ y, R ≤ Y.ah.r y →
      0 ≤ TauCeti.Manifold.laplaceBeltrami 𝓘₄ (v - A • g) y := by
    intro y hy
    have hy2 : R / 2 < Y.ah.r y := by linarith
    have hrpos : 0 < Y.ah.r y := by linarith
    have hΔsub : TauCeti.Manifold.laplaceBeltrami 𝓘₄ (v + (-A) • g) y =
        TauCeti.Manifold.laplaceBeltrami 𝓘₄ v y +
          (-A) * TauCeti.Manifold.laplaceBeltrami 𝓘₄ g y := by
      rw [TauCeti.Manifold.laplaceBeltrami_add_of_contMDiffAt 𝓘₄ (hvsAt y hy2)
        (hsm (-A) y hy2),
        TauCeti.Manifold.laplaceBeltrami_smul_of_contMDiffAt 𝓘₄ (-A) (hgs y hy2)]
    have hsub : v - A • g = v + (-A) • g := by
      ext z; simp [sub_eq_add_neg]
    rw [hsub, hΔsub]
    have h1 := hΔ y hy
    have h2 := hbar y hy
    have h2' : TauCeti.Manifold.laplaceBeltrami 𝓘₄ g y ≤ -c * Y.ah.r y ^ (-β - 2) := h2
    -- r^{-3} ≤ R^{β-1} r^{-β-2}
    have h3 : Y.ah.r y ^ (-3 : ℝ) ≤ R ^ (β - 1) * Y.ah.r y ^ (-β - 2) := by
      have e : Y.ah.r y ^ (-3 : ℝ) = Y.ah.r y ^ (β - 1) * Y.ah.r y ^ (-β - 2) := by
        rw [← Real.rpow_add hrpos]; congr 1; ring
      rw [e]
      have : Y.ah.r y ^ (β - 1) ≤ R ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos hR hy (by linarith)
      exact mul_le_mul_of_nonneg_right this (Real.rpow_pos_of_pos hrpos _).le
    have hpos : 0 < Y.ah.r y ^ (-β - 2) := Real.rpow_pos_of_pos hrpos _
    have h4 : K * M * R ^ (β - 1) ≤ A * c := by
      have e : R ^ (1 - β) * R ^ (β - 1) = 1 := by
        rw [← Real.rpow_add hR]; simp
      calc K * M * R ^ (β - 1) ≤ A * c * R ^ (1 - β) * R ^ (β - 1) :=
            mul_le_mul_of_nonneg_right hKM (Real.rpow_pos_of_pos hR _).le
        _ = A * c := by rw [mul_assoc, e, mul_one]
    have h5 : -K * Y.ah.r y ^ (-3 : ℝ) * v y ≥ -(K * M * (R ^ (β - 1) * Y.ah.r y ^ (-β - 2))) := by
      have hr3 : 0 ≤ Y.ah.r y ^ (-3 : ℝ) := (Real.rpow_pos_of_pos hrpos _).le
      have a1 : K * Y.ah.r y ^ (-3 : ℝ) ≤ K * (R ^ (β - 1) * Y.ah.r y ^ (-β - 2)) :=
        mul_le_mul_of_nonneg_left h3 hK
      have a2 : K * Y.ah.r y ^ (-3 : ℝ) * v y ≤ K * (R ^ (β - 1) * Y.ah.r y ^ (-β - 2)) * M :=
        mul_le_mul a1 (hvM y) (hv0 y)
          (mul_nonneg hK (mul_nonneg (Real.rpow_pos_of_pos hR _).le hpos.le))
      nlinarith [a2]
    -- combine
    have h6 : 0 ≤ (A * c - K * M * R ^ (β - 1)) * Y.ah.r y ^ (-β - 2) :=
      mul_nonneg (by linarith) hpos.le
    nlinarith [mul_le_mul_of_nonneg_left h2' hA0, h1, h5, h6]
  have hmain : ∀ δ > 0, ∀ y, R ≤ Y.ah.r y → v y - A * g y ≤ δ := by
    intro δ hδ y hy
    obtain ⟨R₁', hR₁'⟩ := hvlim δ hδ
    set R₁ : ℝ := max (max R₁' (Y.ah.r y)) R with hR₁
    set Kset : Set Y.ah.Y := {z | R ≤ Y.ah.r z ∧ Y.ah.r z ≤ R₁} with hKset
    have hKcl : IsClosed Kset :=
      (isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const)
    have hKc : IsCompact Kset := (isCompact_r_le Y R₁).of_isClosed_subset hKcl (fun z hz => hz.2)
    have hKsub : ∀ z ∈ Kset, R / 2 < Y.ah.r z := fun z hz => by linarith [hz.1]
    have hcu : ContinuousOn (v - A • g) Kset := by
      refine ContinuousOn.sub (hvs.continuousOn.mono fun z hz => hKsub z hz) ?_
      refine ContinuousOn.const_smul ?_ A
      exact hr.continuousOn.rpow_const (fun z hz => Or.inl (ne_of_gt (by linarith [hz.1])))
    have hcw : ContinuousOn ((-1 : ℝ) • g) Kset := by
      refine ContinuousOn.const_smul ?_ (-1 : ℝ)
      exact hr.continuousOn.rpow_const (fun z hz => Or.inl (ne_of_gt (by linarith [hz.1])))
    have hint : ∀ x ∈ interior Kset, R ≤ Y.ah.r x := fun x hx => (interior_subset hx).1
    have hu : ∀ x ∈ interior Kset, ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) 2 (v - A • g) x := by
      intro x hx
      have hx2 : R / 2 < Y.ah.r x := by linarith [hint x hx]
      exact (hvsAt x hx2).sub (hsm A x hx2)
    have hw : ∀ x ∈ interior Kset, ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) 2 ((-1 : ℝ) • g) x := by
      intro x hx
      have hx2 : R / 2 < Y.ah.r x := by linarith [hint x hx]
      exact hsm (-1 : ℝ) x hx2
    have hΔw : ∀ x ∈ interior Kset,
        0 < TauCeti.Manifold.laplaceBeltrami 𝓘₄ ((-1 : ℝ) • g) x := by
      intro x hx
      have hx2 : R / 2 < Y.ah.r x := by linarith [hint x hx]
      rw [TauCeti.Manifold.laplaceBeltrami_smul_of_contMDiffAt 𝓘₄ (-1 : ℝ) (hgs x hx2)]
      have h2 : TauCeti.Manifold.laplaceBeltrami 𝓘₄ g x ≤ -c * Y.ah.r x ^ (-β - 2) :=
        hbar x (hint x hx)
      have : 0 < Y.ah.r x ^ (-β - 2) := Real.rpow_pos_of_pos (by linarith [hint x hx]) _
      nlinarith
    have hbd : ∀ x ∈ Kset \ interior Kset, (v - A • g) x ≤ δ := by
      intro x hx
      have hxK := hx.1
      have hnot := hx.2
      by_cases h1 : Y.ah.r x ≤ R
      · have hxR : Y.ah.r x = R := le_antisymm h1 hxK.1
        have : (v - A • g) x = v x - A * R ^ (-β) := by
          simp [hg, hxR]
        rw [this]
        have := hvM x
        linarith
      · push Not at h1
        by_cases h2 : Y.ah.r x < R₁
        · exfalso
          apply hnot
          refine mem_interior.2 ⟨{z | R < Y.ah.r z ∧ Y.ah.r z < R₁}, ?_, ?_, ⟨h1, h2⟩⟩
          · exact fun z hz => ⟨hz.1.le, hz.2.le⟩
          · exact (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)
        · push Not at h2
          have hv' : v x ≤ δ := hR₁' x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h2)
          have hgx : 0 ≤ A * g x := mul_nonneg hA0 (Real.rpow_nonneg (by linarith) _)
          have : (v - A • g) x = v x - A * g x := by simp
          rw [this]
          linarith
    have hyK : y ∈ Kset := ⟨hy, le_trans (le_max_right R₁' (Y.ah.r y)) (le_max_left _ R)⟩
    have := TauCeti.Manifold.le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_interior_le hKc hcu hcw hu hw
      (fun x hx => hkey x (hint x hx)) hΔw hbd hyK
    simpa using this
  intro y hy
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := hmain δ hδ y hy
  simp only [hg] at this
  linarith

/-- **Lemma (decay ⇒ `L²`, Step 4 → 5 of the core Liouville proposition).** If `|f| ≤ A r^{-2β}` on `{r ≥ R}` (`R ≥ 1`),
`|f| ≤ B` on `{r < R}`, `f` measurable, and `4β > 3`, then `f²` is integrable for the
Riemannian volume. Proof: dyadic shells `{2ᵏR ≤ r < 2ᵏ⁺¹R}` have volume `≤ C_vol 8ᵏ⁺¹R³`
(`Y.vol_le`), on them `f² ≤ A²(2ᵏR)^{-4β}`; the series `∑ 8ᵏ 2^{-4βk}` converges; the core
`{r < R}` has finite volume. (`MeasureTheory.lintegral_iUnion_le`, geometric series.)
-/
theorem integrable_sq_of_decay {f : Y.ah.Y → ℝ}
    (hf : Measurable f) {A B R β : ℝ} (hR : 1 ≤ R) (hβ : 3 < 4 * β)
    (hfar : ∀ y, R ≤ Y.ah.r y → |f y| ≤ A * Y.ah.r y ^ (-2 * β))
    (hnear : ∀ y, Y.ah.r y < R → |f y| ≤ B) :
    MeasureTheory.Integrable (fun y => f y ^ 2) (TauCeti.riemannianVolume 𝓘₄ Y.ah.Y) := by
  set μ := TauCeti.riemannianVolume 𝓘₄ Y.ah.Y with hμ
  have hR0 : 0 < R := by linarith
  have hβ0 : 0 < β := by linarith
  have hrc : Continuous Y.ah.r := Y.ah.r_continuous
  set Cv : ℝ := max Y.Cvol 0 with hCv
  have hCv0 : 0 ≤ Cv := le_max_right _ _
  -- the sets
  let S : ℕ → Set Y.ah.Y := fun k => {y | 2 ^ k * R ≤ Y.ah.r y ∧ Y.ah.r y < 2 ^ (k + 1) * R}
  let C : Set Y.ah.Y := {y | Y.ah.r y < R}
  have hSm : ∀ k, MeasurableSet (S k) := fun k =>
    (measurableSet_le measurable_const hrc.measurable).inter
      (measurableSet_lt hrc.measurable measurable_const)
  have hCm : MeasurableSet C := measurableSet_lt hrc.measurable measurable_const
  have hcov : (univ : Set Y.ah.Y) ⊆ C ∪ ⋃ k, S k := by
    intro y _
    by_cases hy : Y.ah.r y < R
    · exact Or.inl hy
    · right
      push Not at hy
      have hex : ∃ n : ℕ, Y.ah.r y < 2 ^ n * R := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Y.ah.r y / R) (by norm_num : (1 : ℝ) < 2)
        refine ⟨n, ?_⟩
        rw [div_lt_iff₀ hR0] at hn
        exact hn
      classical
      let n := Nat.find hex
      have hn : Y.ah.r y < 2 ^ n * R := Nat.find_spec hex
      have hn0 : n ≠ 0 := by
        intro h0
        have : Y.ah.r y < 2 ^ n * R := hn
        rw [h0] at this
        simp at this
        linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      refine mem_iUnion.2 ⟨k, ?_, ?_⟩
      · have := Nat.find_min hex (show k < n by omega)
        push Not at this
        exact this
      · rw [hk] at hn; exact hn
  -- constants
  set ρ : ℝ := 8 * (2 : ℝ) ^ (-(4 * β)) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    have h8 : (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
    have : ρ = (2 : ℝ) ^ (3 - 4 * β) := by
      rw [hρ, h8, ← Real.rpow_add (by norm_num)]; ring_nf
    rw [this]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set K : ℝ := A ^ 2 * Cv * (8 * R ^ 3) * R ^ (-(4 * β)) with hK
  have hshell : ∀ k : ℕ, ∫⁻ y in S k, ‖f y ^ 2‖ₑ ∂μ ≤ ENNReal.ofReal (K * ρ ^ k) := by
    intro k
    have h2k : (0 : ℝ) < 2 ^ k * R := by positivity
    set c : ℝ := A ^ 2 * (2 ^ k * R) ^ (-(4 * β)) with hc
    have hpt : ∀ y ∈ S k, ‖f y ^ 2‖ₑ ≤ ENNReal.ofReal c := by
      intro y hy
      have hry : 0 < Y.ah.r y := lt_of_lt_of_le h2k hy.1
      have hRle : R ≤ Y.ah.r y := le_trans (by
        calc R = 1 * R := by ring
          _ ≤ 2 ^ k * R := by gcongr; exact one_le_pow₀ (by norm_num)) hy.1
      have h1 := hfar y hRle
      have h3 : f y ^ 2 ≤ A ^ 2 * Y.ah.r y ^ (-(4 * β)) := by
        have : f y ^ 2 = |f y| ^ 2 := (sq_abs _).symm
        rw [this]
        calc |f y| ^ 2 ≤ (A * Y.ah.r y ^ (-2 * β)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = A ^ 2 * Y.ah.r y ^ (-(4 * β)) := by
              have e : (Y.ah.r y ^ (-2 * β)) ^ 2 = Y.ah.r y ^ (-(4 * β)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hry.le]
                congr 1; push_cast; ring
              rw [mul_pow, e]
      have h4 : Y.ah.r y ^ (-(4 * β)) ≤ (2 ^ k * R) ^ (-(4 * β)) :=
        Real.rpow_le_rpow_of_nonpos h2k hy.1 (by linarith)
      have h5 : f y ^ 2 ≤ c := by
        calc f y ^ 2 ≤ A ^ 2 * Y.ah.r y ^ (-(4 * β)) := h3
          _ ≤ c := mul_le_mul_of_nonneg_left h4 (sq_nonneg A)
      rw [Real.eNorm_eq_ofReal (by positivity)]
      exact ENNReal.ofReal_le_ofReal h5
    calc ∫⁻ y in S k, ‖f y ^ 2‖ₑ ∂μ ≤ ∫⁻ y in S k, ENNReal.ofReal c ∂μ :=
          setLIntegral_mono' (hSm k) hpt
      _ = ENNReal.ofReal c * μ (S k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (Cv * (2 ^ (k + 1) * R) ^ 3) := by
          gcongr
          calc μ (S k) ≤ μ {y | Y.ah.r y ≤ 2 ^ (k + 1) * R} :=
                measure_mono (fun y hy => hy.2.le)
            _ ≤ ENNReal.ofReal (Y.Cvol * (2 ^ (k + 1) * R) ^ 3) := by
                have := Y.vol_le (2 ^ (k + 1) * R) (by
                  calc (1 : ℝ) ≤ R := hR
                    _ = 1 * R := by ring
                    _ ≤ 2 ^ (k + 1) * R := by gcongr; exact one_le_pow₀ (by norm_num))
                simpa [hμ] using this
            _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)
      _ = ENNReal.ofReal (K * ρ ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hc]
          have e1 : ((2 : ℝ) ^ k) ^ (-(4 * β)) = ((2 : ℝ) ^ (-(4 * β))) ^ k := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), mul_comm]
          have e2 : (2 ^ (k + 1) * R) ^ 3 = 8 * R ^ 3 * 8 ^ k := by
            rw [mul_pow, ← pow_mul, pow_mul', pow_succ]
            ring_nf
          rw [Real.mul_rpow (by positivity) hR0.le, e1, e2, hK, hρ, mul_pow]
          ring
  have hsum : Summable fun k : ℕ => K * ρ ^ k :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left K
  have hKρ : ∀ k : ℕ, 0 ≤ K * ρ ^ k := fun k => by positivity
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ y, ‖f y ^ 2‖ₑ ∂μ = ∫⁻ y in univ, ‖f y ^ 2‖ₑ ∂μ := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ y in C ∪ ⋃ k, S k, ‖f y ^ 2‖ₑ ∂μ := lintegral_mono_set hcov
    _ ≤ ∫⁻ y in C, ‖f y ^ 2‖ₑ ∂μ + ∫⁻ y in ⋃ k, S k, ‖f y ^ 2‖ₑ ∂μ := lintegral_union_le _ _ _
    _ ≤ ∫⁻ y in C, ‖f y ^ 2‖ₑ ∂μ + ∑' k, ∫⁻ y in S k, ‖f y ^ 2‖ₑ ∂μ := by
        gcongr; exact lintegral_iUnion_le _ _
    _ ≤ ENNReal.ofReal (B ^ 2) * μ C + ∑' k, ENNReal.ofReal (K * ρ ^ k) := by
        refine add_le_add ?_ (tsum_le_tsum hshell)
        · calc ∫⁻ y in C, ‖f y ^ 2‖ₑ ∂μ ≤ ∫⁻ y in C, ENNReal.ofReal (B ^ 2) ∂μ := by
                refine setLIntegral_mono' hCm (fun y hy => ?_)
                rw [Real.eNorm_eq_ofReal (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                have := hnear y hy
                calc f y ^ 2 = |f y| ^ 2 := (sq_abs _).symm
                  _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
            _ = _ := setLIntegral_const _ _
    _ < (⊤ : ℝ≥0∞) := by
        refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
        · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          calc μ C ≤ μ {y | Y.ah.r y ≤ R} := measure_mono (fun y (hy : Y.ah.r y < R) => show Y.ah.r y ≤ R from le_of_lt hy)
            _ ≤ ENNReal.ofReal (Y.Cvol * R ^ 3) := by simpa [hμ] using Y.vol_le R hR
            _ < (⊤ : ℝ≥0∞) := ENNReal.ofReal_lt_top
        · rw [← ENNReal.ofReal_tsum_of_nonneg hKρ hsum]
          exact ENNReal.ofReal_lt_top

end Existence
end EinsteinSmallDiameter
