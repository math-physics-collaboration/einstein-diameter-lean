import EinsteinSmallDiameter.AHL2.Package
import EinsteinSmallDiameter.AHClassical.Defs
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# L7: the definitions of the constructed Atiyah–Hitchin manifold

**The model.**`S⁴` is the unit sphere of the traceless symmetric `3 × 3` matrices
`Sym₀(3)` (Frobenius norm); `Y = {S ∈ S⁴ : the top eigenvalue of S is simple}` is `S⁴` minus the `ℝP²`
`{λ₁ = λ₂}`. The pole `pole = diag(1, 1, −2)/√6` lies in that deleted `ℝP²`, so the stereographic projection
`stereo` from `pole` identifies `Y` with an OPEN SUBSET `Yset` of the model space `E4 = ℝ⁴`. The manifold is
`AHY`, a type synonym of `↥Yset` (so that it does not inherit the subspace metric of `E4`).

* `Sinv : E4 → M3` (inverse stereographic projection, onto `S⁴ ∖ {pole}`), `stereo : M3 → E4`;
* on `S⁴`, `det S = λ₁³ − λ₁/2`, and `Y = {det > −1/(3√6)}` (`Yset`);
* `lamTopOfDet`: `λ₁` as the inverse of `x ↦ x³ − x/2` on `(1/√6, ∞)`; `muOfS S = 4/3 − 2λ₁²` (`= (4/3)|N|²`);
* the Landen variable: on the principal orbits `μ = k₁²`, `k₁ = (1 − k')/(1 + k')`, `k' = √(1 − k²)`,
  `t = 2K(k) = 2(1 + k₁) K(k₁)` (Tau Ceti `legendreK_two_mul_sqrt_div_one_add`);
* the complete integrals as functions of the PARAMETER `μ < 1`: `Kmu`, `Emu`, `Dmu = ∫ sin²/√`, `Bmu = ∫ cos²/√`;
* the coefficient functions `cNu, c8, c3, c6` of `μ` (smooth on `μ < 1`, no `0/0`);
* the ambient form `Gform S X Y` (spectral projector `projP`, normal part `normN`), the metric `gField` on
  `E4` (pullback of `Gform` by `Sinv`), the profile `LamT`, `PhiZ z = R(z) Λ(t) R(z)ᵀ`, `paramE4 = stereo ∘ PhiZ`,
  the radial function `rOfMu`, the rotation `rotE4`.
-/

open scoped ContDiff Manifold
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild

/-! ### `3 × 3` matrices as a normed space -/

/-- Real `3 × 3` matrices as functions (the sup norm of `Fin 3 → Fin 3 → ℝ`; only smoothness uses the norm). -/
abbrev M3 : Type := Fin 3 → Fin 3 → ℝ

/-- Matrix product. -/
def mmul (A B : M3) : M3 := fun i j => ∑ k, A i k * B k j

/-- Trace. -/
def mtr (A : M3) : ℝ := ∑ i, A i i

/-- Transpose. -/
def mT (A : M3) : M3 := fun i j => A j i

/-- Determinant. -/
def mdet (A : M3) : ℝ := Matrix.det (Matrix.of A)

/-- The identity matrix. -/
def mId : M3 := fun i j => if i = j then 1 else 0

/-- `diag(a, b, c)`. -/
def mdiag (a b c : ℝ) : M3 := fun i j => if i = j then ![a, b, c] i else 0

/-- A matrix of `SO(3)` as an element of `M3`. -/
def ofSO3 (A : SO3) : M3 := fun i j => (A : Matrix (Fin 3) (Fin 3) ℝ) i j

/-- The symmetric unit matrix `(E_pq + E_qp)/√2`, `p ≠ q`. -/
noncomputable def symUnit (p q : Fin 3) : M3 :=
  fun i j => if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 / Real.sqrt 2 else 0

/-- An orthonormal basis (for `tr(XY)`) of `pole^⊥ ⊂ Sym₀(3)`: `diag(1,−1,0)/√2`, `(E₀₁+E₁₀)/√2`,
`(E₀₂+E₂₀)/√2`, `(E₁₂+E₂₁)/√2`. -/
noncomputable def ebas : Fin 4 → M3 :=
  ![mdiag (1 / Real.sqrt 2) (-1 / Real.sqrt 2) 0, symUnit 0 1, symUnit 0 2, symUnit 1 2]

/-- The pole `diag(1, 1, −2)/√6` (a point of the deleted `ℝP²`: `λ₁ = λ₂`). -/
noncomputable def pole : M3 := mdiag (1 / Real.sqrt 6) (1 / Real.sqrt 6) (-2 / Real.sqrt 6)

/-! ### Coordinates of `E4` and the stereographic projection -/

/-- The coordinate functional `y ↦ y_a` of `E4`. -/
noncomputable def ycoord (a : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj a

/-- The point of `E4` with coordinates `f`. -/
noncomputable def ofCoords (f : Fin 4 → ℝ) : E4 := (WithLp.toLp 2 f : EuclideanSpace ℝ (Fin 4))

/-- The standard basis vector `e_a` of `E4`. -/
noncomputable def basisE4 (a : Fin 4) : E4 := ofCoords (Pi.single a 1)

/-- Inverse stereographic projection from `pole`: `y ↦ (2 Σ y_a ebas_a + (|y|² − 1) pole)/(|y|² + 1)`,
a diffeomorphism of `E4` onto `S⁴ ∖ {pole}`. -/
noncomputable def Sinv (y : E4) : M3 :=
  (‖y‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • (∑ a, ycoord a y • ebas a) + (‖y‖ ^ 2 - 1) • pole)

/-- Stereographic projection from `pole`: `S ↦ (tr(S ebas_a)/(1 − tr(S pole)))_a`. -/
noncomputable def stereo (S : M3) : E4 :=
  ofCoords fun a => mtr (mmul S (ebas a)) / (1 - mtr (mmul S pole))

/-! ### The top eigenvalue and the orbit variable `μ` -/

/-- `λ₁` from `det S` on `S⁴`: the unique `x > 1/√6` with `x³ − x/2 = d` (it exists for `d > −1/(3√6)`);
`0` if there is none. -/
noncomputable def lamTopOfDet (d : ℝ) : ℝ := by
  classical
  exact if h : ∃ x : ℝ, 1 / Real.sqrt 6 < x ∧ x ^ 3 - x / 2 = d then h.choose else 0

/-- The orbit variable `μ = 4/3 − 2λ₁² = (4/3)|N|² ∈ [0, 1)` on `Y` (`0` exactly on the bolt). -/
noncomputable def muOfS (S : M3) : ℝ := 4 / 3 - 2 * lamTopOfDet (mdet S) ^ 2

/-! ### Complete elliptic integrals in the parameter `μ < 1` -/

/-- `K(μ) = ∫₀^{π/2} dθ/√(1 − μ sin²θ)` (parameter `μ`, any sign). -/
noncomputable def Kmu (μ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - μ * Real.sin θ ^ 2)

/-- `E(μ) = ∫₀^{π/2} √(1 − μ sin²θ) dθ`. -/
noncomputable def Emu (μ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - μ * Real.sin θ ^ 2)

/-- `D(μ) = ∫₀^{π/2} sin²θ/√(1 − μ sin²θ) dθ` (`K − E = μD`). -/
noncomputable def Dmu (μ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 / Real.sqrt (1 - μ * Real.sin θ ^ 2)

/-- `B(μ) = ∫₀^{π/2} cos²θ/√(1 − μ sin²θ) dθ` (`E − (1 − μ)K = μB`, `K = D + B`). -/
noncomputable def Bmu (μ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 / Real.sqrt (1 - μ * Real.sin θ ^ 2)

/-- `P_c = 4K(2E − (1 − μ)K) = 2E(k) t = −bc` (positive). -/
noncomputable def Pc (μ : ℝ) : ℝ := 4 * Kmu μ * (2 * Emu μ - (1 - μ) * Kmu μ)

/-- `Δ = K² − μD² = (K − k₁D)(K + k₁D)` (positive). -/
noncomputable def Dl (μ : ℝ) : ℝ := Kmu μ ^ 2 - μ * Dmu μ ^ 2

/-- `λ₁ = √(2/3 − μ/2)` on `S⁴`. -/
noncomputable def lamTop (μ : ℝ) : ℝ := Real.sqrt (2 / 3 - μ / 2)

/-- `α = √(3/8)`: the normal half-gap is `n = (λ₂ − λ₃)/2 = α k₁`. -/
noncomputable def alphaC : ℝ := Real.sqrt (3 / 8)

/-- `ℓ = (3/2) λ₁`. -/
noncomputable def ellC (μ : ℝ) : ℝ := 3 / 2 * lamTop μ

/-- `u = Kℓ − αμD` (even part of `(K − k₁D)(ℓ + αk₁)`). -/
noncomputable def uC (μ : ℝ) : ℝ := Kmu μ * ellC μ - alphaC * μ * Dmu μ

/-- `v = αK − Dℓ` (odd part of `(K − k₁D)(ℓ + αk₁)`, divided by `k₁`). -/
noncomputable def vC (μ : ℝ) : ℝ := alphaC * Kmu μ - Dmu μ * ellC μ

/-- Coefficient of `Q_ν`: `c_ν = a²/(3μ) = (64/3) K² Δ / P_c`. -/
noncomputable def cNu (μ : ℝ) : ℝ := 64 / 3 * Kmu μ ^ 2 * Dl μ / Pc μ

/-- Coefficient of `(tr NX)²`: `c₈ = (16/(9μ))(h − a²/(4μ)) = (128/9) B Δ (P_c + 4(1−μ)K²)/((1−μ)² K P_c)`
(the cone-angle combination, with the factor `μ` cancelled). -/
noncomputable def c8 (μ : ℝ) : ℝ :=
  128 / 9 * Bmu μ * Dl μ * (Pc μ + 4 * (1 - μ) * Kmu μ ^ 2) / ((1 - μ) ^ 2 * Kmu μ * Pc μ)

/-- Coefficient of `tr(PX(1−P)X)`: `c₃ = P_c (u² + μv²)/(Δ (ℓ² − α²μ)²)`. -/
noncomputable def c3 (μ : ℝ) : ℝ :=
  Pc μ * (uC μ ^ 2 + μ * vC μ ^ 2) / (Dl μ * (ellC μ ^ 2 - alphaC ^ 2 * μ) ^ 2)

/-- Coefficient of `tr(NXPX)`: `c₆ = 2 P_c u v/(α Δ (ℓ² − α²μ)²)`. -/
noncomputable def c6 (μ : ℝ) : ℝ :=
  2 * Pc μ * uC μ * vC μ / (alphaC * Dl μ * (ellC μ ^ 2 - alphaC ^ 2 * μ) ^ 2)

/-! ### The ambient form on `Sym₀(3)` -/

/-- The spectral projector of the simple top eigenvalue (on `S⁴`):
`P = (S² + λ₁S + (λ₁² − ½))/(3λ₁² − ½)`. -/
noncomputable def projP (S : M3) : M3 :=
  let l := lamTopOfDet (mdet S)
  (3 * l ^ 2 - 1 / 2)⁻¹ • (mmul S S + l • S + (l ^ 2 - 1 / 2) • mId)

/-- The normal part `N = S − (3λ₁/2)P + (λ₁/2)·1` (traceless part of `S` on `ℓ^⊥`, `|N|² = (3/4)μ`). -/
noncomputable def normN (S : M3) : M3 :=
  let l := lamTopOfDet (mdet S)
  S - (3 / 2 * l) • projP S + (l / 2) • mId

/-- **The ambient form** at `S ∈ Y`, on `X, Y ∈ M3`:
`G = c_ν (tr(QXQY) − ½ tr(PX)tr(PY)) + c₈ tr(NX)tr(NY) + c₃ tr(PXQY) + c₆ ½(tr(NXPY) + tr(NYPX))`,
`Q = 1 − P`, coefficients at `μ = muOfS S`. Its pullback by `PhiZ` is `classicalMetric` (test (4)). -/
noncomputable def Gform (S X Y : M3) : ℝ :=
  let μ := muOfS S
  let P := projP S
  let Q := mId - P
  let N := normN S
  cNu μ * (mtr (mmul (mmul (mmul Q X) Q) Y) - mtr (mmul P X) * mtr (mmul P Y) / 2) +
    c8 μ * (mtr (mmul N X) * mtr (mmul N Y)) + c3 μ * mtr (mmul (mmul (mmul P X) Q) Y) +
    c6 μ * ((mtr (mmul (mmul (mmul N X) P) Y) + mtr (mmul (mmul (mmul N Y) P) X)) / 2)

/-! ### The open set, the manifold, the metric -/

/-- The carrier of `Yset`: `{y ∈ E4 : det(Sinv y) > −1/(3√6)}`. -/
noncomputable def YsetCarrier : Set E4 := {y | -1 / (3 * Real.sqrt 6) < mdet (Sinv y)}

/-- **Lemma D0.** `YsetCarrier` is open (`Sinv` and `det` are continuous). -/
theorem isOpen_YsetCarrier : IsOpen YsetCarrier := by
  have hS : Continuous Sinv := by
    unfold Sinv
    have h1 : Continuous fun y : E4 => (‖y‖ ^ 2 + 1)⁻¹ :=
      ((continuous_norm.pow 2).add continuous_const).inv₀ (fun y => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos))
    have h2 : Continuous fun y : E4 => ∑ a, ycoord a y • ebas a :=
      by fun_prop
    have h3 : Continuous fun y : E4 => (‖y‖ ^ 2 - 1 : ℝ) • pole :=
      ((continuous_norm.pow 2).sub continuous_const).smul continuous_const
    have h4 : Continuous fun y : E4 =>
        ((2 : ℝ) • (∑ a, ycoord a y • ebas a) + (‖y‖ ^ 2 - 1) • pole : M3) :=
      (h2.const_smul (2 : ℝ)).add h3
    exact h1.smul h4
  have hd : Continuous mdet := by
    unfold mdet
    exact Continuous.matrix_det (continuous_id : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ => A)
  exact isOpen_lt continuous_const (hd.comp hS)

/-- The open subset of `E4` that is the Atiyah–Hitchin manifold. -/
noncomputable def Yset : Opens E4 := ⟨YsetCarrier, isOpen_YsetCarrier⟩

/-- **The Atiyah–Hitchin manifold**: a type synonym of `↥Yset` (it must NOT inherit the subspace metric
of `E4`: its metric space structure is the Riemannian distance, `AHBuild/Space.lean`). -/
def AHY : Type := ↥Yset

noncomputable instance : TopologicalSpace AHY := inferInstanceAs (TopologicalSpace ↥Yset)
noncomputable instance : ChartedSpace E4 AHY := inferInstanceAs (ChartedSpace E4 ↥Yset)
instance : IsManifold 𝓘(ℝ, E4) ∞ AHY := inferInstanceAs (IsManifold 𝓘(ℝ, E4) ∞ ↥Yset)
instance : SecondCountableTopology AHY := inferInstanceAs (SecondCountableTopology ↥Yset)
instance : T3Space AHY := inferInstanceAs (T3Space ↥Yset)

/-- The point of `E4` underlying a point of `AHY`. -/
noncomputable def toE4 (y : AHY) : E4 := (show ↥Yset from y).val

/-- The coordinate matrix of the metric at `y ∈ E4`: `g_ab = G(Sinv y)(dSinv e_a, dSinv e_b)`. -/
noncomputable def gmat (y : E4) (a b : Fin 4) : ℝ :=
  Gform (Sinv y) (fderiv ℝ Sinv y (basisE4 a)) (fderiv ℝ Sinv y (basisE4 b))

/-- The metric as a field of bilinear forms on `E4`: `gField y v w = Σ_ab g_ab(y) v_a w_b`. -/
noncomputable def gField (y : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  ∑ a, ∑ b, gmat y a b • (ycoord a).smulRight (ycoord b)

/-! ### The profile, the parametrization, the radial function, the action -/

/-- `k₁(t) = (1 − k')/(1 + k')`, `k' = √(1 − k²)`, `k = kOf t` (so `t = 2(1 + k₁)K(k₁)`). -/
noncomputable def k1OfT (t : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - kOf t ^ 2)) / (1 + Real.sqrt (1 - kOf t ^ 2))

/-- The diagonal profile at `k₁`: `diag(λ₁, −λ₁/2 + αk₁, −λ₁/2 − αk₁)`, `λ₁ = √(2/3 − k₁²/2)`
(on `S⁴`; `k₁ = 0` is the bolt, `k₁ → 1` the deleted `ℝP²`). -/
noncomputable def LamK1 (k1 : ℝ) : M3 :=
  mdiag (lamTop (k1 ^ 2)) (-lamTop (k1 ^ 2) / 2 + alphaC * k1) (-lamTop (k1 ^ 2) / 2 - alphaC * k1)

/-- `R(z)` (`AHClassical.Rz`) as an element of `M3`. -/
noncomputable def RzM (z : C2) : M3 := fun i j => Rz z i j

/-- `Φ(z) = R(z) Λ(k₁(|z|²)) R(z)ᵀ ∈ S⁴`. -/
noncomputable def PhiZ (z : C2) : M3 := mmul (mmul (RzM z) (LamK1 (k1OfT (sqNorm z)))) (mT (RzM z))

/-- `param` into `E4`: `stereo ∘ Φ`. -/
noncomputable def paramE4 (z : C2) : E4 := stereo (PhiZ z)

/-- The radial function as a function of `μ`: `r = 2(1 + √μ) K(μ)` (`= t` on the principal orbits,
`= π` on the bolt). -/
noncomputable def rOfMu (μ : ℝ) : ℝ := 2 * (1 + Real.sqrt μ) * Kmu μ

/-- The rotation `y ↦ stereo(A Sinv(y) Aᵀ)` on `E4` (well defined on `Yset`). -/
noncomputable def rotE4 (A : SO3) (y : E4) : E4 :=
  stereo (mmul (mmul (ofSO3 A) (Sinv y)) (mT (ofSO3 A)))

/- The heavy definitions are irreducible: elaboration must never unfold them by accident (a
statement mentioning `gField` timed out in `whnf` otherwise). Use `unfold X` or `simp only [X]` to open
them. -/
attribute [irreducible] Sinv stereo lamTopOfDet Kmu Emu Dmu Bmu cNu c8 c3 c6 projP normN Gform gmat gField
  k1OfT LamK1 PhiZ paramE4 rOfMu rotE4

end EinsteinSmallDiameter.AHBuild
