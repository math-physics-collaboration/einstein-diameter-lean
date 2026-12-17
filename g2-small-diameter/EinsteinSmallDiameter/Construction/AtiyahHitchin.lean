import TauCeti.Geometry.Manifold.Riemannian.Codifferential
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import EinsteinSmallDiameter.Construction.EndModel

/-!
# The Atiyah–Hitchin hypothesis package

Conditions (Y1)–(Y4).

**This structure is a hypothesis package.** Every field must be a
statement about the Atiyah–Hitchin manifold `M₂⁰` (scaled so that its asymptotic circle has length
`2π`, i.e. `g_s = 1`) that is provable from the cited literature, and the fields must be jointly
satisfiable. Clauses:

* `AH1` (fields `Y` … `secondCountable`): a connected, second-countable smooth 4-manifold with a
  smooth Riemannian metric whose distance is complete. [Atiyah–Hitchin 1988]
* `AH2` (`orientation`, `W`, `W_closed`, `W_wedge`, `I`, `W_eq_inner`, `I_quat`): a hyperkähler triple:
  closed 2-forms with `W_i ∧ W_j = 2 δ_ij vol`, of handedness `I₁I₂ = −I₃` where `W_i = g(I_i ·, ·)`
  (this handedness makes `dx¹²³ + ∑ dxⁱ ∧ W_i` positive). [Atiyah–Hitchin 1988]
* `AH3` (`rot` …, `W_rot`, `rot_gen_smooth`): a jointly continuous isometric action of `SO(3)` rotating the
  triple, `A^*W_k = ∑_l A_{kl} W_l` (the only convention compatible with a left action and pull-back), and
  smooth along each one-parameter subgroup of rotations about a coordinate axis, jointly in the angle and the
  point (so that the generators `ξ_j` of (Y3) exist). [Atiyah–Hitchin 1988]
* `r` (`r_continuous`, `r_nonneg`, `r_tendsto`, `r_rot`): a continuous, non-negative, proper, `SO(3)`-invariant
  function (`|X|` extends to a proper function `r` on `Y`).
* `AH4` (`R₁` … `triple_close`): **the end.** Stated on the eight-fold cover `ℂ² ∖ ball` of the end (the
  four-fold cover of the circle bundle `P₀`), with the explicit negative-mass Taub–NUT model of the section
  "The Taub–NUT model of the end" below: a map `endMap : ℂ² → Y`, smooth and a local diffeomorphism on
  `{|z|² > R₁}` (`R₁ > 2`), with `r ∘ endMap = |z|²`, image `{r > R₁}`, fibres the orbits of `Q₈ = ⟨i, J⟩`,
  `SU(2)`-equivariant, and such that the metric and the triple pulled back by `endMap`, written in the real
  coordinates of `ℂ²`, are `C_k e^{−c|z|²}`-close to the model with all coordinate derivatives of every order
  `k`. [(Y1), (Y4); classical: Atiyah–Hitchin 1988,
  Gibbons–Manton 1995]
* `AH5` (`noL2Harmonic`): no non-zero `L²` harmonic 2-form (closed and coclosed).
  [Hausel–Hunsicker–Mazzeo 2004, §7.1.2; Hitchin 2000]

Not in the package because derivable (statements in `AtiyahHitchinEndCoreY.lean`): (Y1),
(Y3), volume growth, bounded geometry, the degree `−4` of the end bundle (built into the model).
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.Construction

/-- The model space `ℝ⁴` of the Atiyah–Hitchin manifold (a definition, not an abbreviation, as for
`E7` in `MainStatement.lean`). -/
def E4 : Type := EuclideanSpace ℝ (Fin 4)

noncomputable instance : NormedAddCommGroup E4 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 4)))

noncomputable instance : InnerProductSpace ℝ E4 :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 4)))

instance : FiniteDimensional ℝ E4 :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))

/-- The rotation group `SO(3)` as the submonoid of special orthogonal `3 × 3` real matrices. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ


/-! ### The Taub–NUT model of the end (clause AH4)

Unit scale (`g_s = 1`). On `ℂ² ∋ z = (z₁, z₂)`, `t = |z|²`: `x(z) = (2Re(z₁z̄₂), −2Im(z₁z̄₂), |z₁|² − |z₂|²)`
(`|x| = t`; `x = tRe₃ = (X⁶, X⁴, −X⁵)`), `θ = 4 Im(z̄₁dz₁ + z̄₂dz₂)/t` (`θ_Y = −2σ₃`),
`V = 1 − 2/t`, `g_TN = V|dx|² + V⁻¹θ²`, `W_j^TN = θ∧dx_j − V dx_k∧dx_l` (`(j,k,l)` cyclic; in the coordinates
`X` exactly the triple of (Y4)). -/

namespace AHEndModel

/-- `ℂ²`, the eight-fold cover of the end of `Y` (four-fold cover of `P₀`). -/
abbrev C2 : Type := ℂ × ℂ

/-- `|z|² = |z₁|² + |z₂|²` (the radius `t = |x(z)|` of the end). -/
noncomputable def sqNorm (z : C2) : ℝ := Complex.normSq z.1 + Complex.normSq z.2

/-- `x(z) = (2 Re(z₁z̄₂), −2 Im(z₁z̄₂), |z₁|² − |z₂|²)`, `|x| = |z|²`. The transverse coordinates are
`(X⁴, X⁵, X⁶) = (x₂, −x₃, x₁)` (`x = (X⁶, X⁴, −X⁵)`). -/
noncomputable def xh (z : C2) : Fin 3 → ℝ :=
  ![2 * (z.1 * conj z.2).re, -2 * (z.1 * conj z.2).im, Complex.normSq z.1 - Complex.normSq z.2]

/-- The differential `dx_j` of the `j`-th coordinate of `x`. -/
noncomputable def dx (j : Fin 3) (z : C2) : C2 →L[ℝ] ℝ := fderiv ℝ (fun z ↦ xh z j) z

/-- The model connection `θ(z)(w) = 4 Im(z̄₁w₁ + z̄₂w₂)/|z|²` (`θ_Y = −2σ₃`). It takes the value `4` on
the generator `iz` of `z ↦ e^{iα}z`, so on `(ℂ² ∖ 0)/μ₄` the circle has length `2π`. -/
noncomputable def theta (z w : C2) : ℝ := 4 * (conj z.1 * w.1 + conj z.2 * w.2).im / sqNorm z

/-- `V = 1 − 2/t`, `t = |z|²` (negative mass). -/
noncomputable def Vfun (z : C2) : ℝ := 1 - 2 / sqNorm z

/-- The negative-mass Taub–NUT metric `g_TN = V |dx|² + V⁻¹θ²` evaluated on two vectors. -/
noncomputable def gTN (z v w : C2) : ℝ :=
  Vfun z * ∑ j : Fin 3, dx j z v * dx j z w + (Vfun z)⁻¹ * theta z v * theta z w

/-- The Taub–NUT triple `W_j^TN = θ ∧ dx_j − V dx_k ∧ dx_l` (`(j,k,l)` cyclic) evaluated on two vectors. -/
noncomputable def WTN (j : Fin 3) (z v w : C2) : ℝ :=
  (theta z v * dx j z w - theta z w * dx j z v) -
    Vfun z * (dx (j + 1) z v * dx (j + 2) z w - dx (j + 1) z w * dx (j + 2) z v)

/-- The real basis `(1,0), (i,0), (0,1), (0,i)` of `ℂ²`. -/
def basis : Fin 4 → C2 := ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]

/-- The quaternionic structure `J(z₁, z₂) = (−z̄₂, z̄₁)` (`EndModel.J`): it covers `x ↦ −x`, reverses the
fibres and preserves `g_TN` and `W^TN`. -/
noncomputable def Jq (z : C2) : C2 := EndModel.J z

/-- The orbit relation of `Q₈ = ⟨i, J⟩` (order 8) on `ℂ²`: `z' = iᵏ z` or `z' = iᵏ J z`. -/
def Q8Rel (z z' : C2) : Prop := ∃ k : ℕ, z' = Complex.I ^ k • z ∨ z' = Complex.I ^ k • Jq z

end AHEndModel

open AHEndModel

/-- The rotation by the angle `s` about the `j`-th coordinate axis: entries `(j,j) = 1`, `(k,k) = (l,l) = cos s`,
`(k,l) = sin s`, `(l,k) = −sin s` for `(j,k,l)` cyclic, so `d/ds|₀` is `E_j`, `(E_j)_{kl} = ε_{jkl}`. -/
noncomputable def rotAxis (j : Fin 3) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b =>
    if a = j ∧ b = j then 1
    else if a = j ∨ b = j then 0
    else if a = b then Real.cos s
    else if a = j + 1 then Real.sin s else -Real.sin s

theorem rotAxis_mem (j : Fin 3) (s : ℝ) : rotAxis j s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have h := Real.sin_sq_add_cos_sq s
  refine ⟨?_, ?_⟩
  · ext a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [rotAxis, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [h]
  · fin_cases j <;> simp [rotAxis, Matrix.det_fin_three] <;> nlinarith [h]

/-- `rotAxis j s` as an element of `SO(3)`. -/
noncomputable def rotSO3 (j : Fin 3) (s : ℝ) : SO3 := ⟨rotAxis j s, rotAxis_mem j s⟩

/-- The pulled-back metric `f^* g_Y` in the real coordinates of `ℂ²`: `(a, b) ↦ g_Y(df(e_a), df(e_b))`
(independent of the atlas of `Y`). -/
noncomputable def pullMetric {Y : Type} [TopologicalSpace Y] [ChartedSpace E4 Y]
    [RiemannianBundle (fun y : Y ↦ TangentSpace 𝓘(ℝ, E4) y)] (f : C2 → Y) (z : C2) : Fin 4 → Fin 4 → ℝ :=
  fun a b ↦ @inner ℝ (TangentSpace 𝓘(ℝ, E4) (f z)) _
    (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) f z (basis a)) (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) f z (basis b))

/-- The pulled-back 2-form `f^* W` in the real coordinates of `ℂ²`. -/
noncomputable def pullW {Y : Type} [TopologicalSpace Y] [ChartedSpace E4 Y]
    [IsManifold 𝓘(ℝ, E4) ∞ Y] (W : TauCeti.SmoothForm 𝓘(ℝ, E4) Y ℝ 2) (f : C2 → Y) (z : C2) : Fin 4 → Fin 4 → ℝ :=
  fun a b ↦ W.val (f z)
    ![mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) f z (basis a), mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) f z (basis b)]

/-- **Hypothesis package for the Atiyah–Hitchin manifold** (unit scale `g_s = 1`), clauses
`AH1`–`AH5` (see the module docstring). -/
structure AtiyahHitchinData where
  /-- AH1: the underlying set. -/
  Y : Type
  [metricSpace : MetricSpace Y]
  [chartedSpace : ChartedSpace E4 Y]
  [isManifold : IsManifold 𝓘(ℝ, E4) ∞ Y]
  [riemannianBundle : RiemannianBundle (fun y : Y ↦ TangentSpace 𝓘(ℝ, E4) y)]
  [isContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun y : Y ↦ TangentSpace 𝓘(ℝ, E4) y)]
  /-- AH1: the distance of `Y` is the Riemannian distance. -/
  [isRiemannianManifold : IsRiemannianManifold 𝓘(ℝ, E4) Y]
  /-- AH1: completeness. -/
  [completeSpace : CompleteSpace Y]
  [connectedSpace : ConnectedSpace Y]
  [secondCountable : SecondCountableTopology Y]
  /-- Borel structure, used only to state `AH5`. -/
  [measurableSpace : MeasurableSpace Y]
  [borelSpace : BorelSpace Y]
  /-- AH2: the orientation for which the triple is self-dual. -/
  orientation : TauCeti.Manifold.Orientation 𝓘(ℝ, E4) Y (Fin 4)
  /-- AH2: the hyperkähler triple `W₁, W₂, W₃` (the Kähler forms of `Y`). -/
  W : Fin 3 → TauCeti.SmoothForm 𝓘(ℝ, E4) Y ℝ 2
  /-- AH2: the forms are closed. -/
  W_closed : ∀ i, TauCeti.mextDerivₗ 𝓘(ℝ, E4) 2 (W i) = 0
  /-- AH2: `W_i ∧ W_j = 2 δ_ij vol_Y`. -/
  W_wedge : ∀ i j y, (TauCeti.SmoothForm.wedge (W i) (W j)).val y =
    (if i = j then (2 : ℝ) else 0) • TauCeti.riemannianVolumeForm orientation y
  /-- AH2 (handedness): the complex structures `I₁, I₂, I₃` of the triple, `W_i(u, v) = g(I_i u, v)`
  (they are determined by `W` and the metric). -/
  I : Fin 3 → (y : Y) → TangentSpace 𝓘(ℝ, E4) y →L[ℝ] TangentSpace 𝓘(ℝ, E4) y
  /-- AH2 (handedness): `W_i(u, v) = g(I_i u, v)`. -/
  W_eq_inner : ∀ i y (u v : TangentSpace 𝓘(ℝ, E4) y),
    (W i).val y ![u, v] = @inner ℝ (TangentSpace 𝓘(ℝ, E4) y) _ (I i y u) v
  /-- **AH2 (handedness): `I₁ I₂ = −I₃`.** Why it is needed: AH1–AH5 hold for both handednesses
  (replace `(W₁, W₂, W₃)` by `(W₁, W₂, −W₃)` and the action `rot A` by `rot (D A D)`,
  `D = diag(1, 1, −1)`; nothing else changes), but the model `G₂`-form
  `φ_N = dx¹²³ + ∑ dxⁱ ∧ W_i` on `ℝ³ × Y` (`φ_prod`) is positive
  only for one of them: for `I₁I₂ = −I₃` it is positive, for `I₁I₂ = +I₃` it is the split form of
  signature `(3,4)` (exact computation).
  Why it holds for the Atiyah–Hitchin manifold with our conventions: in the orthonormal
  coframe `f⁰ = ds, f¹ = aσ₁, f² = bσ₂, f³ = cσ₃` the triple (`R = 1`) is
  `W_i = f⁰ⁱ − f^{jk}` (`(ijk)` cyclic), and its endomorphisms satisfy `I₁I₂ = −I₃`; the Taub–NUT triple
  of (Y4) satisfies the same relation. Satisfiability costs nothing: the flip above turns either
  handedness into the other. -/
  I_quat : ∀ y, (I 0 y).comp (I 1 y) = -(I 2 y)
  /-- AH3: the action of `SO(3)`. -/
  rot : SO3 → Y → Y
  rot_one : ∀ y, rot 1 y = y
  rot_mul : ∀ A B y, rot (A * B) y = rot A (rot B y)
  /-- AH3: joint continuity (smoothness then follows by Myers–Steenrod). -/
  rot_continuous : Continuous fun p : SO3 × Y ↦ rot p.1 p.2
  /-- AH3: each rotation is an isometry. -/
  rot_isometry : ∀ A, Isometry (rot A)
  /-- AH3: each rotation is smooth (needed to state the pull-back below). -/
  rot_smooth : ∀ A, ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (rot A)
  /-- AH3: `SO(3)` rotates the triple, `A^* W_k = ∑_l A_{kl} W_l`. -/
  W_rot : ∀ A k, TauCeti.SmoothForm.mpullback (rot A) (rot_smooth A) (W k) =
    ∑ l, (A : Matrix (Fin 3) (Fin 3) ℝ) k l • W l
  /-- AH3: the rotations about each coordinate axis act smoothly, jointly in the angle and the point, so that
  the generators `ξ_j = d/ds|₀ rot(rotSO3 j s)` of (Y3)
  are smooth vector fields. -/
  rot_gen_smooth : ∀ j : Fin 3,
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)) 𝓘(ℝ, E4) ∞ (fun p : ℝ × Y ↦ rot (rotSO3 j p.1) p.2)
  /-- The radial function. -/
  r : Y → ℝ
  r_continuous : Continuous r
  r_nonneg : ∀ y, 0 ≤ r y
  /-- `r` is proper. -/
  r_tendsto : Filter.Tendsto r (Filter.cocompact Y) Filter.atTop
  /-- `r` is `SO(3)`-invariant (it is `t = |X|` on the end, a function of the orbit). -/
  r_rot : ∀ A y, r (rot A y) = r y
  /-- AH4: the inner radius of the end (`R₁ > 2`: below `|z|² = 2` the model metric degenerates; the real `Y`
  satisfies the clause for every `R₁ > π`). -/
  R₁ : ℝ
  two_lt_R₁ : 2 < R₁
  /-- AH4: the end map, on the eight-fold cover `{|z|² > R₁} ⊂ ℂ²`. -/
  endMap : C2 → Y
  endMap_smooth : ContMDiffOn 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ endMap {z | R₁ < sqNorm z}
  endMap_localDiffeo : IsLocalDiffeomorphOn 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ endMap {z | R₁ < sqNorm z}
  /-- AH4: `r = |X|` on the end. -/
  r_endMap : ∀ z, R₁ < sqNorm z → r (endMap z) = sqNorm z
  /-- AH4: the end map covers `{r > R₁}`. -/
  endMap_surj : ∀ y, R₁ < r y → ∃ z, R₁ < sqNorm z ∧ endMap z = y
  /-- AH4: the fibres are the `Q₈`-orbits (so `{r > R₁} ≅ (R₁, ∞) × SO(3)/D₂`). -/
  endMap_eq_iff : ∀ z z', R₁ < sqNorm z → R₁ < sqNorm z' → (endMap z = endMap z' ↔ Q8Rel z z')
  /-- AH4: `SO(3)`-equivariance through `SU(2)` (the real-linear isometries of `ℂ²` commuting with `i` and `J`),
  `A` being the rotation induced on `x`. -/
  endMap_rot : ∀ (L : C2 →L[ℝ] C2) (A : SO3), (∀ z, sqNorm (L z) = sqNorm z) →
    (∀ z, L (Complex.I • z) = Complex.I • L z) → (∀ z, L (Jq z) = Jq (L z)) →
    (∀ z, xh (L z) = Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (xh z)) →
    ∀ z, R₁ < sqNorm z → endMap (L z) = rot A (endMap z)
  /-- AH4: constants of the exponential decay (one constant per order of derivatives). -/
  C : ℕ → ℝ
  c : ℝ
  c_pos : 0 < c
  /-- AH4: the metric is exponentially close to negative-mass Taub–NUT, with all derivatives. -/
  metric_close : ∀ k z, R₁ < sqNorm z →
    ‖iteratedFDeriv ℝ k (fun z ↦ pullMetric endMap z - fun a b ↦ gTN z (basis a) (basis b)) z‖ ≤
      C k * Real.exp (-c * sqNorm z)
  /-- AH4: the hyperkähler triple is exponentially close to the Taub–NUT triple, with all derivatives. -/
  triple_close : ∀ (i : Fin 3) k z, R₁ < sqNorm z →
    ‖iteratedFDeriv ℝ k (fun z ↦ pullW (W i) endMap z - fun a b ↦ WTN i z (basis a) (basis b)) z‖ ≤
      C k * Real.exp (-c * sqNorm z)
  /-- AH5: no non-zero `L²` harmonic 2-form: a smooth 2-form `β` with `dβ = 0`, `d*β = 0` and
  `∫ |β|² dvol < ∞` vanishes (condition (Y2)). -/
  noL2Harmonic : ∀ β : TauCeti.SmoothForm 𝓘(ℝ, E4) Y ℝ 2,
    TauCeti.mextDerivₗ 𝓘(ℝ, E4) 2 β = 0 →
    TauCeti.SmoothForm.codifferential orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0 →
    (letI : IsContinuousRiemannianBundle E4 (fun y : Y ↦ TangentSpace 𝓘(ℝ, E4) y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞);
      MeasureTheory.Integrable
        (fun y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E4) y) 2 (β.val y) (β.val y))
        (TauCeti.riemannianVolume 𝓘(ℝ, E4) Y)) →
    β = 0

attribute [instance] AtiyahHitchinData.metricSpace AtiyahHitchinData.chartedSpace
  AtiyahHitchinData.isManifold AtiyahHitchinData.riemannianBundle
  AtiyahHitchinData.isContMDiffRiemannianBundle AtiyahHitchinData.isRiemannianManifold
  AtiyahHitchinData.completeSpace AtiyahHitchinData.connectedSpace
  AtiyahHitchinData.secondCountable AtiyahHitchinData.measurableSpace AtiyahHitchinData.borelSpace

end EinsteinSmallDiameter.Construction
