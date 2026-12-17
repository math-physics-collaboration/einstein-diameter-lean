import EinsteinSmallDiameter.Approx.Forms
import EinsteinSmallDiameter.Construction.PrequantumAnalytic
import EinsteinSmallDiameter.Construction.PrequantumAssemblyOdd

/-!
# The curvature form `F` (definition of `F`, the curvature lemma)

The definition is
`F = F₀ + Σ_F ( −⋆^F_⊥ d h̄_F − Σ_{b ∈ Λ_F} d(χ(ρ_b/ρ₀)(𝖺_b + 𝖻_b)) ) + 2m̃ H̄ κ + ω`.

**Lean form of the definition (equal to the formula above off the axes, junk-free on the axes).** The
individual terms of this formula are singular on the *axes* `{ρ_b = 0}` of the arrays (`h̄_F` has
`log ρ_b`, `𝖺_b` behaves like `(u dv − v du)/ρ²`), although their sum is smooth off the planes. A
Lean function has a junk value there, so the definition is rewritten with the identities of the proof of
the curvature lemma (`⋆_X dℓ − ⋆_⊥ dℓ + 2m̃ℓκ = d𝖻_b`, `⋆_X dH^ch = d𝖺_b`, `ℓ = 2ε log(ρ/4L_T)`)
into a sum of terms each of which is smooth off the planes: for the family `σ`,
```
G_σ = −⋆_⊥ d h̄^r + 2m̃ h̄^r κ + Σ_b [ −χ_b ⋆_X d𝔥(X_b) − ℓ_b ⋆_⊥ dχ_b − dχ_b ∧ (𝖺_b + 𝖻_b) ],
h̄^r = h̄_σ − Σ_b χ_b ℓ_b   (smooth across the axes; its value on an axis is the limit),
```
(expand `d(χ(𝖺+𝖻)) = dχ∧(𝖺+𝖻) + χ(⋆_X d(H^ch+ℓ) − ⋆_⊥dℓ + 2m̃ℓκ)` and `𝔥 = ℓ + H^ch`). The other
families are transported: `F = F₀ + Σ_F (Φ_F⁻¹)^* G_σ + ω` (`Φ_F` is an isometry of `g₀` mapping the
planes, arrays, transverse orientations of `σ` to those of `F` and preserving `κ`, by the
affine transport lemma; `h_F = h_σ ∘ Φ_F⁻¹` is the definition of `h_F`).

Conventions (as in `Forms.lean`): unit-lattice Green function `green1` (it differs from the
zero-mean `G_σ` by an additive constant `c₀`, which changes `F` by the closed constant form
`4m̃εc₀κ`, of the size `O(m̃ε)` of `ω`; harmless: the curvature lemma, (iii), has the term `|x|/m̃+|y|/m̃`);
`𝔥(X) = ε·arrayPot(X/L_T)` (charges `−2g_s` at `(0,0,2L_Tj)`; an additive constant is irrelevant since
only `d𝔥` enters); `H^ch(X) = ε·osc(X/L_T)`; `𝖺_b = A dX⁴ + B dX⁵`,
`A = ∫₀^z ∂₅H^ch`, `B = −∫₀^z ∂₄H^ch` (equal to the Fourier series term by term).
The form `ω = x e²⁴ + y e³⁵` is NOT part of `curvF`: L3's theorem `exists_constructionInput` adds its own
correction `−4πg_s(aη²⁴ + bη³⁵)`, `|a|,|b| ≤ 1/8` (`HasPaperCurvature`).

Coordinates: `H ≃ ℝ⁶` by `toE6`; a 1-form at `y` is an element of `E6 →L[ℝ] ℝ`, a 2-form an element
of `E6 [⋀^Fin 2]→L[ℝ] ℝ`; `e^{i+1} = eLin P y i` (the scaled coframe of `Construction/Coframe.lean`), `E_{i+1}
= frameVec P y i` its dual frame.

The lemmas at the end are the curvature lemma, (i), (ii), in the form of L3's hypothesis `ChargeForm`, and the
smoothness of the rough form; all are stated under the relations of the family (`L₂ = L₃`,
`g_s = 5m̃L_T²/π`), without which `F` is not closed (`Δh̄ = −10m̃²` needs `g_s = 5m̃L_T²/π`) and
`h̄^r` is not smooth (the cut-offs `χ_b` are written in the array coordinates, which are isotropic only if
`L₂ = L₃`).
-/

open scoped ContDiff Manifold
open Real

namespace EinsteinSmallDiameter
namespace Approx

open Construction Nil Assembly.Potentials
open Construction.PrequantumCert (Form2 ChargeForm IsEta24 IsEta35)

namespace Curv

/-- The differential of a function on `H` at `y`, in the global chart `toE6`. -/
noncomputable def dH (f : H → ℝ) (y : H) : E6 →L[ℝ] ℝ := fderiv ℝ (f ∘ toE6.symm) (toE6 y)

/-- A covector as an alternating map of degree one. -/
noncomputable def al1 (u : E6 →L[ℝ] ℝ) : E6 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1) u

/-- `u ∧ v` for covectors `u, v` (`(u∧v)(a,b) = u(a)v(b) − u(b)v(a)`). -/
noncomputable def wedge2 (u v : E6 →L[ℝ] ℝ) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 1) (al1 u) (al1 v)

/-- The scaled coframe `e^{i+1} = L_{i+1} η^{i+1}` at `y` (`Construction.coframe`). -/
noncomputable def eLin (P : Params) (y : H) (i : Fin 6) : E6 →L[ℝ] ℝ :=
  (![P.LT, P.L2, P.L3, P.L2, P.L3, P.LT] i) • etaLin y i

/-- The frame `E_{i+1}` dual to `e^{i+1}` at `y`, in coordinates:
`E₁ = L_T⁻¹∂₁`, `E₂ = L₂⁻¹∂₂`, `E₃ = L₃⁻¹(∂₃ + y²∂₁)`, `E₄ = L₂⁻¹(∂₄ + y³∂₆)`,
`E₅ = L₃⁻¹(∂₅ + y⁴∂₁ + y²∂₆)`, `E₆ = L_T⁻¹∂₆` (`η¹ = dy¹ − y²dy³ − y⁴dy⁵`, `η⁶ = dy⁶ − y²dy⁵ − y³dy⁴`). -/
noncomputable def frameVec (P : Params) (y : H) : Fin 6 → E6
  | 0 => P.LT⁻¹ • EuclideanSpace.single 0 1
  | 1 => P.L2⁻¹ • EuclideanSpace.single 1 1
  | 2 => P.L3⁻¹ • (EuclideanSpace.single 2 1 + y.y2 • EuclideanSpace.single 0 1)
  | 3 => P.L2⁻¹ • (EuclideanSpace.single 3 1 + y.y3 • EuclideanSpace.single 5 1)
  | 4 => P.L3⁻¹ • (EuclideanSpace.single 4 1 + y.y4 • EuclideanSpace.single 0 1 +
      y.y2 • EuclideanSpace.single 5 1)
  | 5 => P.LT⁻¹ • EuclideanSpace.single 5 1

/-- `e^{ab}` at `y` (Lean indices `a, b : Fin 6`, one-based indices `a+1, b+1`). -/
noncomputable def e2 (P : Params) (y : H) (a b : Fin 6) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  wedge2 (eLin P y a) (eLin P y b)

/-- `⋆_⊥ u` for the family `σ` (transverse directions `4, 5, 6`, orientation `e⁴⁵⁶`):
`u(E₄) e⁵⁶ + u(E₅) e⁶⁴ + u(E₆) e⁴⁵`. -/
noncomputable def starPerp (P : Params) (y : H) (u : E6 →L[ℝ] ℝ) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  u (frameVec P y 3) • e2 P y 4 5 + u (frameVec P y 4) • e2 P y 5 3 + u (frameVec P y 5) • e2 P y 3 4

/-- `κ = e²⁴ − e³⁵`. -/
noncomputable def kappa (P : Params) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ := e2 P y 1 3 - e2 P y 2 4

/-- `F₀ = m̃(5e¹⁶ − 3e²⁴ + 3e³⁵)`. -/
noncomputable def F0 (P : Params) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  Scales.mt P • ((5 : ℝ) • e2 P y 0 5 - (3 : ℝ) • e2 P y 1 3 + (3 : ℝ) • e2 P y 2 4)

/-- The `i`-th transverse coordinate (`X⁴, X⁵, z` for `i = 0, 1, 2`) of the array `b = (2m, 2n)` of
the family `σ` (`Forms.Xarr`). -/
noncomputable def Xc (P : Params) (mn : ℤ × ℤ) (i : Fin 3) (y : H) : ℝ :=
  Xarr P (2 * mn.1) (2 * mn.2) y i

/-- `ρ_b = |(X⁴, X⁵)|` of the array `b = (2m, 2n)`. -/
noncomputable def rhoB (P : Params) (mn : ℤ × ℤ) (y : H) : ℝ := rhoAx (Xarr P (2 * mn.1) (2 * mn.2) y)

/-- The cut-off `χ_b = χ(ρ_b/ρ₀)`, `ρ₀ = L₂/4`. -/
noncomputable def chiB (P : Params) (mn : ℤ × ℤ) (y : H) : ℝ := cutoff (rhoB P mn y / (P.L2 / 4))

/-- `ℓ_b = 2ε log(ρ_b/(4L_T))`. -/
noncomputable def ellB (P : Params) (mn : ℤ × ℤ) (y : H) : ℝ :=
  2 * Scales.ε P * Real.log (rhoB P mn y / (4 * P.LT))

/-- The array potential `𝔥(X) = ε·arrayPot(X/L_T)` (charges `−2g_s` at `(0,0,2L_Tj)`). -/
noncomputable def hArr (P : Params) (X : Assembly.Potentials.E3) : ℝ := Scales.ε P * arrayPot ((1 / P.LT) • X)

/-- The oscillating part `H^ch(X) = ε·osc(X/L_T)`. -/
noncomputable def hCh (P : Params) (X : Assembly.Potentials.E3) : ℝ := Scales.ε P * osc ((1 / P.LT) • X)

/-- `⋆_X d𝔥(X_b)` at `y`: `∂₄𝔥 dX⁵∧dz + ∂₅𝔥 dz∧dX⁴ + ∂_z𝔥 dX⁴∧dX⁵` (orientation `(X⁴, X⁵, z)`). -/
noncomputable def starXdh (P : Params) (mn : ℤ × ℤ) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  let X := Xarr P (2 * mn.1) (2 * mn.2) y
  let g := fderiv ℝ (hArr P) X
  let dX : Fin 3 → E6 →L[ℝ] ℝ := fun i ↦ dH (Xc P mn i) y
  g (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) • wedge2 (dX 1) (dX 2) +
    g (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) • wedge2 (dX 2) (dX 0) +
    g (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) • wedge2 (dX 0) (dX 1)

/-- The primitive `𝖺_b = A dX⁴ + B dX⁵` of `⋆_X dH^ch`: `A = ∫₀^z ∂₅H^ch(X⁴,X⁵,t) dt`,
`B = −∫₀^z ∂₄H^ch(X⁴,X⁵,t) dt`. -/
noncomputable def aB (P : Params) (mn : ℤ × ℤ) (y : H) : E6 →L[ℝ] ℝ :=
  let X := Xarr P (2 * mn.1) (2 * mn.2) y
  let A := ∫ t in (0 : ℝ)..(X 2), fderiv ℝ (hCh P) (mk3 (X 0) (X 1) t) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  let B := -∫ t in (0 : ℝ)..(X 2), fderiv ℝ (hCh P) (mk3 (X 0) (X 1) t) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  A • dH (Xc P mn 0) y + B • dH (Xc P mn 1) y

/-- `𝖻_b = 4m̃ε(1 − log(ρ_b/4L_T))(X⁴e² − X⁵e³)`. -/
noncomputable def bB (P : Params) (mn : ℤ × ℤ) (y : H) : E6 →L[ℝ] ℝ :=
  (4 * Scales.mt P * Scales.ε P * (1 - Real.log (rhoB P mn y / (4 * P.LT)))) •
    (Xc P mn 0 y • eLin P y 1 - Xc P mn 1 y • eLin P y 2)

/-- The unit-lattice point `x = (y⁴, y⁵)/2` of the base (`x = X/(2L₂)` when `L₂ = L₃`; as in `hσ`). -/
noncomputable def baseUnit (P : Params) (y : H) : E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![P.L2 * y.y4 / (2 * P.L2), P.L3 * y.y5 / (2 * P.L2)]

/-- The lattice point `(m, n) ∈ ℤ²` of `E2`. -/
noncomputable def latPt (mn : ℤ × ℤ) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(mn.1 : ℝ), mn.2]

/-- The regular part `g` of the unit Green function (`G = log|x| + g` near `0`, witness of
`exists_green_unit`). -/
noncomputable def greenG1 : E2 → ℝ := Classical.choose (Classical.choose_spec exists_green_unit)

/-- The regularised unit Green function `G₁(x) − Σ_λ χ(8|x−λ|) log|x−λ|`, with its limit value `g(0)` at the
lattice points (smooth on `ℝ²`: near `λ` it is `g(x − λ)`, the other cut-offs vanishing there). -/
noncomputable def greenR1 (x : E2) : ℝ :=
  open Classical in
  if x ∈ rectLattice 1 1 then greenG1 0
  else green1 x - ∑' mn : ℤ × ℤ, cutoff (8 * ‖x - latPt mn‖) * Real.log ‖x - latPt mn‖

/-- `h̄^r = h̄_σ − Σ_b χ_b ℓ_b` (smooth on `H`; for `L₂ = L₃`, `ρ_b = 2L₂|x − λ|`, so
`ℓ_b = 2ε(log|x−λ| + log(L₂/(2L_T)))`). -/
noncomputable def hbarReg (P : Params) (y : H) : ℝ :=
  2 * Scales.ε P * (greenR1 (baseUnit P y) -
    Real.log (P.L2 / (2 * P.LT)) * ∑' mn : ℤ × ℤ, cutoff (8 * ‖baseUnit P y - latPt mn‖))

/-- The contribution of the family `σ` (see the module docstring):
`G_σ = −⋆_⊥ dh̄^r + 2m̃h̄^rκ + Σ_b [−χ_b ⋆_X d𝔥(X_b) − ℓ_b ⋆_⊥dχ_b − dχ_b ∧ (𝖺_b + 𝖻_b)]`.
Sign of the `ℓ_b ⋆_⊥dχ_b` term: expanding
`−⋆_⊥ d(χℓ)` gives `−ℓ ⋆_⊥ dχ`; with `+` the form is not closed on the annulus `ρ₀ < ρ_b < 2ρ₀`. -/
noncomputable def Gsigma (P : Params) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  -starPerp P y (dH (hbarReg P) y) + (2 * Scales.mt P * hbarReg P y) • kappa P y +
    ∑' mn : ℤ × ℤ, (-(chiB P mn y • starXdh P mn y) - ellB P mn y • starPerp P y (dH (chiB P mn) y) -
      wedge2 (dH (chiB P mn) y) (aB P mn y + bB P mn y))

/-- Pull-back of a 2-form field on `H` by a map `ψ : H → H` (in the chart `toE6`). -/
noncomputable def pull2 (ψ : H → H) (G : H → E6 [⋀^Fin 2]→L[ℝ] ℝ) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  (G (ψ y)).compContinuousLinearMap (fderiv ℝ (toE6 ∘ ψ ∘ toE6.symm) (toE6 y))

/-- **The curvature form `F` without `ω`**, at a point of `H`:
`F₀ + Σ_F (Φ_F⁻¹)^* G_σ`. -/
noncomputable def curvAt (P : Params) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  F0 P y + ∑ F ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam), pull2 (⇑(Phi F)⁻¹) (Gsigma P) y

end Curv

open Curv

/-- `curvAt` as a rough 2-form on `H° = HcircOpens`. -/
noncomputable def curvRough (P : Params) : TauCeti.RoughForm 𝓘(ℝ, E6) HcircOpens ℝ 2 :=
  fun y ↦ curvAt P (y : H)

/-- **The curvature form `F` with `ω = 0`**, as a smooth 2-form on `H°`
(`PrequantumCert.Form2`). Junk-free definition: if the rough form were not smooth the value would be `0`;
`curvRough_smooth` shows it is smooth for the family's parameters, so `(curvF P).val = curvRough P`
there (`curvF_val`). -/
noncomputable def curvF (P : Params) : Form2 :=
  open Classical in
  if h : TauCeti.IsSmoothForm 𝓘(ℝ, E6) ∞ (curvRough P) then ⟨curvRough P, h.mem_smoothBundleForms⟩
  else 0

/-- **The bundle curvature is the form `F`.** `I.F = F − 4πg_s(aη²⁴ + bη³⁵)` with `|a|, |b| ≤ 1/8`:
exactly the form in which L3's `PrequantumCert.exists_constructionInput` delivers it (with
`F := curvF I.P`); the correction is `ω = x e²⁴ + y e³⁵`, `|x|, |y| ≤ π ε m̃`.
Second conjunct: `HasOddGauge I` (`PrequantumAssemblyOdd.lean`): the regular connection `I.N.A` is odd under
the reflection (so `A(n,0)(u,0)=0`) and `dA = chartF^*F + 2g_sΩ` on the punctured tube; projections `HasPaperCurvature.curv`, `.odd`. -/
def HasPaperCurvature (I : ConstructionInput) : Prop :=
  (∃ (a b : ℝ) (ω₂₄ ω₃₅ : Form2), IsEta24 ω₂₄ ∧ IsEta35 ω₃₅ ∧ |a| ≤ 1 / 8 ∧ |b| ≤ 1 / 8 ∧
    I.F = curvF I.P - (2 : ℝ) • ((2 * Real.pi * I.P.gs * a) • ω₂₄ + (2 * Real.pi * I.P.gs * b) • ω₃₅)) ∧
  Construction.PrequantumCert.HasOddGauge I

/-- The curvature clause of `HasPaperCurvature`. -/
theorem HasPaperCurvature.curv {I : ConstructionInput} (h : HasPaperCurvature I) :
    ∃ (a b : ℝ) (ω₂₄ ω₃₅ : Form2), IsEta24 ω₂₄ ∧ IsEta35 ω₃₅ ∧ |a| ≤ 1 / 8 ∧ |b| ≤ 1 / 8 ∧
      I.F = curvF I.P - (2 : ℝ) • ((2 * Real.pi * I.P.gs * a) • ω₂₄ + (2 * Real.pi * I.P.gs * b) • ω₃₅) := h.1

/-- The odd-gauge clause of `HasPaperCurvature`. -/
theorem HasPaperCurvature.odd {I : ConstructionInput} (h : HasPaperCurvature I) :
    Construction.PrequantumCert.HasOddGauge I := h.2

/-! ### Lemmas -/

/-- **Lemma.** `E_j` is the dual frame of `e^i`: `e^i(E_j) = δ_ij`. Proof: `fin_cases i <;> fin_cases j`,
unfold `eLin`, `etaLin`, `frameVec`, `simp`, `field_simp` (`L_T, L₂, L₃ > 0`). -/
theorem eLin_frameVec (P : Params) (y : H) (i j : Fin 6) :
    eLin P y i (frameVec P y j) = if i = j then 1 else 0 := by
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  fin_cases i <;> fin_cases j <;>
    simp [eLin, etaLin, frameVec, dy] <;> field_simp <;> (try (right; ring))

namespace Curv

/-! ### Helpers for `hbarReg_smooth` -/

lemma green1_spec : ∃ C : ℝ,
      (∀ x, green1 (x + EuclideanSpace.single 0 1) = green1 x) ∧
      (∀ x, green1 (x + EuclideanSpace.single 1 1) = green1 x) ∧
      ContDiffOn ℝ ∞ green1 (rectLattice 1 1)ᶜ ∧
      ContDiffOn ℝ ∞ greenG1 (Metric.ball 0 (1 / 2)) ∧
      (∀ x ∈ Metric.ball (0 : E2) (1 / 2), x ≠ 0 → green1 x = Real.log ‖x‖ + greenG1 x) := by
  obtain ⟨C, h1, h2, h3, -, h5, h6, -⟩ := Classical.choose_spec (Classical.choose_spec exists_green_unit)
  exact ⟨C, h1, h2, h3, h5, h6⟩

lemma latPt_eq (mn : ℤ × ℤ) :
    latPt mn = mn.1 • (EuclideanSpace.single (0 : Fin 2) (1:ℝ)) + mn.2 • EuclideanSpace.single (1 : Fin 2) (1:ℝ) := by
  ext i; fin_cases i <;> simp [latPt]

lemma green1_latPt (x : E2) (mn : ℤ × ℤ) : green1 (x + latPt mn) = green1 x := by
  obtain ⟨C, h1, h2, -⟩ := green1_spec
  have p1 : Function.Periodic green1 (EuclideanSpace.single (0 : Fin 2) (1:ℝ)) := h1
  have p2 : Function.Periodic green1 (EuclideanSpace.single (1 : Fin 2) (1:ℝ)) := h2
  rw [latPt_eq, ← add_assoc, (p2.zsmul mn.2) _, (p1.zsmul mn.1) x]

lemma latPt_zero : latPt ((0:ℤ),(0:ℤ)) = 0 := by ext i; fin_cases i <;> simp [latPt]

lemma norm_latPt_ge (mn : ℤ × ℤ) : |(mn.1:ℝ)| ≤ ‖latPt mn‖ ∧ |(mn.2:ℝ)| ≤ ‖latPt mn‖ := by
  constructor
  · have := EuclideanSpace.norm_eq (latPt mn)
    have h := PiLp.norm_apply_le (latPt mn) 0
    simpa [latPt] using h
  · have h := PiLp.norm_apply_le (latPt mn) 1
    simpa [latPt] using h

lemma finite_near (x : E2) (R : ℝ) : {mn : ℤ × ℤ | ‖x - latPt mn‖ < R}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge (‖x‖ + R)
  apply Set.Finite.subset ((Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-(N:ℤ)) N).finite_toSet)
  intro mn hmn
  simp only [Set.mem_setOf_eq] at hmn
  obtain ⟨h1, h2⟩ := norm_latPt_ge mn
  have : ‖latPt mn‖ ≤ ‖x‖ + R := by
    have := norm_sub_norm_le (latPt mn) x
    rw [norm_sub_rev] at this
    linarith [norm_sub_rev x (latPt mn)]
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  have a1 := abs_le.mp (h1.trans (this.trans hN))
  have a2 := abs_le.mp (h2.trans (this.trans hN))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> [exact_mod_cast a1.1; exact_mod_cast a1.2; exact_mod_cast a2.1; exact_mod_cast a2.2]


lemma cutoff_contDiff : ContDiff ℝ ∞ cutoff := by
  unfold cutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma cutoff_of_le {t : ℝ} (h : t ≤ 1) : cutoff t = 1 := by
  unfold cutoff; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num

lemma cutoff_of_ge {t : ℝ} (h : 2 ≤ t) : cutoff t = 0 := by
  unfold cutoff; rw [Real.smoothTransition.one_of_one_le (by linarith)]; norm_num

lemma contDiffAt_tsum_local (f : ℤ × ℤ → E2 → ℝ) (x : E2) (s : Finset (ℤ × ℤ))
    (hs : ∀ᶠ x' in nhds x, ∀ mn, mn ∉ s → f mn x' = 0)
    (hf : ∀ mn, ContDiffAt ℝ ∞ (f mn) x) : ContDiffAt ℝ ∞ (fun x' => ∑' mn, f mn x') x := by
  have : (fun x' => ∑' mn, f mn x') =ᶠ[nhds x] fun x' => ∑ mn ∈ s, f mn x' := by
    filter_upwards [hs] with x' h
    exact tsum_eq_sum h
  refine ContDiffAt.congr_of_eventuallyEq ?_ this
  exact ContDiffAt.sum fun mn _ => hf mn

lemma contDiffAt_cutoffTerm (mn : ℤ × ℤ) (x : E2) :
    ContDiffAt ℝ ∞ (fun x' => cutoff (8 * ‖x' - latPt mn‖)) x := by
  by_cases h : x = latPt mn
  · subst h
    have : (fun x' => cutoff (8 * ‖x' - latPt mn‖)) =ᶠ[nhds (latPt mn)] fun _ => (1:ℝ) := by
      have : Metric.ball (latPt mn) (1/8) ∈ nhds (latPt mn) := Metric.ball_mem_nhds _ (by norm_num)
      filter_upwards [this] with x' hx'
      rw [Metric.mem_ball, dist_eq_norm] at hx'
      exact cutoff_of_le (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have hn : ContDiffAt ℝ ∞ (fun x' : E2 => ‖x' - latPt mn‖) x :=
      ContDiffAt.norm ℝ (contDiffAt_id.sub contDiffAt_const) (sub_ne_zero.mpr h)
    exact cutoff_contDiff.contDiffAt.comp x (contDiffAt_const.mul hn)

lemma cutoffTerm_eq_zero (x x' : E2) (mn : ℤ × ℤ) (hx : ¬ ‖x - latPt mn‖ < 5/4) (hx' : ‖x' - x‖ < 1) :
    cutoff (8 * ‖x' - latPt mn‖) = 0 := by
  apply cutoff_of_ge
  have := norm_sub_norm_le (x - latPt mn) (x - x')
  have h2 : x - latPt mn - (x - x') = x' - latPt mn := by abel
  rw [h2, norm_sub_rev x x'] at this
  linarith [not_lt.mp hx]

lemma contDiff_cutoffSum : ContDiff ℝ ∞ (fun x : E2 => ∑' mn : ℤ × ℤ, cutoff (8 * ‖x - latPt mn‖)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨s, hs⟩ := (finite_near x (5/4)).exists_finset_coe
  apply contDiffAt_tsum_local (fun mn x' => cutoff (8 * ‖x' - latPt mn‖)) x s
  · filter_upwards [Metric.ball_mem_nhds x one_pos] with x' hx' mn hmn
    refine cutoffTerm_eq_zero x x' mn ?_ (by simpa [dist_eq_norm] using hx')
    intro h
    apply hmn
    have : mn ∈ {mn : ℤ × ℤ | ‖x - latPt mn‖ < 5/4} := h
    rw [← hs] at this; exact_mod_cast this
  · exact fun mn => contDiffAt_cutoffTerm mn x


lemma mem_rect_iff (x : E2) : x ∈ rectLattice 1 1 ↔ ∃ mn : ℤ × ℤ, x = latPt mn := by
  constructor
  · rintro ⟨m, n, h0, h1⟩
    refine ⟨(m, n), ?_⟩
    ext i; fin_cases i <;> simp [latPt, h0, h1]
  · rintro ⟨mn, rfl⟩
    exact ⟨mn.1, mn.2, by simp [latPt], by simp [latPt]⟩

lemma latPt_sub (a b : ℤ × ℤ) : latPt a - latPt b = latPt (a - b) := by
  ext i; fin_cases i <;> simp [latPt]

lemma one_le_norm_latPt (mn : ℤ × ℤ) (h : mn ≠ 0) : 1 ≤ ‖latPt mn‖ := by
  obtain ⟨h1, h2⟩ := norm_latPt_ge mn
  by_contra hlt
  push_neg at hlt
  have a1 : |mn.1| < 1 := by exact_mod_cast h1.trans_lt hlt
  have a2 : |mn.2| < 1 := by exact_mod_cast h2.trans_lt hlt
  apply h
  have := abs_lt.mp a1; have := abs_lt.mp a2
  ext <;> simp <;> omega

lemma norm_sub_latPt_ge (x : E2) (a b : ℤ × ℤ) (hab : a ≠ b) (hx : ‖x - latPt a‖ < 1/8) :
    7/8 ≤ ‖x - latPt b‖ := by
  have h1 := one_le_norm_latPt (b - a) (sub_ne_zero.mpr hab.symm)
  have e : latPt b - latPt a = latPt (b - a) := latPt_sub b a
  have h3 := norm_sub_le (x - latPt a) (x - latPt b)
  have h4 : ‖latPt b - latPt a‖ = ‖(x - latPt a) - (x - latPt b)‖ := by congr 1; abel
  have : ‖latPt b - latPt a‖ ≤ ‖x - latPt b‖ + ‖x - latPt a‖ := by linarith
  rw [e] at this
  linarith

lemma contDiffAt_greenR1 (x : E2) : ContDiffAt ℝ ∞ greenR1 x := by
  obtain ⟨C, -, -, hG, hg, hgg⟩ := green1_spec
  by_cases hA : ∃ a : ℤ × ℤ, ‖x - latPt a‖ < 1/8
  · obtain ⟨a, ha⟩ := hA
    have hball : Metric.ball (latPt a) (1/8) ∈ nhds x := Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_eq_norm]; exact ha)
    have heq : greenR1 =ᶠ[nhds x] fun x' => greenG1 (x' - latPt a) := by
      filter_upwards [hball] with x' hx'
      rw [Metric.mem_ball, dist_eq_norm] at hx'
      unfold greenR1
      split_ifs with hl
      · obtain ⟨mn', hmn'⟩ := (mem_rect_iff x').mp hl
        have : mn' = a := by
          by_contra hne
          have := norm_sub_latPt_ge x' a mn' (Ne.symm hne) hx'
          rw [hmn', sub_self, norm_zero] at this
          linarith
        subst this; subst hmn'; simp
      · have hne : x' ≠ latPt a := fun h => hl ((mem_rect_iff x').mpr ⟨a, h⟩)
        have hsum : ∑' mn : ℤ × ℤ, cutoff (8 * ‖x' - latPt mn‖) * Real.log ‖x' - latPt mn‖ =
            Real.log ‖x' - latPt a‖ := by
          rw [tsum_eq_single a]
          · rw [cutoff_of_le (by linarith), one_mul]
          · intro b hb
            have := norm_sub_latPt_ge x' a b (Ne.symm hb) hx'
            rw [cutoff_of_ge (by linarith), zero_mul]
        rw [hsum]
        have hu : ‖x' - latPt a‖ < 1/2 := by linarith
        have := hgg (x' - latPt a) (by simpa using hu) (sub_ne_zero.mpr hne)
        have hper : green1 x' = green1 (x' - latPt a) := by
          have := green1_latPt (x' - latPt a) a
          simpa using this
        rw [hper, this]; ring
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    have hb : Metric.ball (0:E2) (1/2) ∈ nhds (x - latPt a) := Metric.isOpen_ball.mem_nhds (by
      simp; linarith)
    exact (hg.contDiffAt hb).comp x (contDiffAt_id.sub contDiffAt_const)
  · push_neg at hA
    have hball : Metric.ball x (1/16) ∈ nhds x := Metric.ball_mem_nhds _ (by norm_num)
    have hnl : ∀ x' ∈ Metric.ball x (1/16), x' ∉ rectLattice 1 1 := by
      intro x' hx' hl
      obtain ⟨mn, hmn⟩ := (mem_rect_iff x').mp hl
      rw [Metric.mem_ball, dist_eq_norm] at hx'
      subst hmn
      linarith [hA mn, norm_sub_rev (latPt mn) x]
    have heq : greenR1 =ᶠ[nhds x] fun x' => green1 x' -
        ∑' mn : ℤ × ℤ, cutoff (8 * ‖x' - latPt mn‖) * Real.log ‖x' - latPt mn‖ := by
      filter_upwards [hball] with x' hx'
      unfold greenR1
      rw [if_neg (hnl x' hx')]
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    refine ContDiffAt.sub ?_ ?_
    · exact hG.contDiffAt (Filter.mem_of_superset hball (fun x' hx' => hnl x' hx'))
    · obtain ⟨s, hs⟩ := (finite_near x (5/4)).exists_finset_coe
      apply contDiffAt_tsum_local (fun mn x' => cutoff (8 * ‖x' - latPt mn‖) * Real.log ‖x' - latPt mn‖) x s
      · filter_upwards [Metric.ball_mem_nhds x one_pos] with x' hx' mn hmn
        have : ¬ ‖x - latPt mn‖ < 5/4 := by
          intro h
          apply hmn
          have : mn ∈ {mn : ℤ × ℤ | ‖x - latPt mn‖ < 5/4} := h
          rw [← hs] at this; exact_mod_cast this
        show cutoff (8 * ‖x' - latPt mn‖) * Real.log ‖x' - latPt mn‖ = 0
        rw [cutoffTerm_eq_zero x x' mn this (by simpa [dist_eq_norm] using hx'), zero_mul]
      · intro mn
        have hne : x - latPt mn ≠ 0 := by
          intro h; have := hA mn; rw [h, norm_zero] at this; linarith
        have hn : ContDiffAt ℝ ∞ (fun x' : E2 => ‖x' - latPt mn‖) x :=
          ContDiffAt.norm ℝ (contDiffAt_id.sub contDiffAt_const) hne
        refine (contDiffAt_cutoffTerm mn x).mul ?_
        exact ContDiffAt.log hn (by simpa using hne)


lemma contDiff_baseUnit (P : Params) : ContDiff ℝ ∞ (fun z : E6 => baseUnit P (toE6.symm z)) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp [baseUnit]
    exact (contDiff_const.mul (EuclideanSpace.proj (3 : Fin 6) : E6 →L[ℝ] ℝ).contDiff).div_const _
  · simp [baseUnit]
    exact (contDiff_const.mul (EuclideanSpace.proj (4 : Fin 6) : E6 →L[ℝ] ℝ).contDiff).div_const _

/-- `h̄^r` is smooth. -/
lemma hbarReg_contDiff (P : Params) : ContDiff ℝ ∞ (hbarReg P ∘ toE6.symm) := by
  have h1 := contDiff_baseUnit P
  have h2 := contDiffAt_greenR1
  have hg : ContDiff ℝ ∞ greenR1 := contDiff_iff_contDiffAt.mpr h2
  have hs := contDiff_cutoffSum
  have : hbarReg P ∘ toE6.symm = fun z => 2 * Scales.ε P * (greenR1 (baseUnit P (toE6.symm z)) -
      Real.log (P.L2 / (2 * P.LT)) * ∑' mn : ℤ × ℤ, cutoff (8 * ‖baseUnit P (toE6.symm z) - latPt mn‖)) := rfl
  rw [this]
  exact contDiff_const.mul ((hg.comp h1).sub (contDiff_const.mul (hs.comp h1)))

end Curv

/-- **Lemma.** `h̄^r` is smooth on `H` when `L₂ = L₃`. Proof: near a lattice point `λ`,
`greenR1 x = g(x − λ)` (periodicity of `green1`, `exists_green_unit`; the other cut-offs vanish on
`B(λ, 1/8)`), smooth; away from the lattice `green1` is smooth and the sum is locally finite with
smooth terms. The second sum is locally finite with smooth terms. -/
theorem hbarReg_smooth (P : Params) (h23 : P.L2 = P.L3) : ContDiff ℝ ∞ (hbarReg P ∘ toE6.symm) :=
  Curv.hbarReg_contDiff P

end Approx
end EinsteinSmallDiameter
