import EinsteinSmallDiameter.Approx.Inputs
import EinsteinSmallDiameter.Construction.NearPlane
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

/-!
# The end model: reference forms on the unwrapped Taub–NUT space `W = ℝ³ × ℂ²` (the product-frame lemma, the radial gauge lemma, the splitting, the external-part lemma)

**Purpose.** `CoreCover` is cut off exactly at `g_s r_Y = r₁ = 2r_c`, which is the upper end of all regions of
`CoreChartSmall`, so reference charts of size `≍ ρ` around points near `r₁` do not fit in it. All forms involved extend to
the *unwrapped* end space, and the bounds for them are coordinate bounds there. This file only DEFINES the objects.

**The space.** `W := E3 × C2` with `E3 = ℝ³` (Heisenberg coordinates `n` of `N`, exactly as in `Construction/Core.lean`)
and `C2 = ℂ²` (`AHEndModel.C2`, the eight-fold cover of the end of `Y` of AH4; `z ↦ (x(z), ψ̃)` is the unwrapped
Taub–NUT coordinate system `(x, ψ̃)`, `|x(z)| = |z|²`). We use `z` and not `(x, ψ̃)` because AH4
(`endMap`, `metric_close`, `triple_close`), `NearPlaneData'.lift` and `NearPlaneData'.lift_theta` are all stated in `z`.
The covering `endCore P AH : W → E3 × Y`, `(n, z) ↦ (n, endMap z)`, lands in `CoreCover` iff `g_s|z|² < r₁`
(`endCoverPt`). Scaled transverse coordinates: `X(z) = g_s Xt(z)` with `Xt z = (x₂, −x₃, x₁) = (X⁴, X⁵, X⁶)/g_s`
(`NearPlane.Xt`, so `|X| = g_s|z|²`).

**Conventions.** Forms on `W` are `EndForm k := W [⋀^Fin k]→L[ℝ] ℝ`; reference forms are maps `W → EndForm k`
(`EndRough k`). `m̃ = Scales.mt P`, `V = 1 − 2g_s/|X| = AHEndModel.Vfun z` (`endV_eq`). Indices of the six-dimensional
coframe follow `phiAdd`/`eC`: `endE P a ↔ e^{a+1}`, `a : Fin 6`.

**Contents.**
* `lamEnd P i n`: `λ¹ = L_T(dn¹ − n²dn³)`, `λ² = L₂dn²`, `λ³ = L₃dn³` (the forms `lam` read in `W`);
  `nMul a n`: left translation of `N` in the coordinates `n`: `λⁱ ∘ (n ↦ nMul a n) = λⁱ` (`lamEnd_nMul`);
  the product 3-form `endPhiTN P` (`= λ¹²³ + Σλⁱ∧g_s²Wᵢ^TN`, i.e. the Taub–NUT product structure `φ_prod^TN` in `W`).
* `endTheta z`, `endDX P a z`: the connection form `θ_model` of the model and the differentials of the scaled
  coordinates `X⁴, X⁵, X⁶` (`endDX P 0/1/2`), as 1-forms on `W` (pulled back by `snd`).
* `endE P a n z` (the product-frame lemma, exact): `e¹ = λ¹ − 2m̃X⁴dX⁵`, `e² = λ²`, `e³ = λ³`, `e⁴ = dX⁴`, `e⁵ = dX⁵`,
  `e⁶ = dX⁶ + 2m̃(X⁵λ² + X⁴λ³)`.
* `endThetaLin` (`θ_lin = m̃(−5X⁶λ¹ + 3X⁴λ² − 3X⁵λ³)`), `endThetaA = g_sθ_model + θ_lin`, `endJ0 = −e¹⁶ − e²⁴ + e³⁵`,
  `endPhiA = θ_A∧J₀ + e¹²³ + V(e¹⁴⁵ + e³⁴⁶ + e²⁵⁶)` (the splitting `φ_add = φ_A + φ_ext`; the `V`-terms are
  `Im Ω₀ + h^sχ_σ` with `c_{F'} = 1 + h^s` for the three other families near the plane `σ`).
* `endRadialK`: the radial homotopy operator `K` of `N × ℝ³`, in the coordinates `(n, X)` of `E3 × E3`
  (`Kω = ∫₀¹ m_s^*(ι_{X^a∂_a}ω) ds/s`, `m_s(n,X) = (n, sX)`); stated on `E3 × E3`, the space of the product chart
  `(n, X)` of the product-frame lemma, which `endXmap` (`(n,z) ↦ (n, X(z))`) relates to `W`.
* `endAffine`: the affine reference charts of `W` at a centre `p₀` (translation in `n` by left multiplication, in `z`
  by real translation and dilation `δ`), i.e. the charts used by `PointRef`: composed with the linear identification
  `E7 ≃ E3 × C2` (`ShellReduceRef`, to be defined with the first use).

**Not defined here:** `gauge8` (`A_F = K(dA_F)`), `φ_ext`, `γ_A`: they need the bundle `P̃` and
`NearPlaneData'`, whose forms are already read in `W` through `NearPlaneData'.lift_theta`.
-/

open scoped ContDiff Manifold ComplexConjugate
namespace EinsteinSmallDiameter
namespace Approx

open Construction Nil AHEndModel

namespace EndDefs

/-- The unwrapped end space `W = ℝ³ × ℂ²`. -/
abbrev W : Type := E3 × C2

/-- Forms of degree `k` on the vector space `W`. -/
abbrev EndForm (k : ℕ) : Type := W [⋀^Fin k]→L[ℝ] ℝ

/-- A form-valued function on `W` (a "rough form" of the reference model; smoothness is a separate statement). -/
abbrev EndRough (k : ℕ) : Type := W → EndForm k

/-! ### The covering of the end by `W` -/

/-- The covering map `W ⊇ {|z|² > R₁} → ℝ³ × Y`, `(n, z) ↦ (n, endMap z)`. -/
noncomputable def endCore (AH : AtiyahHitchinData) (q : W) : E3 × AH.Y :=
  (q.1, AH.endMap q.2)

/-- Away from the cut-off, a point of `W` is a point of `CoreCover`: `g_s|z|² < r₁` and `|z|² > R₁`. -/
noncomputable def endCoverPt (P : Params) (AH : AtiyahHitchinData) (q : W) (hR : AH.R₁ < sqNorm q.2)
    (h : P.gs * sqNorm q.2 < P.r1) : CoreCover P AH :=
  ⟨endCore AH q, by
    show P.gs * AH.r (AH.endMap q.2) < P.r1
    rw [AH.r_endMap q.2 hR]; exact h⟩

/-! ### Forms on `W` -/

/-- A linear functional on `ℂ²` as a 1-form on `W` (through `snd`). -/
noncomputable def sndForm (f : C2 →L[ℝ] ℝ) : EndForm 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ W ℝ (0 : Fin 1) (f.comp (ContinuousLinearMap.snd ℝ _ _))

/-- A linear functional on `ℝ³` as a 1-form on `W` (through `fst`). -/
noncomputable def fstForm (f : E3 →L[ℝ] ℝ) : EndForm 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ W ℝ (0 : Fin 1) (f.comp (ContinuousLinearMap.fst ℝ _ _))

/-- The coordinate form `dn^j` on `W`. -/
noncomputable def dnW (j : Fin 3) : EndForm 1 := fstForm (EuclideanSpace.proj j)

/-- The left-invariant coframe `λ¹, λ², λ³` of `N` at the point `n`, as 1-forms on `W`
(`λ¹ = L_T(dn¹ − n²dn³)`, `λ² = L₂dn²`, `λ³ = L₃dn³`; compare `Approx.lamN`). -/
noncomputable def lamEnd (P : Params) (i : Fin 3) (n : E3) : EndForm 1 :=
  match i with
  | 0 => P.LT • (dnW 0 - (n 1) • dnW 2)
  | 1 => P.L2 • dnW 1
  | 2 => P.L3 • dnW 2

/-- Left translation of `N` by `a`, in the coordinates `n`: `(a·n)¹ = a¹ + n¹ + a²n³`, `(a·n)² = a² + n²`,
`(a·n)³ = a³ + n³`. The forms `λⁱ` are invariant (`λ¹(a n) = L_T(dn¹ + a²dn³ − (a²+n²)dn³)`). -/
noncomputable def nMul (a n : E3) : E3 :=
  WithLp.toLp 2 ![a 0 + n 0 + a 1 * n 2, a 1 + n 1, a 2 + n 2]

/-- The model connection form `θ_model(z)` (`AHEndModel.theta z`) as a continuous linear functional on `ℂ²`. -/
noncomputable def thetaCLM (z : C2) : C2 →L[ℝ] ℝ :=
  (4 / sqNorm z) • (Complex.imCLM.comp
    (((ContinuousLinearMap.mul ℝ ℂ (conj z.1)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
      ((ContinuousLinearMap.mul ℝ ℂ (conj z.2)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))))

theorem thetaCLM_apply (z w : C2) : thetaCLM z w = theta z w := by
  simp [thetaCLM, theta, div_eq_mul_inv, mul_comm]
  ring

/-- The 1-form `θ_model` on `W` at the point `(n, z)`. -/
noncomputable def endTheta (z : C2) : EndForm 1 := sndForm (thetaCLM z)

/-- The differential of the scaled transverse coordinate `X^{a+4} = g_s·Xt(z)_a` (`a : Fin 3`; `Xt = (x₂, −x₃, x₁)`,
so `(X⁴, X⁵, X⁶) = endDX 0, 1, 2` integrated) at `z`, as a 1-form on `W`. -/
noncomputable def endDX (P : Params) (a : Fin 3) (z : C2) : EndForm 1 :=
  sndForm (P.gs • ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).comp (fderiv ℝ Xt z)))

/-- The scaled transverse coordinates `X = g_s Xt(z) ∈ ℝ³` (`X⁴, X⁵, X⁶ = X 0, X 1, X 2`). -/
noncomputable def endX (P : Params) (z : C2) : E3 := P.gs • Xt z

/-- `V = 1 − 2g_s/|X|`: the Taub–NUT function of the model, `= Vfun z` (since `|X| = g_s|z|²`). Definition. -/
noncomputable def endV (z : C2) : ℝ := Vfun z

theorem endV_eq (z : C2) : endV z = 1 - 2 / sqNorm z := rfl

/-- Wedge of three 1-forms on `W`. -/
noncomputable def w3 (a b c : EndForm 1) : EndForm 3 :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) a (ContinuousAlternatingMap.wedge (k := 1) (l := 1) b c)

/-- Wedge of two 1-forms on `W`. -/
noncomputable def w2 (a b : EndForm 1) : EndForm 2 :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 1) a b

/-- The product 3-form of the Taub–NUT model, `φ_prod^TN = λ¹²³ + Σᵢ λⁱ∧g_s²Wᵢ^TN` at `(n, z)`, with
`Wᵢ^TN = θ∧dxᵢ − V dx_{i+1}∧dx_{i+2}` (`AHEndModel.WTN`; `dx = dX/g_s`, `Xt = (x₂,−x₃,x₁)`): written with
`x`-differentials `sndForm (dx j z)`. -/
noncomputable def endPhiTN (P : Params) (n : E3) (z : C2) : EndForm 3 :=
  w3 (lamEnd P 0 n) (lamEnd P 1 n) (lamEnd P 2 n) +
    ∑ i : Fin 3, ContinuousAlternatingMap.wedge (k := 1) (l := 2) (lamEnd P i n)
      ((P.gs ^ 2) • (w2 (endTheta z) (sndForm (dx i z)) -
        endV z • w2 (sndForm (dx (i + 1) z)) (sndForm (dx (i + 2) z))))

/-! ### The coframe of the product-frame lemma and the model structure `φ_A` of the splitting -/

/-- The six one-forms `e^{a+1}` of the product-frame lemma, exactly, at the point `(n, z)` of `W` (`X = g_s Xt z`):
`e¹ = λ¹ − 2m̃X⁴dX⁵`, `e² = λ²`, `e³ = λ³`, `e⁴ = dX⁴`, `e⁵ = dX⁵`, `e⁶ = dX⁶ + 2m̃(X⁵λ² + X⁴λ³)`. -/
noncomputable def endE (P : Params) (a : Fin 6) (n : E3) (z : C2) : EndForm 1 :=
  match a with
  | 0 => lamEnd P 0 n - (2 * Scales.mt P * endX P z 0) • endDX P 1 z
  | 1 => lamEnd P 1 n
  | 2 => lamEnd P 2 n
  | 3 => endDX P 0 z
  | 4 => endDX P 1 z
  | 5 => endDX P 2 z + (2 * Scales.mt P * endX P z 1) • lamEnd P 1 n + (2 * Scales.mt P * endX P z 0) • lamEnd P 2 n

/-- `e^{abc}` of the coframe of the product-frame lemma. -/
noncomputable def endE3 (P : Params) (a b c : Fin 6) (n : E3) (z : C2) : EndForm 3 :=
  w3 (endE P a n z) (endE P b n z) (endE P c n z)

/-- `θ_lin = m̃(−5X⁶λ¹ + 3X⁴λ² − 3X⁵λ³)` (`X⁶ = X 2`, `X⁴ = X 0`, `X⁵ = X 1`). -/
noncomputable def endThetaLin (P : Params) (n : E3) (z : C2) : EndForm 1 :=
  Scales.mt P • ((-5 * endX P z 2) • lamEnd P 0 n + (3 * endX P z 0) • lamEnd P 1 n -
    (3 * endX P z 1) • lamEnd P 2 n)

/-- `θ_A = g_sθ_model + θ_lin` (the model connection, in the model gauge of the radial gauge lemma). -/
noncomputable def endThetaA (P : Params) (n : E3) (z : C2) : EndForm 1 :=
  P.gs • endTheta z + endThetaLin P n z

/-- `J₀ = −e¹⁶ − e²⁴ + e³⁵`. -/
noncomputable def endJ0 (P : Params) (n : E3) (z : C2) : EndForm 2 :=
  -w2 (endE P 0 n z) (endE P 5 n z) - w2 (endE P 1 n z) (endE P 3 n z) + w2 (endE P 2 n z) (endE P 4 n z)

/-- The model structure `φ_A = θ_A∧J₀ + e¹²³ + V(e¹⁴⁵ + e³⁴⁶ + e²⁵⁶)` on `W` (`V = Vfun z`). -/
noncomputable def endPhiA (P : Params) (n : E3) (z : C2) : EndForm 3 :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) (endThetaA P n z) (endJ0 P n z) +
    endE3 P 0 1 2 n z + endV z • (endE3 P 0 3 4 n z + endE3 P 2 3 5 n z + endE3 P 1 4 5 n z)

/-! ### The radial homotopy operator and the chart `z ↦ X` -/

/-- The product chart space `E3 × E3 ∋ (n, X)` of the product-frame lemma. -/
abbrev NX : Type := E3 × E3

/-- The dilation `m_s(n, X) = (n, sX)` as a linear map of `E3 × E3`. -/
noncomputable def mDil (s : ℝ) : NX →L[ℝ] NX :=
  (ContinuousLinearMap.id ℝ _).prodMap (s • ContinuousLinearMap.id ℝ _)

/-- **The radial homotopy operator** `K` of `N × ℝ³`,
`(Kω)(n,X) = ∫₀¹ m_s^*(ι_{X^a∂_a}ω) ds/s = ∫₀¹ (ι_{(0,X)}ω_{(n,sX)})∘dm_s ds`, for a `(k+1)`-form `om` on `E3 × E3`
given as a function of the point. It satisfies `ω − π^*ι₀^*ω = dKω + Kdω`. -/
noncomputable def endRadialK {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (q : NX) :
    NX [⋀^Fin k]→L[ℝ] ℝ :=
  ∫ s in (0 : ℝ)..1, ((om (q.1, s • q.2)).curryLeft (0, q.2)).compContinuousLinearMap (mDil s)

/-- The coordinate map `W → E3 × E3`, `(n, z) ↦ (n, X(z))` (the transverse coordinates of the product-frame lemma). -/
noncomputable def endXmap (P : Params) (q : W) : NX := (q.1, endX P q.2)

/-! ### Affine reference charts of `W` -/

/-- The affine reference chart of `W` at the centre `p₀` and dilation `δ` (in `z`): `(u, w) ↦ (p₀.1 · u, p₀.2 + δw)`,
with `p₀.1 · u` the left translation of `N` (`nMul`; so `λⁱ` read in this chart do not depend on `p₀.1`).
`PointRef` charts are `endAffine p₀ δ ∘ (E7 ≃ E3 × C2)`, composed with the rescaling `u = sΛ⁻¹v_n`, `δ = c s/(g_s|z₀|)`
(`|dz|² ≈ g_Y/(4|z|²)`, so an `s`-ball of `Y` is a `δ`-ball of `ℂ²`). -/
noncomputable def endAffine (p₀ : W) (δ : ℝ) (q : W) : W :=
  (nMul p₀.1 q.1, p₀.2 + δ • q.2)

end EndDefs
end Approx
end EinsteinSmallDiameter
