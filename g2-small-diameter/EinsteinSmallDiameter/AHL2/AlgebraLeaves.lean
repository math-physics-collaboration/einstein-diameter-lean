import EinsteinSmallDiameter.AHL2.GroupLeaves
import EinsteinSmallDiameter.AHL2.AlgebraLeavesAL1Aux1
import EinsteinSmallDiameter.AHL2.AlgebraLeavesAL2Aux1
import EinsteinSmallDiameter.AHL2.AlgebraAL34Aux1

/-!
# Lemmas AL: pointwise linear algebra (one tangent space at a time)

Each lemma is a statement about alternating maps at one point; the manifold
appears only through the tangent space `T_y Y` (an inner product space by the Riemannian bundle).
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHL2.AlgebraLeaves

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {G : AtiyahHitchinGeometry}

/-- **Lemma AL1 (the stabiliser kills two-forms).** A real alternating two-form on `ℂ²` invariant under
`T₁(v₁, v₂) = (v₁, −v₂)` and `T₂(v₁, v₂) = (v̄₁, v̄₂)` is zero. In the real basis `(1,0), (i,0), (0,1), (0,i)`
both are diagonal, `T₁ = diag(1, 1, −1, −1)`, `T₂ = diag(1, −1, 1, −1)`, and each of the six components
`ω(e_a, e_b)`, `a < b`, changes sign under `T₁` or under `T₂`. Route: evaluate `h1`, `h2` on pairs of basis
vectors, conclude `ω(e_a, e_b) = 0`, then `ω = 0` by bilinearity (expand `v = ∑ v_a e_a`; or
`ContinuousAlternatingMap.ext` plus `AlternatingMap` on a basis, cf. `Approx.PsiParts.alt_eq_of_basis_psi`).
With `T₁` only the solution space is two-dimensional (`e⁰¹, e²³` = span of `dt∧σ₃, σ₁∧σ₂`: the double-cover sanity check). -/
theorem alt_eq_zero_of_T1_T2 (φ : C2 [⋀^Fin 2]→L[ℝ] ℝ) (h1 : ∀ v w : C2, φ ![T1 v, T1 w] = φ ![v, w])
    (h2 : ∀ v w : C2, φ ![T2 v, T2 w] = φ ![v, w]) : φ = 0 :=
  AlgebraLeavesAL1Aux1.alt_eq_zero_of_T1_T2 φ h1 h2

/-- **Lemma AL2 (contractions, Cauchy–Schwarz).** For two-forms `β, γ` and vectors `X, W` at `y`:
`|⟨ι_X β, ι_W γ⟩| ≤ 2 |X| |W| |β| |γ|` (inner products of forms: `TauCeti.alternatingFormInner`).
Route: in an orthonormal basis `e` (`stdOrthonormalBasis`), `TauCeti.alternatingFormInner_eq_sum` gives
`⟨α, α'⟩ = ∑_b α(e_b) α'(e_b)` for one-forms and `⟨β, β⟩ = ∑_{a<b} β(e_a, e_b)²`; then
`|ι_X β|² = ∑_b (∑_a X_a β_ab)² ≤ |X|² ∑_{a,b} β_ab² = 2|X|²|β|²` and Cauchy–Schwarz
(`ContinuousAlternatingMap.abs_alternatingFormInner_le_sqrt_mul_sqrt`). The sharp constant is `1`. -/
theorem abs_inner_interior_le (X W : (y : G.Y) → TangentSpace 𝓘₄ y)
    (β γ : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2) (y : G.Y) :
    |TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 (TauCeti.RoughForm.interior X β y)
        (TauCeti.RoughForm.interior W γ y)| ≤
      2 * ‖X y‖ * ‖W y‖ * Real.sqrt (nsq β y) * Real.sqrt (nsq γ y) := by
  exact AlgebraLeavesAL2Aux1.abs_inner_interior_le X W β γ y

/-- **Lemma AL3 (the volume form under an isometry).** If `df_y` preserves inner products, the pulled-back
volume form at `y` is `± vol_y`. Route: `df_y` maps an orthonormal basis `e` to an orthonormal basis, so
`|vol(df e)| = 1` (`TauCeti.abs_riemannianVolumeForm_apply_orthonormal`, used in
`AHClassical/TransferE3Aux2.lean`), `vol_y(e) = ±1`; a top form on a four-dimensional space is determined
by its value on one basis (`Approx.PsiParts.alt_eq_of_basis_psi`, `Approx/CoreCorrectionPsi.lean`).
Test: classical (`det` of an orthogonal matrix is `±1`). -/
theorem mpullback_vol_eq_or (o : TauCeti.Manifold.Orientation 𝓘₄ G.Y (Fin 4)) (f : G.Y → G.Y)
    (y : G.Y) (hinner : ∀ v w : TangentSpace 𝓘₄ y,
      @inner ℝ (TangentSpace 𝓘₄ (f y)) _ (mfderiv 𝓘₄ 𝓘₄ f y v) (mfderiv 𝓘₄ 𝓘₄ f y w) =
        @inner ℝ (TangentSpace 𝓘₄ y) _ v w) :
    TauCeti.mpullback 𝓘₄ 𝓘₄ f (TauCeti.riemannianVolumeForm o) y = TauCeti.riemannianVolumeForm o y ∨
      TauCeti.mpullback 𝓘₄ 𝓘₄ f (TauCeti.riemannianVolumeForm o) y =
        -TauCeti.riemannianVolumeForm o y := by
  exact AlgebraAL34Aux1.mpullback_vol_eq_or' o f y hinner

/-- **Lemma AL4 (the Hodge star under an orientation-preserving isometry).** If `df_y` preserves inner
products and the volume form (`(f^* vol)_y = vol_y`), then `(f^* ⋆β)_y = ⋆(f^* β)_y` for two-forms.
Route: `df_y` is a linear isometric equivalence `D` (injective isometry between spaces of equal
dimension); `(f^* vol)_y = vol_y` says `Orientation.map D (o_y) = o_{f y}`
(`TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff`, or directly
`Orientation.volumeForm_map`); then `Orientation.formHodgeStar_compContinuousLinearMap` (Tau Ceti,
`Analysis/InnerProductSpace/HodgeStar/AlternatingForm.lean`) with `TauCeti.mpullback_apply`,
`TauCeti.RoughForm.hodgeStar_apply`. Alternative: the wedge characterization
`TauCeti.RoughForm.wedge_hodgeStar_apply` (`α ∧ ⋆β = ⟨α, β⟩ vol`) and invariance of `⟨·,·⟩` under `D`.
Pitfall: fibre types `TangentSpace 𝓘₄ y` vs `E4` (see "Known pitfalls"); evaluate on vectors.
Test: standard (Hodge star is `SO(n)`-equivariant; for an orientation-reversing isometry it changes
sign, which is why `hvol` is needed). -/
theorem mpullback_hodgeStar_apply (o : TauCeti.Manifold.Orientation 𝓘₄ G.Y (Fin 4)) (f : G.Y → G.Y)
    (y : G.Y) (hinner : ∀ v w : TangentSpace 𝓘₄ y,
      @inner ℝ (TangentSpace 𝓘₄ (f y)) _ (mfderiv 𝓘₄ 𝓘₄ f y v) (mfderiv 𝓘₄ 𝓘₄ f y w) =
        @inner ℝ (TangentSpace 𝓘₄ y) _ v w)
    (hvol : TauCeti.mpullback 𝓘₄ 𝓘₄ f (TauCeti.riemannianVolumeForm o) y =
      TauCeti.riemannianVolumeForm o y)
    (β : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2) :
    TauCeti.mpullback 𝓘₄ 𝓘₄ f (TauCeti.RoughForm.hodgeStar o (show 2 + 2 = 4 from rfl) β) y =
      TauCeti.RoughForm.hodgeStar o (show 2 + 2 = 4 from rfl) (TauCeti.mpullback 𝓘₄ 𝓘₄ f β) y := by
  exact AlgebraAL34Aux1.mpullback_hodgeStar_apply' o f y hinner hvol β

end EinsteinSmallDiameter.AHL2.AlgebraLeaves
