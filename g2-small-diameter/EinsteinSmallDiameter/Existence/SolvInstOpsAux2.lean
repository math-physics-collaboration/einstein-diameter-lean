import EinsteinSmallDiameter.Existence.SolvInstOps
import EinsteinSmallDiameter.Existence.SolvInstOpsAux
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bTh
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bD
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.Density.Integral
import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative

/-!
# Operators on Sobolev spaces: forms, vector fields, and the exterior derivative

Generic layer: `SolvInstOpsAux.lean`.

* `SmF D k`, `SmVF D`: smooth `k`-forms / vector fields as sets of sections of
  `FormBundle D k` / `TM` (model `CoordinateSpace 7`), and their link with `IsSmoothForm` /
  `SmoothVF`.
* `exists_clm_form`, `exists_clm_vec` (**proved** from the generic closed-graph lemma and the
  bridge lemmas): a weak form of order `r` gives bounded operators
  `HF D a s → HF D b s'` (resp. `HVF D s → HF D b s'`) for `s' + r ≤ s`, compatible with `smH`/`smV`.
* The exterior derivative has a weak form of order `1` (`isWeakOp_d`), from Stokes' theorem on the
  closed oriented manifold: the lemmas `exists_nu` (densities of top forms), `exists_theta`
  (the wedge-pairing identification `Λʲ ≅ (Λᵏ)* ⊗ |Λ|`, `j + k = 7`, with the integration by
  parts identity), `exists_dTranspose` (the transpose of `d` on the test bundles is a differential
  operator of order `1`).
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

section Forms

variable (D : SevenManifold)

/-- Smooth `k`-forms, as smooth sections of `FormBundle D k` (model `CoordinateSpace 7`). -/
noncomputable abbrev SmF (k : ℕ) : Set ((x : D.M) → FormBundle D k x) := SmoothSec 7 (FormFibre k) (FormBundle D k)

/-- Smooth vector fields, as smooth sections of `TM` (model `CoordinateSpace 7`). -/
noncomputable abbrev SmVF : Set ((x : D.M) → TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) :=
  SmoothSec 7 (CoordinateSpace 7) (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)

variable {D}

/-- **Lemma.** `IsSmoothForm` (model `E7`) is membership in `SmF` (model `CoordinateSpace 7`):
both are `ContMDiff` of `x ↦ ⟨x, w x⟩` (`TauCeti.isSmoothForm_def`), the models being
definitionally equal (`E7` is a `def` for `EuclideanSpace ℝ (Fin 7)`; cf. `isManifold7`). Try
`Iff.rfl`, else `exact`/`show` both directions. -/
theorem mem_SmF_iff {k : ℕ} (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k) :
    (show (x : D.M) → FormBundle D k x from fun x => w x) ∈ SmF D k ↔
      TauCeti.IsSmoothForm 𝓘₇ ∞ w := Iff.rfl

/-- **Lemma.** `SmoothVF` (model `E7`, tangent bundle) is membership in `SmVF`. Same proof as
`mem_SmF_iff` (`SmoothVF` is `ContMDiff` of `x ↦ ⟨x, V x⟩ : TangentBundle`). -/
theorem mem_SmVF_iff (V : (x : D.M) → TangentSpace 𝓘₇ x) :
    (show (x : D.M) → TangentSpace 𝓘(ℝ, CoordinateSpace 7) x from fun x => V x) ∈ SmVF D ↔
      SmoothVF D V := Iff.rfl

/-- **Lemma. Smooth vector fields are in every `Hˢ(TM)`.** Same statement and proof
as the bridge lemma `memSobolev_ofSection` (forms), for the partition `vecSCP D`. -/
theorem memSobolev_ofVF (V : (x : D.M) → TangentSpace 𝓘₇ x) (hV : SmoothVF D V) (s : ℝ) :
    (vecSCP D).MemSobolev s (distOfV D V) := by
  have hu : (fun x => V x : (x : D.M) → TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) ∈
      SmoothSec 7 (CoordinateSpace 7) (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) := hV
  exact (vecSCP D).memSobolev_iff_forall_isLocallySobolevAt.2 fun x =>
    ofSection_isLocallySobolevAt hu s x

/-- Closure of `SmF` under sums (`TauCeti.IsSmoothForm.add`, through `mem_SmF_iff`). -/
theorem smF_add {k : ℕ} : ∀ u ∈ SmF D k, ∀ v ∈ SmF D k, (fun x => u x + v x) ∈ SmF D k :=
  fun _ hu _ hv => ContMDiff.add_section hu hv

/-- **Lemma.** Closure of `SmF` under scalars (`ContMDiff.const_smul_section`, or
`TauCeti.IsSmoothForm.smul`). -/
theorem smF_smul {k : ℕ} (c : ℝ) : ∀ u ∈ SmF D k, (fun x => c • u x) ∈ SmF D k :=
  fun _ hu => hu.const_smul_section

/-- Smooth forms are locally integrable (generic lemma `SmoothSec.locallyIntegrable`). -/
theorem smF_locInt {k : ℕ} :
    ∀ u ∈ SmF D k, LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace 7) (FormFibre k) u :=
  fun _ hu => SmoothSec.locallyIntegrable hu

/-- **Proved from the generic layer and the bridge lemma `memSobolev_ofSection`.** A weak form of
order `r` between form bundles gives bounded operators on the Sobolev scale, compatible with
`smH`. -/
theorem exists_clm_form {a b : ℕ} {r : ℝ}
    {Op : TauCeti.RoughForm 𝓘₇ D.M ℝ a → TauCeti.RoughForm 𝓘₇ D.M ℝ b}
    (h : IsWeakOp 7 (FormFibre a) (FormFibre b) (SmF D a) (SmF D b) r Op) {s s' : ℝ}
    (hs : s' + r ≤ s) :
    ∃ T : HF D a s →L[ℝ] HF D b s', ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      T (smH D a s w) = smH D b s' (Op w) := by
  obtain ⟨T, hT⟩ := h.exists_clm (formSCP D a) (formSCP D b) hs
  refine ⟨T, fun w hw => ?_⟩
  have hw' := (mem_SmF_iff w).2 hw
  obtain ⟨hOw, -⟩ := (h.choose_spec.2.2 _ hw')
  have hOw' : TauCeti.IsSmoothForm 𝓘₇ ∞ (Op w) := (mem_SmF_iff (Op w)).1 hOw
  have h₁ := memSobolev_ofSection D w hw s
  have h₂ := memSobolev_ofSection D (Op w) hOw' s'
  unfold smH
  rw [dif_pos h₁, dif_pos h₂]
  exact hT _ hw' h₁ h₂

/-- **Proved from the generic layer and `memSobolev_ofVF`.** The same from vector fields. -/
theorem exists_clm_vec {b : ℕ} {r : ℝ}
    {Op : ((x : D.M) → TangentSpace 𝓘₇ x) → TauCeti.RoughForm 𝓘₇ D.M ℝ b}
    (h : IsWeakOp 7 (CoordinateSpace 7) (FormFibre b) (SmVF D) (SmF D b) r Op) {s s' : ℝ}
    (hs : s' + r ≤ s) :
    ∃ T : HVF D s →L[ℝ] HF D b s', ∀ V, SmoothVF D V →
      T (smV D s V) = smH D b s' (Op V) := by
  obtain ⟨T, hT⟩ := h.exists_clm (vecSCP D) (formSCP D b) hs
  refine ⟨T, fun V hV => ?_⟩
  have hV' := (mem_SmVF_iff V).2 hV
  obtain ⟨hOw, -⟩ := (h.choose_spec.2.2 _ hV')
  have hOw' : TauCeti.IsSmoothForm 𝓘₇ ∞ (Op V) := (mem_SmF_iff (Op V)).1 hOw
  have h₁ := memSobolev_ofVF V hV s
  have h₂ := memSobolev_ofSection D (Op V) hOw' s'
  unfold smH smV
  rw [dif_pos h₁, dif_pos h₂]
  exact hT _ hV' h₁ h₂

/-- A pointwise map between form bundles which maps smooth forms to smooth forms is a
smooth bundle map (generic `smoothHom_of_forall`, i.e. Tau Ceti's `contMDiff_hom_iff`). The hypothesis is
proved with the naturality criteria `csn_isSmoothForm_comp_natural` /
`isSmoothForm_comp_natural` (`ChartSystemAuxNat2`, `CoreHodgeNAuxA2`). -/
theorem smoothHom_form {a b : ℕ} (A : (x : D.M) → FormBundle D a x →L[ℝ] FormBundle D b x)
    (hA : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ a, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ b from fun x => A x (w x))) :
    SmoothHom 7 (FormFibre a) (FormFibre b) A :=
  smoothHom_of_forall A fun u hu => (mem_SmF_iff (fun x => A x (u x))).2 (hA u ((mem_SmF_iff u).1 hu))

/-- The same from `TM` to a form bundle. -/
theorem smoothHom_vec {b : ℕ}
    (A : (x : D.M) → TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] FormBundle D b x)
    (hA : ∀ V : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D V →
      TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ b from fun x => A x (V x))) :
    SmoothHom 7 (CoordinateSpace 7) (FormFibre b) A :=
  smoothHom_of_forall A fun u hu => (mem_SmF_iff (fun x => A x (u x))).2 (hA u ((mem_SmVF_iff u).1 hu))

end Forms

/-! ### The exterior derivative (Stokes) -/

section ExtDeriv

variable {D : SevenManifold} (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

include o

/-- **Lemma. Densities of top forms.** On the oriented `D.M` there is a smooth bundle
isomorphism `ν : Λ⁷ → |Λ|` whose integral is the oriented integral of top forms.
TRUE: `ν x γ = (γ.toAlternatingMap).toDensity (o.orientationAt x)` (pointwise
`TauCeti.RoughForm.toDensity`), linear in `γ` for fixed orientation (`RoughForm.toDensity_add`,
`toDensity_smul`), bijective (a nonzero top form has nonzero density, `toDensity_injective`,
both lines have dimension one), and `integralTopForm_eq_integralDensity` gives the integral.
Proof plan: (1) define `ν`; the degree `Module.finrank ℝ (CoordinateSpace 7)` of
`DensityBundle 𝓘(ℝ, CoordinateSpace 7)` is `7` only propositionally (`finrank_euclideanSpace_fin`):
transport with `Density` lemmas or `cast`; the orientation is in the model `E7`
(definitionally `CoordinateSpace 7`). (2) smoothness: `smoothHom_of_forall` and
`TauCeti.Density.contMDiff_section_iff` (value on the inverse local frames = `±γ` on that frame,
the sign locally constant by continuity of `o`, `Manifold.Orientation` API). (3) integral:
`TauCeti.integralTopForm_eq_integralDensity`. Split (2) off if long. -/
theorem exists_nu :
    ∃ ν : (x : D.M) → FormBundle D 7 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x,
      SmoothHom 7 (FormFibre 7) ℝ ν ∧ (∀ x, Function.Bijective (ν x)) ∧
      ∀ γ : TauCeti.RoughForm 𝓘₇ D.M ℝ 7, TauCeti.IsSmoothForm 𝓘₇ ∞ γ →
        TauCeti.integralDensity (fun x => ν x (γ x)) = TauCeti.integralTopForm o γ :=
  exists_nu_pf o

/-- **Lemma. The wedge pairing as an
identification of forms with tests.** For `a + b = 7` there are smooth bundle isomorphisms
`θ a b : Λᵃ → (Λᵇ)* ⊗ |Λ| = TestBundle D b`, with the integration by parts identity for `d`:
for `j + k = 6`, smooth `w ∈ Ωᵏ`, `β ∈ Ωʲ`,
`∫ θ(β)(dw) = (-1)^(k+1) ∫ θ(dβ)(w)`.
TRUE with `θ a b h x β = ν x ∘ (w ↦ w ∧ β)` (`ν` of `exists_nu`; the wedge
`ContinuousAlternatingMap.wedge` of degree `b + a`, cast to `7` along `h`):
* smooth: `smoothHom_of_forall` twice; `x ↦ ν x (w x ∧ β x)` smooth by `SmoothHom.apply_mem`
  and `TauCeti.IsSmoothForm.wedge`;
* bijective: `w ∧ β = 0` for all `w` forces `β = 0` (nondegenerate wedge pairing; with a basis,
  `β = Σ β_I e^I`, pair with `e^{I^c}`), dimensions `C(7,a) = C(7,b)`;
* identity: `d(w ∧ β) = dw ∧ β + (-1)^k w ∧ dβ` (Tau Ceti `Wedge/Leibniz.lean`),
  `∫_o d(w ∧ β) = 0` (`TauCeti.integralTopForm_mextDeriv_eq_zero`, `D.M` compact boundaryless),
  linearity `TauCeti.integralTopForm_add_of_compactSpace`, and `exists_nu` to pass to densities.
The sign: `∫ν(dw∧β) = -(-1)^k ∫ν(w∧dβ)`. -/
theorem exists_theta :
    ∃ θ : (a b : ℕ) → a + b = 7 → (x : D.M) → FormBundle D a x →L[ℝ] TestBundle D b x,
      (∀ a b h, SmoothHom (V₁ := FormBundle D a) (V₂ := TestBundle D b) 7 (FormFibre a)
        (FormFibre b →L[ℝ] ℝ) (θ a b h)) ∧
      (∀ a b h x, Function.Bijective (θ a b h x)) ∧
      ∀ (j k : ℕ) (h : j + k = 6) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
        (β : TauCeti.RoughForm 𝓘₇ D.M ℝ j), TauCeti.IsSmoothForm 𝓘₇ ∞ w →
        TauCeti.IsSmoothForm 𝓘₇ ∞ β →
        TauCeti.integralDensity (fun x => θ j (k + 1) (by omega) x (β x) (TauCeti.mextDeriv w x)) =
          (-1 : ℝ) ^ (k + 1) *
            TauCeti.integralDensity (fun x => θ (j + 1) k (by omega) x (TauCeti.mextDeriv β x) (w x)) :=
  exists_theta_pf o

/-- **Lemma. The transpose of `d` on the test bundles.** For `k ≤ 6` there is a
differential operator `P` of order `≤ 1` from the tests of `Λᵏ⁺¹` to those of `Λᵏ` whose transpose
extends `d` from smooth forms: `ofSection (dw) = ofSection w ∘ P`.
Proof plan (from `exists_theta`, `j = 6 - k`): with `θ₁ = θ j (k+1)`, `θ₀ = θ (j+1) k`,
`P ψ = (-1)^(k+1) θ₀ (d (θ₁⁻¹ ψ))`, i.e.
`P = (-1)^(k+1) • ptSec θ₀ ∘ₗ dSec ∘ₗ ptSec θ₁⁻¹`, where
* `ptSec A` is the action of a smooth bundle map on smooth sections (smoothness:
  `ContMDiff.clm_bundle_apply`; a differential operator of order `0`,
  `TauCeti.mem_differentialOperators_zero_iff`); `θ₁⁻¹` is smooth by
  `ContMDiff.clm_bundle_equiv_symm` (Tau Ceti `VectorBundle/Hom/Basic.lean`) from `exists_theta`;
* `dSec` is `TauCeti.mextDerivSection` (order `1`: `mextDerivSection_mem_differentialOperators_one`),
  read on `FormBundle D j` (its fibres use `Trivial D.M ℝ x` for `ℝ`: identify by `rfl`/`show`, or
  conjugate by the identity bundle map, which is `ptSec` of `ContinuousLinearMap.id`);
* order: `TauCeti.comp_mem_differentialOperators` (`0 + 1 + 0`);
* the identity: `ContinuousLinearMap.ext` on tests `ψ = θ₁ β` (every test is of this form,
  `θ₁` bijective), `TauCeti.BundleDistribution.ofSection_apply`, `localOperatorDualCLM_apply`,
  and the integration by parts identity of `exists_theta`. -/
theorem exists_dTranspose {k : ℕ} (hk : k ≤ 6) :
    ∃ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (k + 1) →L[ℝ] ℝ, TestBundle D (k + 1)⟯ →ₗ[ℝ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre k →L[ℝ] ℝ, TestBundle D k⟯,
      ∃ hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (k + 1) →L[ℝ] ℝ, TestBundle D (k + 1)⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre k →L[ℝ] ℝ, TestBundle D k⟯ 1,
      ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
        distOf D (TauCeti.mextDeriv w) =
          TauCeti.BundleTest.localOperatorDualCLM P
            (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) (distOf D w) := by
  obtain ⟨θ, hθs, hθb, hθi⟩ := exists_theta o
  exact dTranspose_of_theta hk θ hθs hθb hθi

omit o in
/-- **Lemma.** `d` maps smooth forms to smooth forms (`TauCeti.isSmoothForm_mextDeriv`,
`Regularity.lean`; `D.M` is a smooth manifold). -/
theorem isSmoothForm_mextDeriv' {k : ℕ} {w : TauCeti.RoughForm 𝓘₇ D.M ℝ k}
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv w) :=
  TauCeti.isSmoothForm_mextDeriv hw (by simp)

/-- **The exterior derivative has a weak form of order `1`.** -/
theorem isWeakOp_d {k : ℕ} (hk : k ≤ 6) :
    IsWeakOp 7 (FormFibre k) (FormFibre (k + 1)) (SmF D k) (SmF D (k + 1)) (1 : ℕ)
      (fun w => TauCeti.mextDeriv w) := by
  obtain ⟨P, hP, hrep⟩ := exists_dTranspose o hk
  refine IsWeakOp.of_differentialOperator hP fun w hw => ?_
  have hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ k from w) :=
    (mem_SmF_iff _).1 hw
  exact ⟨(mem_SmF_iff _).2 (isSmoothForm_mextDeriv' hw'), hrep _ hw'⟩

end ExtDeriv

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
