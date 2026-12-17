import EinsteinSmallDiameter.Existence.CoreStep1
import EinsteinSmallDiameter.Existence.CoreCodiff
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxA3
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxA2
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxA
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB1
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB2
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB5
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB6
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB7
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB8
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxA4
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxA5

/-!
# Hodge calculus on `N = ℝ³ × Y` in components (shared infrastructure of the core Liouville propositions for three-forms and for gauge pairs)

Definitions: `starN` (the Hodge star of `g_{φ_N}`, pointwise `starφ`), `codiffN` (`d* = (-1)^{k+1} ∗d∗` on
`(k+1)`-forms, dimension 7; `codiffN1 … codiffN4` for degrees 1 to 4), `laplacianN`
(`Δ = d*d + dd*`; `laplacianN0 … laplacianN3`), `xD` (the `xᵢ`-derivative as a form), `sliceS` (the
slice `{x} × Y` of a smooth form, as a smooth form on `Y`).

The two key facts:
* `contractX_laplacianN*`: `ι_{Xᵢ}Δ = Δι_{Xᵢ}` (the coordinate fields `Xᵢ` are parallel);
* `slice_laplacianN*`: the restriction of `Δ_Nζ` to `{x} × Y` is `-Σⱼ∂ⱼ²(ζ|_Y) + Δ^H_Y(ζ|_Y)`.
With them every component of a Hodge-harmonic form on `N` is a product-harmonic function or a
product-Hodge-harmonic family of forms on `Y`; the proved lemmas `harmonic0_eq_zero`,
`harmonic1_slice_eq_zero` then kill scalar and 1-form components with decay
(`prodHarmonic_eq_zero`, `CoreVector.prodHodgeHarmonic1_eq_zero`).

Conventions (Lean): `contractX i ζ = ζ(Xᵢ, …)`, `contractX 2 (contractX 1 (contractX 0 ζ)) =
ζ(X₀, X₁, X₂, …)`; Tau Ceti's Hodge star `x ∧ y = ⟪⋆x, y⟫ vol`; `vol_{φ_N} = dx¹²³ ∧ vol_Y`.
-/

open scoped ContDiff Manifold Topology
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreHodgeN

open Construction CoreProduct

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- `n = 7` gives `n = dim ℝ⁷` (for the degree bookkeeping of `starφ`). -/
theorem fr7 {n : ℕ} (h : n = 7) : n = Module.finrank ℝ E7 := by
  rw [G2.finrank_E7.out]; exact h

variable (Y : CoreY)

/-! ### Definitions -/

/-- The Hodge star `∗_N` of `g_{φ_N}` on rough forms (pointwise `starφ`). -/
noncomputable def starN {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7)
    (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ l :=
  fun q => starφ (phiN Y q) hkl (atPoint ζ q)

/-- The codifferential `d* = (-1)^{k+1} ∗d∗` of `(k+1)`-forms on `N` (dimension 7; this is
Tau Ceti's sign `(-1)^{m(k+2)+1}` for `m = 7`; `codiff1`, `codiff3` are the cases `k = 0, 2`). -/
noncomputable def codiffN {k l : ℕ} (h1 : k + 1 + l = Module.finrank ℝ E7)
    (h2 : l + 1 + k = Module.finrank ℝ E7) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)) :
    TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k :=
  fun q => ((-1 : ℝ) ^ (k + 1)) • starφ (phiN Y q) h2 (atPoint (TauCeti.mextDeriv (starN Y h1 ζ)) q)

/-- `d*` on 1-forms. -/
noncomputable abbrev codiffN1 (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 0 :=
  codiffN Y (k := 0) (l := 6) (fr7 rfl) (fr7 rfl) ζ
/-- `d*` on 2-forms. -/
noncomputable abbrev codiffN2 (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1 :=
  codiffN Y (k := 1) (l := 5) (fr7 rfl) (fr7 rfl) ζ
/-- `d*` on 3-forms. -/
noncomputable abbrev codiffN3 (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2 :=
  codiffN Y (k := 2) (l := 4) (fr7 rfl) (fr7 rfl) ζ
/-- `d*` on 4-forms. -/
noncomputable abbrev codiffN4 (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3 :=
  codiffN Y (k := 3) (l := 3) (fr7 rfl) (fr7 rfl) ζ

/-- The Hodge Laplacian `Δ = d*d` of functions (0-forms) on `N`. -/
noncomputable def laplacianN0 (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 0) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 0 :=
  codiffN1 Y (TauCeti.mextDeriv ζ)
/-- The Hodge Laplacian `Δ = d*d + dd*` of 1-forms on `N`. -/
noncomputable def laplacianN1 (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1 :=
  codiffN2 Y (TauCeti.mextDeriv ζ) + TauCeti.mextDeriv (codiffN1 Y ζ)
/-- The Hodge Laplacian `Δ = d*d + dd*` of 2-forms on `N`. -/
noncomputable def laplacianN2 (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2 :=
  codiffN3 Y (TauCeti.mextDeriv ζ) + TauCeti.mextDeriv (codiffN2 Y ζ)
/-- The Hodge Laplacian `Δ = d*d + dd*` of 3-forms on `N`. -/
noncomputable def laplacianN3 (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3 :=
  codiffN4 Y (TauCeti.mextDeriv ζ) + TauCeti.mextDeriv (codiffN3 Y ζ)

/-- The `xᵢ`-derivative `∂ᵢζ` of a form on `N`, as a rough form (`CoreProduct.xDeriv`). -/
noncomputable def xD {k : ℕ} (i : Fin 3) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) :
    TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k :=
  fun q => xDeriv Y i ζ q

/-- The slice `ζ|_{{x} × Y}` of a smooth form, as a smooth form on `Y` (pull-back by `incl`). -/
noncomputable def sliceS {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (x : E3) : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ k :=
  TauCeti.SmoothForm.mpullback (incl Y x) (contMDiff_incl_aux Y x) ⟨ζ, hζ.mem_smoothBundleForms⟩

/-- The smooth slice is the slice. -/
theorem sliceS_val {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k} (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ)
    (x : E3) : (sliceS Y hζ x).val = sliceY Y ζ x := by
  rw [sliceY_eq_mpullback]; rfl

/-! ### Elementary facts -/

/-- **Lemma N0.** `codiffN1` is `codiff1` of `CoreMultiplierDefs` (definitional up to
`(-1)^(0+1) • X = -X`; `unfold codiffN1 codiffN codiff1 starN`, then
`ContinuousAlternatingMap.smul_apply`, `pow_one`, `neg_one_mul`; the `starφ` arguments agree by proof
irrelevance. Avoid `show` (it produced ill-typed goals) and `exact` against a generic helper (max
recursion depth). -/
theorem codiffN1_apply (α : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1) (q : (E3 × Y.ah.Y)) :
    codiffN1 Y α q ![] = codiff1 (phiN Y) α q := by
  have e : codiffN1 Y α q = ((-1 : ℝ) ^ (0 + 1)) • starφ (atPoint (phiN Y) q) (fr7 rfl)
      (atPoint (TauCeti.mextDeriv (starN Y (fr7 rfl) α)) q) := rfl
  have e2 : codiff1 (phiN Y) α q = -(starφ (atPoint (phiN Y) q) (fr7 rfl)
      (atPoint (TauCeti.mextDeriv (starN Y (fr7 rfl) α)) q) ![]) := by
    unfold codiff1 starN
    congr 3
  have e3 : ∀ P : Alt 0, ((-1 : ℝ) ^ (0 + 1)) • P = -P := by
    intro P; ext v; simp
  rw [e, e3, e2]
  rfl

/-- `Δ_N f = -prodLaplacian f` for smooth functions (from `CoreStep1.codiff1_d_eq_neg_prodLaplacian`). -/
theorem laplacianN0_ofFunction {f : (E3 × Y.ah.Y) → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f) (x : E3) (y : Y.ah.Y) :
    laplacianN0 Y (TauCeti.RoughForm.ofFunction 𝓘₇ f) (x, y) ![] =
      -prodLaplacian Y (fun x y => f (x, y)) x y := by
  rw [laplacianN0, codiffN1_apply]
  exact CoreStep1.codiff1_d_eq_neg_prodLaplacian Y hf x y

/-- `xᵢ`-derivative from Cartan's formula (`CoreProduct.contractX_mextDeriv`). -/
theorem xD_eq_cartan {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) :
    xD Y i ζ = contractX Y i (TauCeti.mextDeriv ζ) + TauCeti.mextDeriv (contractX Y i ζ) := by
  funext q
  have h := contractX_mextDeriv Y hζ i q
  show xDeriv Y i ζ q = atPoint (contractX Y i (TauCeti.mextDeriv ζ)) q +
    atPoint (TauCeti.mextDeriv (contractX Y i ζ)) q
  rw [h]; abel

/-! ### Lemmas: smoothness -/

/-- **Lemma N1.** `w ↦ ∗_w β` is smooth on positive 3-forms.
Proof: as `ThetaSmooth.contDiffOn_Theta`: near a positive `w₀` use the smooth local frame of
`ThetaSmooth.exists_local_frame` (`w = A(w)^*φ₀`, `A` smooth); `starφ w β = A(w)^*(∗₀ (A(w)⁻¹)^*β)`
by frame independence (`starφ` does not depend on the frame: two frames differ by an element of
the stabiliser of `φ₀`, which has determinant 1, `G2Frame.det_eq_one`, and is orthogonal, so it
commutes with `o7.formHodgeStar`); `ContDiff` of `pullAlt` (`ThetaSmooth.contDiff_pullAlt`) and of
inversion. -/
theorem contDiffOn_starφ {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    ContDiffOn ℝ ∞ (fun w => starφ w hkl β) {w : Alt 3 | IsPositive w} := by
  exact chna_contDiffOn_starφ hkl β

/-- **Lemma N2.** Naturality of `starφ`: for positive `w` and any linear automorphism `B`,
`∗_{B^*w}(B^*β) = B^*(∗_w β)` (the orientation of `g_w` is induced by `w`, so no determinant sign).
Proof: `frame (B^*w) = g ∘ frame w ∘ B` with `g` in the stabiliser of `φ₀`
(`frame_spec`, `pullAlt_phi0_trans_symm` of `G2Frame.lean`), `g ∈ SO(7)` commutes with `∗₀`. -/
theorem starφ_pullAlt {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) {w : Alt 3} (hw : IsPositive w)
    (B : E7 ≃L[ℝ] E7) (β : Alt k) :
    starφ (pullAlt (B : E7 →L[ℝ] E7) w) hkl (pullAlt (B : E7 →L[ℝ] E7) β) =
      pullAlt (B : E7 →L[ℝ] E7) (starφ w hkl β) := by
  exact csn_starφ_pullAlt hw B hkl β

/-- **Lemma N3.** `∗_N` preserves smoothness. Proof: in the chart at `q₀`, the reading of
`starN ζ` at `z` is `starφ (φ̃ z) (ζ̃ z)` where `φ̃`, `ζ̃` are the chart readings
(`RoughForm.inChartAt_apply` and `starφ_pullAlt` with `B = mfderiv` of the inverse chart, invertible
on the chart target); `φ̃` is smooth (`CoreStep1.phiN_smooth`) with positive values
(`phiN_positive` + `isPositive_pullAlt`-type invariance), so `contDiffOn_starφ` (joint smoothness in
`(w, β)` from linearity in `β`: expand `β` in a basis of `Alt k`) gives smoothness of the reading
(`IsSmoothForm.of_contDiffWithinAt_inChartAt_self`). -/
theorem starN_smooth {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7)
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k} (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (starN Y hkl ζ) := by
  have hUo : IsOpen {p : Alt 3 × Alt k | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact chna_isSmoothForm_comp_natural (fun w η => starφ w hkl η) _ hUo
    ((chna_contDiffOn_starφ_pair hkl).mono (fun p hp => ⟨hp, trivial⟩))
    (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => csn_starφ_pullAlt hp B hkl p.2) (phiN Y) ζ (CoreStep1.phiN_smooth Y) hζ
    (fun x => phiN_positive Y x)

/-- **Lemma N4.** `d` preserves smoothness (`mextDerivₗ` of the smooth form
`⟨ζ, hζ.mem_smoothBundleForms⟩`, whose value is `mextDeriv ζ`). -/
theorem mextDeriv_smooth {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv ζ) := by
  exact TauCeti.isSmoothForm_mextDeriv hζ (by simp)

/-- **Lemma N5.** Contraction with `Xᵢ` preserves smoothness. Proof: in the chart at `q₀`
the inverse-chart derivative fixes `Xᵢ` (`CoreProduct.mfderiv_chartSymm_X`), so the reading of
`contractX i ζ` is `z ↦ (ζ̃ z).curryLeft Xᵢ`, a continuous linear image of the smooth reading `ζ̃`
(`IsSmoothForm.of_contDiffWithinAt_inChartAt_self`). -/
theorem contractX_smooth {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (contractX Y i ζ) := by
  exact CoreHodgeNAuxA4.chna_contractX_smooth Y hζ i

/-- `∂ᵢ` preserves smoothness (from `xD_eq_cartan`, `contractX_smooth`, `mextDeriv_smooth`). -/
theorem xD_smooth {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (xD Y i ζ) := by
  rw [xD_eq_cartan Y hζ i]
  exact (contractX_smooth Y (mextDeriv_smooth Y hζ) i).add
    (mextDeriv_smooth Y (contractX_smooth Y hζ i))

/-! ### Lemmas: commutation with `∂ᵢ` and with `ι_{Xᵢ}` -/

/-- **Lemma N6.** `φ_N` does not depend on `x`: `φ_N(x', y) = φ_N(x, y)` as elements
of `Alt 3` (the chart at `(x, y)` depends only on `y`). Proof: `phiN` unfolds to wedges of `dxN`,
`WN`; `CoreModelForm.dxN_apply`, `WN_apply` give values independent of `x`. -/
theorem phiN_indep_x (x x' : E3) (y : Y.ah.Y) : phiN Y (x', y) = phiN Y (x, y) := by
  unfold phiN
  simp only [CoreHodgeNAuxA.chna_dx_indep Y x x' y, CoreHodgeNAuxA.chna_W_indep Y x x' y]
  rfl

/-- **Lemma N7.** `∂ᵢ` commutes with `∗_N` (by `phiN_indep_x`, `starN` is the same
continuous linear map along the line `t ↦ (x + t eᵢ, y)`; `deriv` of a CLM composed with a
differentiable curve: differentiability of `t ↦ ζ(x + t eᵢ, y)` from smoothness, as in the proof of
`CoreProduct.contractX_mextDeriv` (`hline`)). -/
theorem xD_starN {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7)
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k} (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) :
    xD Y i (starN Y hkl ζ) = starN Y hkl (xD Y i ζ) := by
  funext q
  refine CoreHodgeNAuxA4.chna_xDeriv_clm Y (chna_starCLM (phiN Y q) hkl) hζ i q (fun t => ?_)
  show starφ (phiN Y (q.1 + t • EuclideanSpace.single i 1, q.2)) hkl _ = starφ (phiN Y q) hkl _
  rw [phiN_indep_x Y q.1 (q.1 + t • EuclideanSpace.single i 1) q.2]

/-- **Lemma N8.** `∂ᵢ` commutes with `ι_{Xⱼ}` (pointwise CLM `curryLeft`, same argument). -/
theorem xD_contractX {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i j : Fin 3) :
    xD Y i (contractX Y j ζ) = contractX Y j (xD Y i ζ) := by
  funext q
  exact CoreHodgeNAuxA4.chna_xDeriv_clm Y (CoreHodgeNAuxA4.chna_curryCLM (Xv j)) hζ i q (fun t => rfl)

/-- **Lemma N9.** `∂ᵢ` commutes with `d`: `∂ᵢ(dζ) = d(∂ᵢζ)`. Proof: `xD_eq_cartan` for `ζ` and
for `dζ`; `d∘d = 0` (`TauCeti.mextDeriv_mextDeriv`, needs `C²`); additivity of `d` on smooth forms
(`TauCeti.IsSmoothForm.mextDeriv_add`). -/
theorem xD_mextDeriv {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) :
    xD Y i (TauCeti.mextDeriv ζ) = TauCeti.mextDeriv (xD Y i ζ) := by
  exact CoreHodgeNAuxA5.chna_xDeriv_mextDeriv_any Y (k + 1) hζ i

/-- **Lemma N10.** `∂ᵢ` commutes with `d*` (from `xD_starN`, `xD_mextDeriv`, `starN_smooth`;
the scalar `(-1)^{k+1}` and `starφ (phiN Y q)` are `x`-independent: `xD_starN` again). -/
theorem xD_codiffN {k l : ℕ} (h1 : k + 1 + l = Module.finrank ℝ E7)
    (h2 : l + 1 + k = Module.finrank ℝ E7) {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) :
    xD Y i (codiffN Y h1 h2 ζ) = codiffN Y h1 h2 (xD Y i ζ) := by
  have hs := starN_smooth Y h1 hζ
  have hη := TauCeti.isSmoothForm_mextDeriv (n := ∞) hs (by simp)
  have hcomm : xD Y i (TauCeti.mextDeriv (starN Y h1 ζ)) = TauCeti.mextDeriv (starN Y h1 (xD Y i ζ)) := by
    rw [← xD_starN Y h1 hζ i]
    exact CoreHodgeNAuxA5.chna_xDeriv_mextDeriv_any Y l hs i
  funext q
  change xDeriv Y i (codiffN Y h1 h2 ζ) q = atPoint (codiffN Y h1 h2 (xD Y i ζ)) q
  have := CoreHodgeNAuxA4.chna_xDeriv_clm Y (ξ := codiffN Y h1 h2 ζ)
    (((-1 : ℝ) ^ (k + 1)) • chna_starCLM (phiN Y q) h2) hη i q (fun t => by
    show ((-1 : ℝ) ^ (k + 1)) • starφ (phiN Y (q.1 + t • EuclideanSpace.single i 1, q.2)) h2 _ = _
    rw [phiN_indep_x Y q.1 (q.1 + t • EuclideanSpace.single i 1) q.2]
    rfl)
  refine this.trans ?_
  have hc := congrFun hcomm q
  show ((-1 : ℝ) ^ (k + 1)) • starφ (phiN Y q) h2 (xDeriv Y i (TauCeti.mextDeriv (starN Y h1 ζ)) q) = _
  have : xDeriv Y i (TauCeti.mextDeriv (starN Y h1 ζ)) q = atPoint (TauCeti.mextDeriv (starN Y h1 (xD Y i ζ))) q := hc
  rw [this]
  rfl

/-- **Lemma N11.** `ι_{Xᵢ}d* = -d*ι_{Xᵢ}` (the field `Xᵢ` is parallel).
Proof: pointwise `∗(ι_Xω) = ± dxⁱ ∧ ∗ω` (Tau Ceti
`curryLeftFlipL_eq_smul_formHodgeStar_wedgeCovector_formHodgeStar` transported by `starφ_phiN`;
`Xᵢ` is a unit vector `g_{φ_N}`-orthogonal to `Y` with dual `dxⁱ = dxN Y i`); `d(dxⁱ ∧ θ) =
-dxⁱ ∧ dθ` (Leibniz `TauCeti.mextDeriv_wedge`, `d dxⁱ = 0`); then the same pointwise identity
backwards; collect the signs `(-1)^{k+1}`, `(-1)^{k+2}` of the two `codiffN`. -/
theorem contractX_codiffN {k l : ℕ} (h1 : k + 1 + 1 + l = Module.finrank ℝ E7)
    (h2 : l + 1 + (k + 1) = Module.finrank ℝ E7) (h1' : k + 1 + (l + 1) = Module.finrank ℝ E7)
    (h2' : l + 1 + 1 + k = Module.finrank ℝ E7) {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1 + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) :
    contractX Y i (codiffN Y h1 h2 ζ) = -codiffN Y h1' h2' (contractX Y i ζ) := by
  funext q
  exact CoreHodgeNAuxB.cc_pt Y i h1 h2 h1' h2' ζ (starN Y h1 ζ) (fun p => rfl)
    (starN_smooth Y h1 hζ) (starN Y h1' (contractX Y i ζ)) (fun p => rfl) q

/-! ### Lemmas: slices -/

/-- **Lemma N12.** Slices are smooth in `x`, and their `x`-derivatives are the slices of
`∂ᵢζ`. Proof: `t ↦ ζ(x + t eᵢ, y)` is the chart reading of `ζ` along a line (as `hline` in the proof
of `CoreProduct.contractX_mextDeriv`); in the chart at `(x, y)` the map `x' ↦ ζ(x', y)` is the
smooth reading `ζ̃` composed with the affine map `x' ↦ e37 (x', chartAt y y)` on a neighbourhood
(the chart target contains all `x'`: `mem_extChartAt_target_cp`); evaluation at `incYL w` is a CLM. -/
theorem slice_contDiff_xD {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (y : Y.ah.Y) (w : Fin k → TangentSpace 𝓘₄ y) :
    ContDiff ℝ ∞ (fun x' => sliceY Y ζ x' y w) ∧
      ∀ x i, fderiv ℝ (fun x' => sliceY Y ζ x' y w) x (EuclideanSpace.single i 1) =
        sliceY Y (xD Y i ζ) x y w := by
  exact CoreHodgeNAuxB.slice_contDiff_xD_aux Y hζ y w

/-- **Lemma N13a (pointwise star algebra).** The `(X₀X₁X₂)`-component of `∗_Nζ` is
`(-1)^q ∗_Y` of the pure-`Y` part of the `q`-form `ζ`. Proof: `CoreFrame.starφ_phiN` (star = standard star transported by the adapted
map `Ξ_p`), the adapted basis `CoreFrame.adaptedBasis` (negatively oriented for `Y.ah.orientation`:
`vol_Y = -f⁰¹²³`, since `Wᵢ ∧ Wᵢ = 2 vol_Y` and `W₀ = f⁰¹ - f²³`), `Orientation.formHodgeStar` on
basis forms (shuffle sign), finite check of the signs. -/
theorem slice_starN_top {q l : ℕ} (hkl : q + (l + 1 + 1 + 1) = Module.finrank ℝ E7)
    (hY : q + l = 4) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ q) (x : E3) :
    sliceY Y (contractX Y 2 (contractX Y 1 (contractX Y 0 (starN Y hkl ζ)))) x =
      ((-1 : ℝ) ^ q) • TauCeti.RoughForm.hodgeStar Y.ah.orientation hY (sliceY Y ζ x) := by
  exact CoreHodgeNAuxB.top_form Y hkl hY ζ x

/-- **Lemma N13b (pointwise star algebra).** For `(i, i+1, i+2)` cyclic, the
`(X_{i+1}X_{i+2})`-component of `∗_Nζ` is `∗_Y` of `(ι_{Xᵢ}ζ)|_Y` (sign `+1` in all degrees).
Proof: as `slice_starN_top`. -/
theorem slice_starN_pair {q l : ℕ} (hkl : q + 1 + (l + 1 + 1) = Module.finrank ℝ E7)
    (hY : q + l = 4) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (q + 1)) (i : Fin 3) (x : E3) :
    sliceY Y (contractX Y (i + 2) (contractX Y (i + 1) (starN Y hkl ζ))) x =
      TauCeti.RoughForm.hodgeStar Y.ah.orientation hY (sliceY Y (contractX Y i ζ) x) := by
  exact CoreHodgeNAuxB.pair_form Y hkl hY ζ i x

/-- **Lemma N13c (pointwise star algebra).** The pure-`Y` part of `∗_Nω` is `∗_Y` of the
`(X₀X₁X₂)`-component of `ω` (sign `+1`).
Proof: as `slice_starN_top`. -/
theorem slice_starN_bot {q l : ℕ} (hkl : q + 1 + 1 + 1 + l = Module.finrank ℝ E7)
    (hY : q + l = 4) (θ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (q + 1 + 1 + 1)) (x : E3) :
    sliceY Y (starN Y hkl θ) x =
      TauCeti.RoughForm.hodgeStar Y.ah.orientation hY
        (sliceY Y (contractX Y 2 (contractX Y 1 (contractX Y 0 θ))) x) := by
  funext y
  ext u
  rw [CoreHodgeNAuxB.hodgeStar_Y_eval]
  have e1 : sliceY Y (starN Y hkl θ) x y u =
      starφ (phiN Y (x, y)) hkl (atPoint θ (x, y)) (fun i => incYL (u i)) := rfl
  rw [e1, CoreHodgeNAuxB.bot_pt Y (x, y) hkl hY]
  rfl

theorem contractX_sub_aux {k : ℕ} (i : Fin 3) (a b : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)) :
    contractX Y i (a - b) = contractX Y i a - contractX Y i b := by
  funext q; ext v; rfl

theorem sliceY_sub_aux {k : ℕ} (a b : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) (x : E3) :
    sliceY Y (a - b) x = sliceY Y a x - sliceY Y b x := by
  funext y; ext v; rfl

theorem sliceY_add_aux {k : ℕ} (a b : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) (x : E3) :
    sliceY Y (a + b) x = sliceY Y a x + sliceY Y b x := by
  funext y; ext v; rfl

theorem sliceY_neg_aux {k : ℕ} (a : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) (x : E3) :
    sliceY Y (-a) x = -sliceY Y a x := by
  funext y; ext v; rfl

theorem contractX_neg_aux {k : ℕ} (i : Fin 3) (a : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)) :
    contractX Y i (-a) = -contractX Y i a := by
  funext q; ext v; rfl

theorem alt_swap_aux {k : ℕ} (f : Alt (k + 1 + 1)) (a b : E7) (v : Fin k → E7) :
    f (Fin.cons b (Fin.cons a v)) = -f (Fin.cons a (Fin.cons b v)) := by
  have e : (Fin.cons b (Fin.cons a v) : Fin (k + 1 + 1) → E7) =
      (Fin.cons a (Fin.cons b v) : Fin (k + 1 + 1) → E7) ∘ ⇑(Equiv.swap (0 : Fin (k + 1 + 1)) 1) := by
    funext j
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun h => absurd h (by simp [Fin.ext_iff]))]
        simp
  have := f.toAlternatingMap.map_swap (Fin.cons a (Fin.cons b v) : Fin (k + 1 + 1) → E7)
    (show (0 : Fin (k + 1 + 1)) ≠ 1 from by simp)
  rw [e]
  exact this

theorem contractX_swap_aux {k : ℕ} (a b : Fin 3) (τ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1 + 1)) :
    contractX Y a (contractX Y b τ) = -contractX Y b (contractX Y a τ) := by
  funext q
  ext v
  exact alt_swap_aux (atPoint τ q : Alt (k + 1 + 1)) (Xv a) (Xv b) v

theorem cartan_sub_aux {k : ℕ} {τ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hτ : TauCeti.IsSmoothForm 𝓘₇ ∞ τ) (a : Fin 3) :
    contractX Y a (TauCeti.mextDeriv τ) = xD Y a τ - TauCeti.mextDeriv (contractX Y a τ) := by
  rw [xD_eq_cartan Y hτ a]; abel

theorem E1_aux {r : ℕ} {θ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (r + 1 + 1 + 1)}
    (hθ : TauCeti.IsSmoothForm 𝓘₇ ∞ θ) :
    contractX Y 2 (contractX Y 1 (contractX Y 0 (TauCeti.mextDeriv θ))) =
      xD Y 0 (contractX Y 2 (contractX Y 1 θ)) - xD Y 1 (contractX Y 2 (contractX Y 0 θ)) +
        xD Y 2 (contractX Y 1 (contractX Y 0 θ)) -
        TauCeti.mextDeriv (contractX Y 2 (contractX Y 1 (contractX Y 0 θ))) := by
  have h0 := contractX_smooth Y hθ 0
  have h1 := contractX_smooth Y h0 1
  have s0 := cartan_sub_aux Y hθ 0
  have s1 := cartan_sub_aux Y h0 1
  have s2 := cartan_sub_aux Y h1 2
  have x1 : contractX Y 1 (xD Y 0 θ) = xD Y 0 (contractX Y 1 θ) := (xD_contractX Y hθ 0 1).symm
  have x2 : contractX Y 2 (xD Y 0 (contractX Y 1 θ)) = xD Y 0 (contractX Y 2 (contractX Y 1 θ)) :=
    (xD_contractX Y (contractX_smooth Y hθ 1) 0 2).symm
  have x3 : contractX Y 2 (xD Y 1 (contractX Y 0 θ)) = xD Y 1 (contractX Y 2 (contractX Y 0 θ)) :=
    (xD_contractX Y h0 1 2).symm
  rw [s0, contractX_sub_aux Y 1, x1, s1, contractX_sub_aux Y 2, x2, contractX_sub_aux Y 2, x3, s2]
  abel

theorem sign_aux_b (k m : ℕ) (hY : k + 1 + m = 4) :
    (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k * (m + 1)) = -1 := by
  have hk : k ≤ 3 := by omega
  interval_cases k
  · obtain rfl : m = 3 := by omega
    norm_num
  · obtain rfl : m = 2 := by omega
    norm_num
  · obtain rfl : m = 1 := by omega
    norm_num
  · obtain rfl : m = 0 := by omega
    norm_num

/-- **Lemma N14 (assembly of the slice formulas).** The restriction of `d*_Nζ` to a slice:
`(d*ζ)|_Y = -Σⱼ (∂ⱼ ι_{Xⱼ}ζ)|_Y + d*_Y(ζ|_Y)` (Tau Ceti `SmoothForm.codifferential` on `Y`).
Proof: `codiffN` unfolds to `(-1)^{k+1} ∗d∗`; `slice_starN_bot` for the outer star; Cartan three
times (`CoreProduct.contractX_mextDeriv`, `xD_contractX`) for `ι₂ι₁ι₀ d(∗ζ)`, giving three `∂ⱼ` terms
and `-d(ι₂ι₁ι₀∗ζ)`; `mextDeriv_sliceY` for the last one; `slice_starN_pair`, `slice_starN_top`;
`TauCeti.SmoothForm.codifferential_apply` (`d*_Y = -⋆d⋆` on `Y`) and `⋆⋆ = ±1` on `Y`. -/
theorem slice_codiffN {k l m : ℕ} (h1 : k + 1 + l = Module.finrank ℝ E7)
    (h2 : l + 1 + k = Module.finrank ℝ E7) (hY : k + 1 + m = 4)
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)} (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (x : E3)
    (y : Y.ah.Y) (w : Fin k → TangentSpace 𝓘₄ y) :
    sliceY Y (codiffN Y h1 h2 ζ) x y w =
      -∑ j, sliceY Y (xD Y j (contractX Y j ζ)) x y w +
        (TauCeti.SmoothForm.codifferential Y.ah.orientation hY (sliceS Y hζ x)).val y w := by
  have h7 : k + 1 + l = 7 := h1.trans G2.finrank_E7.out
  obtain rfl : l = m + 1 + 1 + 1 := by omega
  have hY1 : k + (m + 1) = 4 := by omega
  have hY2 : m + 1 + k = 4 := by omega
  set θ := starN Y h1 ζ with hθdef
  have hθ : TauCeti.IsSmoothForm 𝓘₇ ∞ θ := starN_smooth Y h1 hζ
  have hdθ := mextDeriv_smooth Y hθ
  -- the three pair slices
  have hpair : ∀ (j : Fin 3), sliceY Y (contractX Y (j + 2) (contractX Y (j + 1) (starN Y h1 (xD Y j ζ)))) x =
      TauCeti.RoughForm.hodgeStar Y.ah.orientation hY1 (sliceY Y (xD Y j (contractX Y j ζ)) x) := by
    intro j
    rw [slice_starN_pair Y h1 hY1 (xD Y j ζ) j x, xD_contractX Y hζ j j]
  have hxD : ∀ (a b j : Fin 3), xD Y j (contractX Y a (contractX Y b θ)) =
      contractX Y a (contractX Y b (starN Y h1 (xD Y j ζ))) := by
    intro a b j
    rw [xD_contractX Y (contractX_smooth Y hθ b) j a, xD_contractX Y hθ j b, hθdef,
      xD_starN Y h1 hζ j]
  have hP : ∀ j : Fin 3, sliceY Y (xD Y j (contractX Y (j + 2) (contractX Y (j + 1) θ))) x =
      TauCeti.RoughForm.hodgeStar Y.ah.orientation hY1 (sliceY Y (xD Y j (contractX Y j ζ)) x) := by
    intro j
    rw [hxD, hpair]
  have sl0 : sliceY Y (xD Y 0 (contractX Y 2 (contractX Y 1 θ))) x =
      TauCeti.RoughForm.hodgeStar Y.ah.orientation hY1 (sliceY Y (xD Y 0 (contractX Y 0 ζ)) x) := hP 0
  have sl2 : sliceY Y (xD Y 2 (contractX Y 1 (contractX Y 0 θ))) x =
      TauCeti.RoughForm.hodgeStar Y.ah.orientation hY1 (sliceY Y (xD Y 2 (contractX Y 2 ζ)) x) := hP 2
  have sl1 : sliceY Y (xD Y 1 (contractX Y 2 (contractX Y 0 θ))) x =
      -TauCeti.RoughForm.hodgeStar Y.ah.orientation hY1 (sliceY Y (xD Y 1 (contractX Y 1 ζ)) x) := by
    rw [hxD, contractX_swap_aux Y 2 0, sliceY_neg_aux]
    have := hpair 1
    rw [show (1 : Fin 3) + 2 = 0 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at this
    rw [this]
  have slT : sliceY Y (contractX Y 2 (contractX Y 1 (contractX Y 0 θ))) x =
      ((-1 : ℝ) ^ (k + 1)) • TauCeti.RoughForm.hodgeStar Y.ah.orientation hY (sliceY Y ζ x) :=
    slice_starN_top Y h1 hY ζ x
  have hT : TauCeti.IsSmoothForm 𝓘₇ ∞ (contractX Y 2 (contractX Y 1 (contractX Y 0 θ))) :=
    contractX_smooth Y (contractX_smooth Y (contractX_smooth Y hθ 0) 1) 2
  have hbot := slice_starN_bot Y h2 hY2 (TauCeti.mextDeriv θ) x
  rw [E1_aux Y hθ, sliceY_sub_aux, sliceY_add_aux, sliceY_sub_aux, sl0, sl1, sl2,
    ← mextDeriv_sliceY Y hT, slT] at hbot
  set S0 := sliceY Y (xD Y 0 (contractX Y 0 ζ)) x with hS0
  set S1 := sliceY Y (xD Y 1 (contractX Y 1 ζ)) x with hS1
  set S2 := sliceY Y (xD Y 2 (contractX Y 2 ζ)) x with hS2
  set c : ℝ := (-1 : ℝ) ^ (k + 1) with hc
  set s : ℝ := (-1 : ℝ) ^ (k * (m + 1)) with hs
  have hcc : c * c = 1 := by rw [hc, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hcs : c * s = -1 := sign_aux_b k m hY
  have hcodiff : (TauCeti.SmoothForm.codifferential Y.ah.orientation hY (sliceS Y hζ x)).val =
      -(TauCeti.RoughForm.hodgeStar Y.ah.orientation hY2
        (TauCeti.mextDeriv (TauCeti.RoughForm.hodgeStar Y.ah.orientation hY (sliceY Y ζ x)))) := by
    have := TauCeti.SmoothForm.codifferential_apply Y.ah.orientation hY hY2 (sliceS Y hζ x)
    rw [this]
    have hv : ∀ (c : ℝ) (F : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ k),
        ((c • F : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ k) : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ k) =
          c • (F : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ k) := fun c F => rfl
    refine (hv _ _).trans ?_
    rw [(Odd.neg_one_pow ⟨2 * (k + 2), by ring⟩ : (-1 : ℝ) ^ (4 * (k + 2) + 1) = -1), neg_one_smul]
    refine congrArg Neg.neg ?_
    rw [← sliceS_val Y hζ x]
    have e3 : ∀ G : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ (m + 0),
        ((TauCeti.mextDerivₗ 𝓘₄ m G : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ (m + 1)) :
          TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ (m + 1)) = TauCeti.mextDeriv (G : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ m) :=
      fun G => rfl
    simp only [TauCeti.SmoothForm.coe_hodgeStar, e3]
  have H : sliceY Y (codiffN Y h1 h2 ζ) x = -(S0 + S1 + S2) +
      -(TauCeti.RoughForm.hodgeStar Y.ah.orientation hY2
        (TauCeti.mextDeriv (TauCeti.RoughForm.hodgeStar Y.ah.orientation hY (sliceY Y ζ x)))) := by
    have e1 : sliceY Y (codiffN Y h1 h2 ζ) x = c • sliceY Y (starN Y h2 (TauCeti.mextDeriv θ)) x := by
      funext q; ext v; rfl
    rw [e1, hbot]
    rw [TauCeti.mextDeriv_smul, map_sub, map_add, map_sub, map_neg, map_smul]
    simp only [TauCeti.RoughForm.hodgeStar_hodgeStar Y.ah.orientation hY1 hY2]
    have hcs' : c * (-1 : ℝ) ^ (k * (m + 1)) = -1 := sign_aux_b k m hY
    simp only [smul_sub, smul_add, smul_neg, smul_smul, hcs', hcc, neg_smul, one_smul, sub_neg_eq_add, neg_neg]
    abel
  have H' := congrArg (fun F => F y w) H
  rw [hcodiff, Fin.sum_univ_three]
  simp only [Pi.add_apply, Pi.neg_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply] at H' ⊢
  rw [H']

/-! ### Lemmas: the Laplacian commutes with `ι_{Xᵢ}` and splits on slices -/

/-- `d*` of a smooth form is smooth. -/
theorem codiffN_smooth {k l : ℕ} (h1 : k + 1 + l = Module.finrank ℝ E7)
    (h2 : l + 1 + k = Module.finrank ℝ E7) {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) : TauCeti.IsSmoothForm 𝓘₇ ∞ (codiffN Y h1 h2 ζ) := by
  have : codiffN Y h1 h2 ζ = ((-1 : ℝ) ^ (k + 1)) • starN Y h2 (TauCeti.mextDeriv (starN Y h1 ζ)) := rfl
  rw [this]
  exact (starN_smooth Y h2 (mextDeriv_smooth Y (starN_smooth Y h1 hζ))).smul _

/-- `d*` is additive on differences of smooth forms. -/
theorem codiffN_sub_aux {k l : ℕ} (h1 : k + 1 + l = Module.finrank ℝ E7)
    (h2 : l + 1 + k = Module.finrank ℝ E7) {a b : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (ha : TauCeti.IsSmoothForm 𝓘₇ ∞ a) (hb : TauCeti.IsSmoothForm 𝓘₇ ∞ b) :
    codiffN Y h1 h2 (a - b) = codiffN Y h1 h2 a - codiffN Y h1 h2 b := by
  have e1 : starN Y h1 (a - b) = starN Y h1 a + -starN Y h1 b := by
    funext p
    show starφ (phiN Y p) h1 (atPoint a p - atPoint b p) = _
    rw [sub_eq_add_neg, CoreHodgeNAuxB.starφ_add_b (phiN Y p) h1, CoreHodgeNAuxB.starφ_neg_b (phiN Y p) h1]
    rfl
  have hA := starN_smooth Y h1 ha
  have hB := (starN_smooth Y h1 hb).neg
  have e2 : TauCeti.mextDeriv (starN Y h1 (a - b)) =
      TauCeti.mextDeriv (starN Y h1 a) + -TauCeti.mextDeriv (starN Y h1 b) := by
    rw [e1, TauCeti.IsSmoothForm.mextDeriv_add (hA.of_le (by simp)) (hB.of_le (by simp)),
      TauCeti.mextDeriv_neg]
  funext q
  show ((-1 : ℝ) ^ (k + 1)) • starφ (phiN Y q) h2 (atPoint (TauCeti.mextDeriv (starN Y h1 (a - b))) q) = _
  rw [e2]
  show ((-1 : ℝ) ^ (k + 1)) • starφ (phiN Y q) h2 (atPoint (TauCeti.mextDeriv (starN Y h1 a)) q +
    -atPoint (TauCeti.mextDeriv (starN Y h1 b)) q) = _
  rw [CoreHodgeNAuxB.starφ_add_b (phiN Y q) h2, CoreHodgeNAuxB.starφ_neg_b (phiN Y q) h2, smul_add, smul_neg, sub_eq_add_neg]
  rfl


/-- **Lemma A1 (algebra of the lemmas above).** `ι_{Xᵢ}Δ = Δι_{Xᵢ}` on 1-forms.
Proof: `ι d*dα = -d*(ι dα) = -d*(∂ᵢα - d ια)`
(`contractX_codiffN`, `xD_eq_cartan`), `ι d d*α = ∂ᵢ d*α - d ι d*α` and `ι d*α = 0` (degree 0:
`contractX` of a 0-form does not occur; here `ι_{Xᵢ}(d d*α) = ∂ᵢ(d*α)` by Cartan for the 0-form
`d*α`), `∂ᵢd* = d*∂ᵢ` (`xD_codiffN`); additivity of `d`, `d*` on smooth forms. -/
theorem contractX_laplacianN1 {α : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1}
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) (i : Fin 3) :
    contractX Y i (laplacianN1 Y α) = laplacianN0 Y (contractX Y i α) := by
  have hια := contractX_smooth Y hα i
  have hdα := mextDeriv_smooth Y hα
  have hcod : TauCeti.IsSmoothForm 𝓘₇ ∞ (codiffN1 Y α) := codiffN_smooth Y (fr7 rfl) (fr7 rfl) hα
  have c1 := xD_eq_cartan Y hα i
  have c2 : contractX Y i (codiffN2 Y (TauCeti.mextDeriv α)) =
      -codiffN1 Y (contractX Y i (TauCeti.mextDeriv α)) :=
    contractX_codiffN Y (fr7 rfl) (fr7 rfl) (fr7 rfl) (fr7 rfl) hdα i
  have c3 : contractX Y i (TauCeti.mextDeriv (codiffN1 Y α)) = xD Y i (codiffN1 Y α) :=
    funext fun q => CoreHodgeNAuxB.contractX_mextDeriv_zero Y hcod i q
  have c4 : contractX Y i (TauCeti.mextDeriv α) = xD Y i α - TauCeti.mextDeriv (contractX Y i α) := by
    rw [c1]; abel
  have c5 : codiffN1 Y (xD Y i α - TauCeti.mextDeriv (contractX Y i α)) =
      codiffN1 Y (xD Y i α) - codiffN1 Y (TauCeti.mextDeriv (contractX Y i α)) :=
    codiffN_sub_aux Y (fr7 rfl) (fr7 rfl) (xD_smooth Y hα i) (mextDeriv_smooth Y hια)
  have c6 : codiffN1 Y (xD Y i α) = xD Y i (codiffN1 Y α) :=
    (xD_codiffN Y (fr7 rfl) (fr7 rfl) hα i).symm
  unfold laplacianN1 laplacianN0
  rw [CoreHodgeNAuxB.contractX_add_b, c2, c3, c4, c5, c6]
  abel

/-- **Lemma A2.** `ι_{Xᵢ}Δ = Δι_{Xᵢ}` on 2-forms (same proof as `contractX_laplacianN1`). -/
theorem contractX_laplacianN2 {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) :
    contractX Y i (laplacianN2 Y ζ) = laplacianN1 Y (contractX Y i ζ) := by
  have hιζ := contractX_smooth Y hζ i
  have hdζ := mextDeriv_smooth Y hζ
  have hcod : TauCeti.IsSmoothForm 𝓘₇ ∞ (codiffN2 Y ζ) := codiffN_smooth Y (fr7 rfl) (fr7 rfl) hζ
  have c1 := xD_eq_cartan Y hζ i
  have c1' := xD_eq_cartan Y hcod i
  have c2 : contractX Y i (codiffN3 Y (TauCeti.mextDeriv ζ)) =
      -codiffN2 Y (contractX Y i (TauCeti.mextDeriv ζ)) :=
    contractX_codiffN Y (fr7 rfl) (fr7 rfl) (fr7 rfl) (fr7 rfl) hdζ i
  have c7 : contractX Y i (codiffN2 Y ζ) = -codiffN1 Y (contractX Y i ζ) :=
    contractX_codiffN Y (fr7 rfl) (fr7 rfl) (fr7 rfl) (fr7 rfl) hζ i
  have c4 : contractX Y i (TauCeti.mextDeriv ζ) = xD Y i ζ - TauCeti.mextDeriv (contractX Y i ζ) := by
    rw [c1]; abel
  have c5 : codiffN2 Y (xD Y i ζ - TauCeti.mextDeriv (contractX Y i ζ)) =
      codiffN2 Y (xD Y i ζ) - codiffN2 Y (TauCeti.mextDeriv (contractX Y i ζ)) :=
    codiffN_sub_aux Y (fr7 rfl) (fr7 rfl) (xD_smooth Y hζ i) (mextDeriv_smooth Y hιζ)
  have c6 : codiffN2 Y (xD Y i ζ) = xD Y i (codiffN2 Y ζ) :=
    (xD_codiffN Y (fr7 rfl) (fr7 rfl) hζ i).symm
  have c8 : contractX Y i (TauCeti.mextDeriv (codiffN2 Y ζ)) =
      xD Y i (codiffN2 Y ζ) + TauCeti.mextDeriv (codiffN1 Y (contractX Y i ζ)) := by
    have : contractX Y i (TauCeti.mextDeriv (codiffN2 Y ζ)) =
        xD Y i (codiffN2 Y ζ) - TauCeti.mextDeriv (contractX Y i (codiffN2 Y ζ)) := by
      rw [c1']; abel
    rw [this, c7, TauCeti.mextDeriv_neg]
    abel
  unfold laplacianN2 laplacianN1
  rw [CoreHodgeNAuxB.contractX_add_b, c2, c8, c4, c5, c6]
  abel

/-- **Lemma A3.** `ι_{Xᵢ}Δ = Δι_{Xᵢ}` on 3-forms (same proof). -/
theorem contractX_laplacianN3 {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) :
    contractX Y i (laplacianN3 Y ζ) = laplacianN2 Y (contractX Y i ζ) := by
  have hιζ := contractX_smooth Y hζ i
  have hdζ := mextDeriv_smooth Y hζ
  have hcod : TauCeti.IsSmoothForm 𝓘₇ ∞ (codiffN3 Y ζ) := codiffN_smooth Y (fr7 rfl) (fr7 rfl) hζ
  have c1 := xD_eq_cartan Y hζ i
  have c1' := xD_eq_cartan Y hcod i
  have c2 : contractX Y i (codiffN4 Y (TauCeti.mextDeriv ζ)) =
      -codiffN3 Y (contractX Y i (TauCeti.mextDeriv ζ)) :=
    contractX_codiffN Y (fr7 rfl) (fr7 rfl) (fr7 rfl) (fr7 rfl) hdζ i
  have c7 : contractX Y i (codiffN3 Y ζ) = -codiffN2 Y (contractX Y i ζ) :=
    contractX_codiffN Y (fr7 rfl) (fr7 rfl) (fr7 rfl) (fr7 rfl) hζ i
  have c4 : contractX Y i (TauCeti.mextDeriv ζ) = xD Y i ζ - TauCeti.mextDeriv (contractX Y i ζ) := by
    rw [c1]; abel
  have c5 : codiffN3 Y (xD Y i ζ - TauCeti.mextDeriv (contractX Y i ζ)) =
      codiffN3 Y (xD Y i ζ) - codiffN3 Y (TauCeti.mextDeriv (contractX Y i ζ)) :=
    codiffN_sub_aux Y (fr7 rfl) (fr7 rfl) (xD_smooth Y hζ i) (mextDeriv_smooth Y hιζ)
  have c6 : codiffN3 Y (xD Y i ζ) = xD Y i (codiffN3 Y ζ) :=
    (xD_codiffN Y (fr7 rfl) (fr7 rfl) hζ i).symm
  have c8 : contractX Y i (TauCeti.mextDeriv (codiffN3 Y ζ)) =
      xD Y i (codiffN3 Y ζ) + TauCeti.mextDeriv (codiffN2 Y (contractX Y i ζ)) := by
    have : contractX Y i (TauCeti.mextDeriv (codiffN3 Y ζ)) =
        xD Y i (codiffN3 Y ζ) - TauCeti.mextDeriv (contractX Y i (codiffN3 Y ζ)) := by
      rw [c1']; abel
    rw [this, c7, TauCeti.mextDeriv_neg]
    abel
  unfold laplacianN3 laplacianN2
  rw [CoreHodgeNAuxB.contractX_add_b, c2, c8, c4, c5, c6]
  abel

theorem slice_codiffN_form {k l m : ℕ} (h1 : k + 1 + l = Module.finrank ℝ E7)
    (h2 : l + 1 + k = Module.finrank ℝ E7) (hY : k + 1 + m = 4)
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)} (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (x : E3) :
    sliceY Y (codiffN Y h1 h2 ζ) x =
      -(sliceY Y (xD Y 0 (contractX Y 0 ζ)) x + sliceY Y (xD Y 1 (contractX Y 1 ζ)) x +
        sliceY Y (xD Y 2 (contractX Y 2 ζ)) x) +
      (TauCeti.SmoothForm.codifferential Y.ah.orientation hY (sliceS Y hζ x)).val := by
  funext y
  ext w
  have := slice_codiffN Y h1 h2 hY hζ x y w
  rw [this, Fin.sum_univ_three]
  simp only [Pi.add_apply, Pi.neg_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply]

theorem iter2_slice {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (x : E3) (y : Y.ah.Y) (w : Fin (k + 1) → TangentSpace 𝓘₄ y)
    (j : Fin 3) :
    iteratedFDeriv ℝ 2 (fun x' => sliceY Y ζ x' y w) x
        ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] =
      sliceY Y (xD Y j (xD Y j ζ)) x y w := by
  obtain ⟨hf, hd⟩ := slice_contDiff_xD Y hζ y w
  have hxζ := xD_smooth Y hζ j
  obtain ⟨hg, hdg⟩ := slice_contDiff_xD Y hxζ y w
  have hfun : (fun x' => fderiv ℝ (fun x'' => sliceY Y ζ x'' y w) x' (EuclideanSpace.single j 1)) =
      fun x' => sliceY Y (xD Y j ζ) x' y w := funext fun x' => hd x' j
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hdiff : Differentiable ℝ (fderiv ℝ (fun x' => sliceY Y ζ x' y w)) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h3 : fderiv ℝ (fderiv ℝ (fun x' => sliceY Y ζ x' y w)) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) =
      fderiv ℝ (fun x' => fderiv ℝ (fun x'' => sliceY Y ζ x'' y w) x' (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
    rw [fderiv_clm_apply (hdiff x) (differentiableAt_const _)]
    simp
  rw [h3, hfun]
  exact hdg x j

theorem xD_ι_dζ {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (j : Fin 3) :
    xD Y j (contractX Y j (TauCeti.mextDeriv ζ)) =
      xD Y j (xD Y j ζ) - TauCeti.mextDeriv (xD Y j (contractX Y j ζ)) := by
  rw [xD_contractX Y (mextDeriv_smooth Y hζ) j j, xD_mextDeriv Y hζ j,
    cartan_sub_aux Y (xD_smooth Y hζ j) j, xD_contractX Y hζ j j]

theorem slice_lap_form {k m l l' : ℕ} (h1 : k + 1 + l = Module.finrank ℝ E7)
    (h2 : l + 1 + k = Module.finrank ℝ E7) (h1d : k + 1 + 1 + l' = Module.finrank ℝ E7)
    (h2d : l' + 1 + (k + 1) = Module.finrank ℝ E7) (hY : k + 1 + (m + 1) = 4)
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)} (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (x : E3) :
    sliceY Y (codiffN Y h1d h2d (TauCeti.mextDeriv ζ) + TauCeti.mextDeriv (codiffN Y h1 h2 ζ)) x =
      -(sliceY Y (xD Y 0 (xD Y 0 ζ)) x + sliceY Y (xD Y 1 (xD Y 1 ζ)) x +
        sliceY Y (xD Y 2 (xD Y 2 ζ)) x) +
      (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation hY (sliceS Y hζ x)).val := by
  have hYd : k + 1 + 1 + m = 4 := by omega
  have hdζ := mextDeriv_smooth Y hζ
  have hcodζ := codiffN_smooth Y h1 h2 hζ
  have hj : ∀ j : Fin 3, TauCeti.IsSmoothForm 𝓘₇ ∞ (xD Y j (contractX Y j ζ)) := by
    intro j
    rw [xD_contractX Y hζ j j]
    exact contractX_smooth Y (xD_smooth Y hζ j) j
  let s : Fin 3 → TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ k := fun j => sliceS Y (hj j) x
  have hs : ∀ j, (s j).val = sliceY Y (xD Y j (contractX Y j ζ)) x := fun j => sliceS_val Y (hj j) x
  let Cs := TauCeti.SmoothForm.codifferential Y.ah.orientation hY (sliceS Y hζ x)
  have A := slice_codiffN_form Y h1d h2d hYd hdζ x
  have B := slice_codiffN_form Y h1 h2 hY hζ x
  have D : ∀ j : Fin 3, sliceY Y (xD Y j (contractX Y j (TauCeti.mextDeriv ζ))) x =
      sliceY Y (xD Y j (xD Y j ζ)) x - (TauCeti.mextDerivₗ 𝓘₄ k (s j)).val := by
    intro j
    rw [xD_ι_dζ Y hζ j, sliceY_sub_aux, ← mextDeriv_sliceY Y (hj j) x, ← hs j]
    rfl
  have C : sliceY Y (TauCeti.mextDeriv (codiffN Y h1 h2 ζ)) x =
      (TauCeti.mextDerivₗ 𝓘₄ k (-(s 0 + s 1 + s 2) + Cs)).val := by
    rw [← mextDeriv_sliceY Y hcodζ x, B]
    have e : (-(s 0 + s 1 + s 2) + Cs).val = -(sliceY Y (xD Y 0 (contractX Y 0 ζ)) x +
        sliceY Y (xD Y 1 (contractX Y 1 ζ)) x + sliceY Y (xD Y 2 (contractX Y 2 ζ)) x) + Cs.val := by
      rw [← hs 0, ← hs 1, ← hs 2]; rfl
    rw [← e]; rfl
  have E : sliceS Y hdζ x = TauCeti.mextDerivₗ 𝓘₄ (k + 1) (sliceS Y hζ x) := by
    apply Subtype.ext
    rw [sliceS_val]
    show _ = TauCeti.mextDeriv (sliceS Y hζ x).val
    rw [sliceS_val, mextDeriv_sliceY Y hζ x]
  have hΔ := TauCeti.SmoothForm.hodgeLaplacian_add_one_add_one Y.ah.orientation hY hYd (sliceS Y hζ x)
  have vadd : ∀ a b : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ (k + 1),
      ((a + b : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ (k + 1)) : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ (k + 1)) =
        a.val + b.val := fun a b => rfl
  have vadd' : ∀ a b : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ (k + 1 + 1),
      ((a + b : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ (k + 1 + 1)) : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ (k + 1 + 1)) =
        a.val + b.val := fun a b => rfl
  have vneg' : ∀ a : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ (k + 1),
      ((-a : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ (k + 1)) : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ (k + 1)) =
        -a.val := fun a => rfl
  rw [sliceY_add_aux, A, C, hΔ, vadd, D 0, D 1, D 2, E, map_add, map_neg, map_add, map_add, vadd, vneg', vadd, vadd]
  abel

/-- **Lemma A4 (algebra of the lemmas above).** On a slice, `Δ_N = -Σⱼ∂ⱼ² + Δ^H_Y` for
1-forms. Proof: `slice_codiffN` for `dζ` and for `ζ`,
`mextDeriv_sliceY` (`d_Y` of a slice is the slice of `d`), Cartan `ι_{Xⱼ}dζ = ∂ⱼζ - dι_{Xⱼ}ζ`; the
terms `±d_Y(∂ⱼι_{Xⱼ}ζ)|_Y` cancel; `slice_contDiff_xD` twice turns `(∂ⱼ∂ⱼζ)|_Y` into the second
derivative; `TauCeti.SmoothForm.hodgeLaplacian_add_one_add_one` unfolds `Δ^H_Y = d*d + dd*`. -/
theorem slice_laplacianN1 {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1} (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ)
    (x : E3) (y : Y.ah.Y) (w : Fin 1 → TangentSpace 𝓘₄ y) :
    sliceY Y (laplacianN1 Y ζ) x y w =
      -∑ j, iteratedFDeriv ℝ 2 (fun x' => sliceY Y ζ x' y w) x
          ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] +
        (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 1 + 3 = 4 by norm_num)
          (sliceS Y hζ x)).val y w := by
  have H := congrArg (fun F => F y w)
    (slice_lap_form Y (k := 0) (m := 2) (l := 6) (l' := 5) (fr7 rfl) (fr7 rfl) (fr7 rfl)
      (fr7 rfl) (by norm_num) hζ x)
  simp only [Pi.add_apply, Pi.neg_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply] at H
  unfold laplacianN1
  rw [H, Fin.sum_univ_three, iter2_slice Y hζ x y w 0, iter2_slice Y hζ x y w 1,
    iter2_slice Y hζ x y w 2]

/-- **Lemma A5.** Same for 2-forms. -/
theorem slice_laplacianN2 {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2} (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ)
    (x : E3) (y : Y.ah.Y) (w : Fin 2 → TangentSpace 𝓘₄ y) :
    sliceY Y (laplacianN2 Y ζ) x y w =
      -∑ j, iteratedFDeriv ℝ 2 (fun x' => sliceY Y ζ x' y w) x
          ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] +
        (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 2 + 2 = 4 by norm_num)
          (sliceS Y hζ x)).val y w := by
  have H := congrArg (fun F => F y w)
    (slice_lap_form Y (k := 1) (m := 1) (l := 5) (l' := 4) (fr7 rfl) (fr7 rfl) (fr7 rfl)
      (fr7 rfl) (by norm_num) hζ x)
  simp only [Pi.add_apply, Pi.neg_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply] at H
  unfold laplacianN2
  rw [H, Fin.sum_univ_three, iter2_slice Y hζ x y w 0, iter2_slice Y hζ x y w 1,
    iter2_slice Y hζ x y w 2]

/-- **Lemma A6.** Same for 3-forms. -/
theorem slice_laplacianN3 {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3} (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ)
    (x : E3) (y : Y.ah.Y) (w : Fin 3 → TangentSpace 𝓘₄ y) :
    sliceY Y (laplacianN3 Y ζ) x y w =
      -∑ j, iteratedFDeriv ℝ 2 (fun x' => sliceY Y ζ x' y w) x
          ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] +
        (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 3 + 1 = 4 by norm_num)
          (sliceS Y hζ x)).val y w := by
  have H := congrArg (fun F => F y w)
    (slice_lap_form Y (k := 2) (m := 0) (l := 4) (l' := 3) (fr7 rfl) (fr7 rfl) (fr7 rfl)
      (fr7 rfl) (by norm_num) hζ x)
  simp only [Pi.add_apply, Pi.neg_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply] at H
  unfold laplacianN3
  rw [H, Fin.sum_univ_three, iter2_slice Y hζ x y w 0, iter2_slice Y hζ x y w 1,
    iter2_slice Y hζ x y w 2]

/-! ### Lemmas: components, norms, regularity -/

/-- **Lemma C1.** The contraction of a 1-form with `Xᵢ` is the 0-form of the function
`q ↦ α_q(Xᵢ)`. Proof: `funext`, `ext` on `Fin 0 → E7` (`Subsingleton`), `curryLeft_apply`,
`Matrix.cons` (`Fin.cons (Xv i) v = ![Xv i]`). -/
theorem contractX_one_eq (α : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1) (i : Fin 3) :
    contractX Y i α = TauCeti.RoughForm.ofFunction 𝓘₇ (fun q => α q ![Xv i]) := by
  funext q
  ext v
  have : v = ![] := Subsingleton.elim _ _
  subst this
  simp [contractX, TauCeti.RoughForm.ofFunction]
  rfl

/-- **Lemma C2 (pointwise).** Contraction with the unit vector `Xᵢ` does not increase
`formNorm`. Proof: `CoreFrame.formNorm_phiN`; `pullAlt Ξ⁻¹ (ι_Xζ) = ι_{ΞX}(pullAlt Ξ⁻¹ ζ)` and
`ΞXᵢ = ±e_m` is a unit vector (`adaptedMap_apply`, `adaptedCoords` of `Xv i`); operator norm of
`curryLeft` (`ContinuousAlternatingMap.norm_curryLeft_le`-type bound). -/
theorem formNorm_contractX_le {k : ℕ} (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)) (i : Fin 3)
    (q : (E3 × Y.ah.Y)) : formNorm (phiN Y q) (contractX Y i ζ q) ≤ formNorm (phiN Y q) (ζ q) := by
  exact CoreHodgeNAuxA3.chna_formNorm_curryLeft_le Y q (atPoint ζ q) i

/-- **Lemma C3.** The value of a 0-form is bounded by its `formNorm`
(`formNorm` of a 0-form is `|value|`: `pullAlt` does nothing on `Alt 0`, norm of a constant
alternating map). -/
theorem abs_le_formNorm_zero (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 0) (q : (E3 × Y.ah.Y)) :
    |ζ q ![]| ≤ formNorm (phiN Y q) (ζ q) := by
  have key : ∀ (η : Alt 0) (A : E7 →L[ℝ] E7), |η ![]| ≤ ‖pullAlt A η‖ := by
    intro η A
    have h := (pullAlt A η).le_opNorm ![]
    have e : (pullAlt A η) ![] = η ![] := by
      show η (A ∘ ![]) = η ![]
      congr 1; exact Subsingleton.elim _ _
    simpa [e] using h
  exact key (ζ q) _

/-- **Lemma C4 (pointwise).** The pointwise norm on `Y` of a slice is bounded by
`formNorm`: `|ζ|_Y|² ≤ (K |ζ|_{φ_N})²` with a universal `K ≥ 0` (any `K`; e.g. `K = √(binom 4 k)`).
Proof: `TauCeti.alternatingFormInner_eq_sum` in the adapted orthonormal basis of `T_yY`
(`CoreFrame.adaptedBasis`); each term `ζ(ι f_{a₁}, …)` is bounded by the operator norm of
`pullAlt Ξ⁻¹ ζ` since `Ξ ι f_a = ±e_m` are unit vectors; `CoreFrame.formNorm_phiN`. -/
theorem slice_inner_le (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) (x : E3)
    (y : Y.ah.Y), TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) k (sliceY Y ζ x y)
      (sliceY Y ζ x y) ≤ (K * formNorm (phiN Y (x, y)) (ζ (x, y))) ^ 2 := by
  exact CoreHodgeNAuxB.slice_inner_le_aux Y k

/-- **Lemma C5.** `(x, y) ↦ |ζ|_Y(x, y)|²` is continuous for a smooth 1-form `ζ` on `N`.
Proof: `TauCeti.alternatingFormInner_eq_sum` in a local orthonormal frame of `Y` obtained by
Gram–Schmidt from the chart frame (continuous by `IsContinuousRiemannianBundle`), or the
`Bundle`-level continuity of the fibrewise inner product (search Tau Ceti for
`continuous_alternatingFormInner` / the integrand of `integralTopForm_inner`); the values
`ζ_{(x,y)}(ι eₐ(y))` are continuous (`IsSmoothForm.continuous_apply`-type lemmas on `N`). -/
theorem slice_inner_continuous {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) :
    Continuous fun q : E3 × Y.ah.Y =>
      TauCeti.alternatingFormInner (TangentSpace 𝓘₄ q.2) 1 (sliceY Y ζ q.1 q.2)
        (sliceY Y ζ q.1 q.2) := by
  exact CoreHodgeNAuxB.slice_inner_continuous_aux Y hζ

/-- **Lemma C6 (pointwise; like `CoreKernel.eq_zero_of_components`).** A 1-form at `p` with
`α_p(Xᵢ) = 0` for all `i` and zero slice at `p` is zero (`X₀, X₁, X₂, ι e₀, …, ι e₃` span `E7`). -/
theorem oneForm_eq_zero_of_components (α : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1) (p : (E3 × Y.ah.Y))
    (hX : ∀ i, α p ![Xv i] = 0) (hY : sliceY Y α p.1 p.2 = 0) : α p = 0 := by
  have hX' : ∀ i, (atPoint α p : Alt 1) ![Xv i] = 0 := hX
  have hY' : ∀ b : E4, (atPoint α p : Alt 1) ![incYL b] = 0 := by
    intro b
    have h := congrArg (fun a : E4 [⋀^Fin 1]→L[ℝ] ℝ => a ![b]) hY
    exact (Eq.trans (by
      have e : (incYL ∘ ![b] : Fin 1 → E7) = ![incYL b] := by ext i; fin_cases i; rfl
      rw [← e]; rfl : (atPoint α p : Alt 1) ![incYL b] = sliceY Y α p.1 p.2 ![b]) h).trans rfl
  show (atPoint α p : Alt 1) = 0
  ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv]
  obtain ⟨⟨a, b⟩, hab⟩ := e37.surjective (v 0)
  have h1 : v 0 = (∑ i : Fin 3, a i • Xv i) + incYL b := by
    rw [← hab]; exact CoreHodgeNAuxA.chna_v0_decomp a b
  rw [h1, CoreHodgeNAuxA.chna_one_lin, CoreHodgeNAuxA.chna_one_sum]
  simp only [hX', mul_zero, Finset.sum_const_zero, zero_add]
  rw [hY' b]
  rfl

/-! ### Proved: harmonic components with decay vanish -/

/-- A smooth 0-form `f` on `N` with `Δ_N f = 0` and `|f| ≤ C(1+r)^δ`, `δ < 0`, vanishes
(`prodHarmonic_eq_zero`). -/
theorem harmonic0_eq_zero {f : (E3 × Y.ah.Y) → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f)
    (hΔ : laplacianN0 Y (TauCeti.RoughForm.ofFunction 𝓘₇ f) = 0) {C δ : ℝ} (hδ : δ < 0)
    (hdec : ∀ p, |f p| ≤ C * (1 + Y.ah.r p.2) ^ δ) : ∀ p, f p = 0 := by
  have h := prodHarmonic_eq_zero Y (fun x y => f (x, y)) hf.continuous
    (fun y => contDiff_slice_x Y hf y) (fun x => contMDiff_slice_y Y hf x)
    (fun x y => by
      have e := laplacianN0_ofFunction Y hf x y
      rw [hΔ] at e
      have : (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 0) (x, y) ![] = 0 := rfl
      linarith)
    hδ (fun x y => hdec (x, y))
  exact fun p => h p.1 p.2

/-- A smooth 1-form `ζ` on `N` with `Δ_N ζ = 0` and `|ζ| ≤ C(1+r)^δ`, `δ < 0`, has zero slices
(`CoreVector.prodHodgeHarmonic1_eq_zero` with `slice_laplacianN1`). -/
theorem harmonic1_slice_eq_zero {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (hΔ : laplacianN1 Y ζ = 0) {C δ : ℝ} (hδ : δ < 0)
    (hdec : ∀ p, formNorm (phiN Y p) (ζ p) ≤ C * (1 + Y.ah.r p.2) ^ δ) :
    ∀ x, sliceY Y ζ x = 0 := by
  obtain ⟨K, hK0, hK⟩ := slice_inner_le Y 1
  have h := CoreVector.prodHodgeHarmonic1_eq_zero Y (sliceS Y hζ)
    (fun y v => by
      simp only [sliceS_val]
      exact (slice_contDiff_xD Y hζ y ![v]).1.of_le (by simp))
    (by simpa only [sliceS_val] using slice_inner_continuous Y hζ)
    (fun x y v => by
      have e := slice_laplacianN1 Y hζ x y ![v]
      rw [hΔ] at e
      have z : sliceY Y (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1) x y ![v] = 0 := rfl
      simp only [sliceS_val] at e ⊢
      linarith)
    (C := K * C) hδ
    (fun x y => by
      simp only [sliceS_val]
      refine (hK ζ x y).trans ?_
      have h0 : 0 ≤ K * formNorm (phiN Y (x, y)) (ζ (x, y)) :=
        mul_nonneg hK0 (norm_nonneg _)
      have h1 : K * formNorm (phiN Y (x, y)) (ζ (x, y)) ≤ K * C * (1 + Y.ah.r y) ^ δ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdec (x, y)) hK0
      exact pow_le_pow_left₀ h0 h1 2)
  intro x
  rw [← sliceS_val Y hζ x, h x]
  rfl

/-- A smooth Hodge-harmonic 1-form on `N` with decay vanishes (scalar components by
`harmonic0_eq_zero` + `contractX_laplacianN1`, the `Y`-part by `harmonic1_slice_eq_zero`). -/
theorem harmonic1_eq_zero {α : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1}
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) (hΔ : laplacianN1 Y α = 0) {C δ : ℝ} (hδ : δ < 0)
    (hdec : ∀ p, formNorm (phiN Y p) (α p) ≤ C * (1 + Y.ah.r p.2) ^ δ) :
    ∀ p, α p = 0 := by
  have hX : ∀ i p, α p ![Xv i] = 0 := by
    intro i
    have hs : TauCeti.IsSmoothForm 𝓘₇ ∞
        (TauCeti.RoughForm.ofFunction 𝓘₇ (fun q => α q ![Xv i])) := by
      rw [← contractX_one_eq Y α i]; exact contractX_smooth Y hα i
    refine harmonic0_eq_zero Y (TauCeti.isSmoothForm_ofFunction_iff.mp hs) ?_ (C := C) hδ ?_
    · rw [← contractX_one_eq Y α i, ← contractX_laplacianN1 Y hα i, hΔ]
      rfl
    · intro p
      have h1 := abs_le_formNorm_zero Y (contractX Y i α) p
      have h2 := formNorm_contractX_le Y α i p
      have e : contractX Y i α p ![] = α p ![Xv i] := by
        rw [contractX_one_eq Y α i]; rfl
      rw [e] at h1
      linarith [hdec p]
  have hS := harmonic1_slice_eq_zero Y hα hΔ hδ hdec
  intro p
  exact oneForm_eq_zero_of_components Y α p (fun i => hX i p) (by rw [hS p.1]; rfl)

end CoreHodgeN
end Existence
end EinsteinSmallDiameter
