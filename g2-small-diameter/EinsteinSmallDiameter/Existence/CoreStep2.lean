import EinsteinSmallDiameter.Existence.CorePi7
import EinsteinSmallDiameter.Existence.CoreParallel
import EinsteinSmallDiameter.Existence.CoreStep2Aux3
import EinsteinSmallDiameter.Existence.CoreStep2Aux7
import EinsteinSmallDiameter.Existence.CoreStep2Aux8
import EinsteinSmallDiameter.Existence.CoreStep2AuxW4

/-!
# Decomposition of `CoreKernel.core_step2` (Step 2 of the core Liouville proposition)

`core_step2'` is used in `CoreLiouville.prop_core`.

Plan. With `π₁η = π₇η = 0`, `𝖲η = -η` (`opSφ_eq_neg`), so the kernel
equations say `dη = 0`, `d∗η = 0`, hence `Δ_Nη = 0` (below). Every component is then
harmonic (`CoreHodgeN.contractX_laplacianN*`), and:
* `a = η(X₀,X₁,X₂)`: a scalar, `CoreHodgeN.harmonic0_eq_zero`;
* `b_{ij} = ι_{Xⱼ}ι_{Xᵢ}η|_Y`: 1-forms, `CoreHodgeN.harmonic1_slice_eq_zero`;
* `c = η|_Y`: a 3-form family, `harmonic3_slice_eq_zero` (via `∗_Y c`, a 1-form family);
* `νᵢ = ι_{Xᵢ}η|_Y`: the self-dual coefficients `⟨νᵢ, Wⱼ⟩ = ∗_Y(νᵢ ∧ Wⱼ)` are scalar
  product-harmonic because `Δ^H_Y` commutes with `∧Wⱼ` (Kähler identity; `hodgeLaplacian_wedge_W`,
  from `CoreParallel.W_parallel`), so they vanish and `νᵢ` is anti-self-dual
  (`harmonic2_slice_asd`).
-/

open scoped ContDiff Manifold Topology
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep2

open Construction CoreProduct CoreHodgeN

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-! ### Lemmas -/

/-- **Lemma S1 (pointwise).** On `Λ³₂₇`, `𝖲 = -1`: if the `Λ³₁` and `Λ³₇` parts of `η_p`
vanish, `𝖲η_p = -η_p`. Proof: unfold `opSφ`,
`transport3`, `opS`; `pi1`, `pi7` of the transported form vanish (`pullAlt (frame …)` injective);
`pullAlt A (pullAlt A⁻¹ η) = η`. -/
theorem opSφ_eq_neg (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : (E3 × Y.ah.Y))
    (h1 : transport3 (phiN Y p) pi1 (η p) = 0) (h7 : transport3 (phiN Y p) pi7 (η p) = 0) :
    opSφ (atPoint (phiN Y) p) (atPoint η p) = -atPoint η p := by
  have h := CorePi7.opSφ_of_pi1 Y η p h1
  have h7' : transport3 (phiN Y p) pi7 (atPoint η p) = 0 := h7
  rw [h7', smul_zero, add_zero] at h
  exact h

/-- **Lemma S3 (on `Y`; Kähler identity).** `Δ^H_Y` commutes with `∧ Wⱼ`:
`∗(Δ^Hν ∧ Wⱼ) = Δ^H ∗(ν ∧ Wⱼ)`, i.e. `⟨Δ^Hν, Wⱼ⟩ = Δ⟨ν, Wⱼ⟩` (`Wⱼ` self-dual:
`∗(ν ∧ Wⱼ) = ⟨ν, Wⱼ⟩`).
True because `Wⱼ` is parallel (`CoreParallel.W_parallel`): `Δ^H = ∇*∇ + 𝔚` (Weitzenböck),
`⟨∇*∇ν, W⟩ = ∇*∇⟨ν, W⟩` and `⟨𝔚ν, W⟩ = ⟨ν, 𝔚W⟩ = ⟨ν, Δ^HW⟩ = 0` (`dW = 0`, `d*W = -∗d∗W = -∗dW = 0`).
Proof plan without Weitzenböck: at `x`, a frame parallel at `x` (`Form4.exists_parallelAt`);
`CoreCodiff.codifferential_frame` (degrees 2, 3) and `Form4.mextDeriv_eq_alt_covForm` write
`Δ^Hν = -Σₐ∇²_{aa}ν + (Ricci-identity terms)`; the curvature terms pair with `W` to
`Σ R(eₐ,e_b)·W = 0` because `∇W = 0` implies `R(u,v)·W = 0` (`Form4.secondCov_sub_swap_apply`
applied to `W`); `⟨∇²_{aa}ν, W⟩ = ∇²_{aa}⟨ν, W⟩` (`W` parallel), and on functions
`Σₐ∇²_{aa} = laplaceBeltrami` (`TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian`-type lemma) and
`hodgeLaplacian` of a 0-form is `-laplaceBeltrami`
(`TauCeti.SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami`). -/
theorem hodgeLaplacian_wedge_W (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (j : Fin 3) :
    TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
        (TauCeti.SmoothForm.wedge
          (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν)
          (Y.ah.W j)) =
      TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 0 + 4 = 4 by norm_num)
        (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
          (TauCeti.SmoothForm.wedge ν (Y.ah.W j))) :=
  WedgeW.hodgeLaplacian_wedge_W_aux Y ν j

/-- **Lemma S4 (pointwise on `Y`).** A 2-form with `∗(ν ∧ Wⱼ) = 0` for `j = 0, 1, 2` at `y`
is anti-self-dual at `y` (the map
`ν ↦ (∗(ν ∧ Wⱼ))ⱼ` has rank 3 and kills `Λ⁻`; `∗Wⱼ = Wⱼ`). Proof: `CoreFrame.adaptedBasis` at `y`
(negatively oriented: `vol_Y = -f⁰¹²³`), `Wⱼ` in it (`CoreFrame.exists_adaptedBasis`),
`Orientation.formHodgeStar` on basis 2-forms; six coordinates. -/
theorem asd_of_wedge_W (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (y : Y.ah.Y)
    (h : ∀ j, (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
      (TauCeti.SmoothForm.wedge ν (Y.ah.W j))).val y ![] = 0) :
    (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν).val y =
      -ν.val y :=
  CoreStep2Aux.asd_of_wedge_W_pt Y ν y h

/-- **Lemma S5 (assembly of S3, S4 with `CoreHodgeN`).** A smooth harmonic 2-form on `N`
with decay has anti-self-dual slices.
Proof: `uⱼ(x, y) = ∗_Y(ζ|_{x} ∧ Wⱼ)` (as a 0-form; `sliceS`). Regularity: `∧Wⱼ` and `∗_Y` are
`x`-independent pointwise linear maps, so `CoreHodgeN.slice_contDiff_xD` gives `C^∞` in `x` and
`Σⱼ∂ⱼ²uⱼ = ∗(Σ∂²ζ|_Y ∧ W)`; `C²` in `y` from smoothness of `sliceS … x` (Tau Ceti
`SmoothForm.hodgeStar`, `SmoothForm.wedge` are smooth; `isSmoothForm_ofFunction_iff`); joint
continuity as in `CoreHodgeN.slice_inner_continuous`. Equation: `CoreHodgeN.slice_laplacianN2`
(`Σ∂²ζ|_Y = Δ^H(ζ|_Y)`) and `hodgeLaplacian_wedge_W` give `prodLaplacian uⱼ = 0`
(`hodgeLaplacian` of a 0-form is `-laplaceBeltrami`). Decay: `|uⱼ| ≤ K|ζ|_{φ_N}` (pointwise, as
`CoreHodgeN.slice_inner_le`, `|Wⱼ| = √2`). `prodHarmonic_eq_zero` gives `uⱼ = 0`, then
`asd_of_wedge_W` and `sliceS_val`. -/
theorem harmonic2_slice_asd {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (hΔ : laplacianN2 Y ζ = 0) {C δ : ℝ} (hδ : δ < 0)
    (hdec : ∀ p, formNorm (phiN Y p) (ζ p) ≤ C * (1 + Y.ah.r p.2) ^ δ) (x : E3) :
    TauCeti.RoughForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num) (sliceY Y ζ x) =
      -sliceY Y ζ x :=
  CoreStep2Aux.harm2_slice_asd_of Y (hodgeLaplacian_wedge_W Y)
    (fun ν y h => asd_of_wedge_W Y ν y h) hζ hΔ hδ hdec x

/-- **Lemma S6 (like `CoreHodgeN.harmonic1_slice_eq_zero`).** A smooth harmonic 3-form on
`N` with decay has zero slices. Proof: `β x = ∗_Y(ζ|_{x})` (1-forms on `Y`, `SmoothForm.hodgeStar`
of `sliceS`); `∗_Y` commutes with `Δ^H_Y` (Tau Ceti `SmoothForm.hodgeStar_hodgeLaplacian`) and with
`∂ₓ` (pointwise linear, `x`-independent), so `CoreHodgeN.slice_laplacianN3` gives the hypothesis
`heq` of `CoreVector.prodHodgeHarmonic1_eq_zero`; regularity and decay as in
`harmonic1_slice_eq_zero` (`∗_Y` is an isometry: `alternatingFormInner` preserved,
`Orientation.formHodgeStar` isometry lemmas); then `∗_Y` injective. -/
theorem harmonic3_slice_eq_zero {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (hΔ : laplacianN3 Y ζ = 0) {C δ : ℝ} (hδ : δ < 0)
    (hdec : ∀ p, formNorm (phiN Y p) (ζ p) ≤ C * (1 + Y.ah.r p.2) ^ δ) (x : E3) :
    sliceY Y ζ x = 0 :=
  CoreStep2Aux.harm3_slice_zero Y hζ hΔ hδ hdec x

/-! ### Assembly from the lemmas -/

/-- `d*` of the zero form. -/
theorem codiffN_zero {k l : ℕ} (h1 : k + 1 + l = Module.finrank ℝ E7)
    (h2 : l + 1 + k = Module.finrank ℝ E7) :
    codiffN Y h1 h2 (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)) = 0 := by
  have hs : starN Y h1 (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)) = 0 := by
    funext q
    exact CorePi7.starφ_zero' (atPoint (phiN Y) q) h1
  funext q
  have e1 : codiffN Y h1 h2 (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)) q =
      ((-1 : ℝ) ^ (k + 1)) • starφ (atPoint (phiN Y) q) h2
        (atPoint (TauCeti.mextDeriv (starN Y h1 (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1))))
          q) := rfl
  rw [e1, hs, TauCeti.mextDeriv_zero]
  have hz : ∀ m : ℕ, atPoint (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ m) q = 0 := fun _ => rfl
  rw [hz, CorePi7.starφ_zero', smul_zero]
  rfl

/-- Contraction of the zero form. -/
theorem contractX_zero {k : ℕ} (i : Fin 3) :
    contractX Y i (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)) = 0 := by
  funext q
  show ((0 : Alt (k + 1)).curryLeft (Xv i) : Alt k) = 0
  rw [ContinuousAlternatingMap.curryLeft_zero]
  rfl

set_option maxRecDepth 8000 in
/-- Under the hypotheses of `core_step2`, `d*η = 0` (`𝖲η = -η`). -/
theorem codiffN3_eq_zero {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hker : IsKernelDT0 (phiN Y) η)
    (h1 : ∀ p, transport3 (phiN Y p) pi1 (η p) = 0)
    (h7 : ∀ p, transport3 (phiN Y p) pi7 (η p) = 0) : codiffN3 Y η = 0 := by
  set F : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4 :=
    fun y => starφ (phiN Y y) three_add_four (opSφ (phiN Y y) (η y)) with hF
  have hs : starN Y (fr7 rfl : 3 + 4 = Module.finrank ℝ E7) η = -F := by
    funext q
    show starφ (atPoint (phiN Y) q) _ (atPoint η q) =
      -starφ (atPoint (phiN Y) q) three_add_four (opSφ (atPoint (phiN Y) q) (atPoint η q))
    rw [opSφ_eq_neg Y η q (h1 q) (h7 q), CorePi7.starφ_neg', neg_neg]
  have e : TauCeti.mextDeriv (starN Y (fr7 rfl : 3 + 4 = Module.finrank ℝ E7) η) = 0 := by
    rw [hs]
    refine (TauCeti.mextDeriv_neg F).trans ?_
    have : TauCeti.mextDeriv F = 0 := funext hker.2.1
    rw [this, neg_zero]
  funext q
  have e1 : codiffN3 Y η q = ((-1 : ℝ) ^ (2 + 1)) • starφ (atPoint (phiN Y) q) (fr7 rfl)
      (atPoint (TauCeti.mextDeriv (starN Y (fr7 rfl : 3 + 4 = Module.finrank ℝ E7) η)) q) := rfl
  rw [e1, e]
  have hz : ∀ m : ℕ, atPoint (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ m) q = 0 := fun _ => rfl
  rw [hz, CorePi7.starφ_zero', smul_zero]
  rfl

/-- Under the hypotheses of `core_step2`, `Δ_Nη = 0`. -/
theorem laplacianN3_eq_zero {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3} (hker : IsKernelDT0 (phiN Y) η)
    (h1 : ∀ p, transport3 (phiN Y p) pi1 (η p) = 0)
    (h7 : ∀ p, transport3 (phiN Y p) pi7 (η p) = 0) : laplacianN3 Y η = 0 := by
  have hd : TauCeti.mextDeriv η = 0 := funext hker.1
  unfold laplacianN3
  rw [hd, codiffN3_eq_zero Y hker h1 h7]
  simp only [codiffN4]
  rw [codiffN_zero, TauCeti.mextDeriv_zero, add_zero]

/-- `CoreKernel.core_step2` from the lemmas (identical statement). -/
theorem core_step2' {δ C : ℝ} (hδ : δ < 0) {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hker : IsKernelDT0 (phiN Y) η)
    (hdecay : ∀ p, formNorm (phiN Y p) (η p) ≤ C * (1 + Y.ah.r p.2) ^ δ)
    (h1 : ∀ p, transport3 (phiN Y p) pi1 (η p) = 0)
    (h7 : ∀ p, transport3 (phiN Y p) pi7 (η p) = 0) :
    (∀ p, atPoint η p ![Xv 0, Xv 1, Xv 2] = 0) ∧
      (∀ i j x, sliceY Y (contractX Y j (contractX Y i η)) x = 0) ∧
      (∀ x, sliceY Y η x = 0) ∧
      ∀ i x, TauCeti.RoughForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num)
        (sliceY Y (contractX Y i η) x) = -sliceY Y (contractX Y i η) x := by
  have hΔ := laplacianN3_eq_zero Y hker h1 h7
  have s1 : ∀ i, TauCeti.IsSmoothForm 𝓘₇ ∞ (contractX Y i η) := fun i => contractX_smooth Y hη i
  have s2 : ∀ i j, TauCeti.IsSmoothForm 𝓘₇ ∞ (contractX Y j (contractX Y i η)) :=
    fun i j => contractX_smooth Y (s1 i) j
  have Δ1 : ∀ i, laplacianN2 Y (contractX Y i η) = 0 := fun i => by
    rw [← contractX_laplacianN3 Y hη i, hΔ, contractX_zero]
  have Δ2 : ∀ i j, laplacianN1 Y (contractX Y j (contractX Y i η)) = 0 := fun i j => by
    rw [← contractX_laplacianN2 Y (s1 i) j, Δ1 i, contractX_zero]
  have d1 : ∀ i p, formNorm (phiN Y p) (contractX Y i η p) ≤ C * (1 + Y.ah.r p.2) ^ δ :=
    fun i p => (formNorm_contractX_le Y η i p).trans (hdecay p)
  have d2 : ∀ i j p, formNorm (phiN Y p) (contractX Y j (contractX Y i η) p) ≤
      C * (1 + Y.ah.r p.2) ^ δ :=
    fun i j p => (formNorm_contractX_le Y _ j p).trans (d1 i p)
  refine ⟨?_, fun i j x => harmonic1_slice_eq_zero Y (s2 i j) (Δ2 i j) hδ (d2 i j) x,
    fun x => harmonic3_slice_eq_zero Y hη hΔ hδ hdecay x,
    fun i x => harmonic2_slice_asd Y (s1 i) (Δ1 i) hδ (d1 i) x⟩
  -- the scalar component `a = η(X₀, X₁, X₂)`
  set α := contractX Y 1 (contractX Y 0 η) with hα
  have he : contractX Y 2 α =
      TauCeti.RoughForm.ofFunction 𝓘₇ (fun q => atPoint η q ![Xv 0, Xv 1, Xv 2]) := by
    rw [contractX_one_eq Y α 2]
    rfl
  have hs : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.ofFunction 𝓘₇ (fun q => atPoint η q ![Xv 0, Xv 1, Xv 2])) := by
    rw [← he]; exact contractX_smooth Y (s2 0 1) 2
  refine harmonic0_eq_zero Y (TauCeti.isSmoothForm_ofFunction_iff.mp hs) ?_ (C := C) hδ ?_
  · rw [← he, ← contractX_laplacianN1 Y (s2 0 1) 2, Δ2 0 1, contractX_zero]
  · intro p
    have h0 := abs_le_formNorm_zero Y (contractX Y 2 α) p
    have h3 := formNorm_contractX_le Y α 2 p
    have e : contractX Y 2 α p ![] = atPoint η p ![Xv 0, Xv 1, Xv 2] := by
      rw [he]; rfl
    rw [e] at h0
    linarith [d2 0 1 p]

end CoreStep2
end Existence
end EinsteinSmallDiameter
