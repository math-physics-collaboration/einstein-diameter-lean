import EinsteinSmallDiameter.Existence.CoreStep3Aux3
import EinsteinSmallDiameter.Existence.CoreStep2
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay

/-!
# Decomposition of `CoreKernel.core_step3` (Step 3 of the core Liouville proposition)

`core_step3'` is used in `CoreLiouville.prop_core`.

Plan. Here `η = Σ dxⁱ ∧ νᵢ` with `νᵢ` anti-self-dual (`a = b = c = 0`), so `η ∈ Λ³₂₇`
(`pi1_pi7_zero_of_asd`) and, as in Step 2, `dη = 0`, `d*η = 0`, `Δ_Nη = 0`. Then
* `d_Yνᵢ = (∂ᵢη)|_Y = ∂ᵢ c = 0` (`step3_closed`, Cartan),
* `d*_Yνᵢ = (d*ι_{Xᵢ}η)|_Y + Σⱼ ∂ⱼ b_{ji} = 0` (`step3_coclosed`, `CoreHodgeN.slice_codiffN`),
* so `Δ^H_Yνᵢ(x) = 0` and `Σⱼ∂ⱼ²νᵢ = 0` (`step3_harmonic_x`, `CoreHodgeN.slice_laplacianN2`):
  for fixed `y` and tangent arguments, `x ↦ νᵢ(x)_y(v, w)` is a bounded harmonic function on `ℝ³`
  (`step3_bounded`), constant by Liouville (`liouville_R3`).
No first-order relations `∂ⱼνᵢ = ∂ᵢνⱼ` are needed.
-/

open scoped ContDiff Manifold Topology
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep3

open Construction CoreProduct CoreHodgeN

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-! ### Lemmas -/

/-- **Lemma T1 (pointwise G₂ algebra).** A 3-form at `p` whose components `a`, `b`, `c`
vanish and whose `νᵢ` are anti-self-dual lies in `Λ³₂₇`. Proof: `CoreFrame.transport_phiN` (`π₁`, `π₇` transported by the
adapted map); in adapted coordinates `η = Σ dxⁱ ∧ νᵢ` (`CoreKernelAux.eq_zero_of_basis_components`
-type expansion), `νᵢ ⊥ Wⱼ` (anti-self-dual vs self-dual), and `φ_N`, `ι_Zψ_N` have no
`dxⁱ ∧ Λ⁻_Y` part (table of `CoreFrame`): `⟨η, φ⟩ = 0`, `⟨η, ι_Zψ⟩ = 0`. -/
theorem pi1_pi7_zero_of_asd (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : (E3 × Y.ah.Y))
    (hA : atPoint η p ![Xv 0, Xv 1, Xv 2] = 0)
    (hB : ∀ i j, sliceY Y (contractX Y j (contractX Y i η)) p.1 p.2 = 0)
    (hC : sliceY Y η p.1 p.2 = 0)
    (hasd : ∀ i, TauCeti.RoughForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num)
        (sliceY Y (contractX Y i η) p.1) p.2 = -sliceY Y (contractX Y i η) p.1 p.2) :
    transport3 (phiN Y p) pi1 (η p) = 0 ∧ transport3 (phiN Y p) pi7 (η p) = 0 :=
  CoreStep3Aux.pi_zero Y η p hA hB hC hasd

/-- The slices of `∂ᵢη` vanish when the slices of `η` do. -/
theorem step3_xD_slice_zero {k : ℕ} {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hC : ∀ x, sliceY Y η x = 0) (i : Fin 3) (x : E3) :
    sliceY Y (xD Y i η) x = 0 := by
  funext y
  ext w
  obtain ⟨_, h2⟩ := slice_contDiff_xD Y hη y w
  rw [← h2 x i]
  have : (fun x' => sliceY Y η x' y w) = fun _ => 0 := by
    funext x'; rw [hC x']; rfl
  rw [this]
  simp

/-- **Lemma T2.** `d_Yνᵢ = 0`. Proof: `TauCeti.SmoothForm` coercion of `mextDerivₗ`
(value `mextDeriv` of the value), `sliceS_val`, `CoreProduct.mextDeriv_sliceY`; Cartan
(`CoreHodgeN.xD_eq_cartan`): `d ι_{Xᵢ}η = ∂ᵢη - ι_{Xᵢ}dη = ∂ᵢη`; the slice of `∂ᵢη` is the
`x`-derivative of the slices of `η` (`CoreHodgeN.slice_contDiff_xD`), which vanish identically. -/
theorem step3_closed {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3} (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η)
    (hd : ∀ p, atPoint (TauCeti.mextDeriv η) p = 0) (hC : ∀ x, sliceY Y η x = 0) (i : Fin 3)
    (x : E3) : TauCeti.mextDerivₗ 𝓘₄ 2 (sliceS Y (contractX_smooth Y hη i) x) = 0 := by
  apply Subtype.ext
  show TauCeti.mextDeriv (sliceS Y (contractX_smooth Y hη i) x).val = 0
  rw [sliceS_val, mextDeriv_sliceY Y (contractX_smooth Y hη i)]
  have hd' : TauCeti.mextDeriv η = 0 := funext hd
  have hc := xD_eq_cartan Y hη i
  have h0 : contractX Y i (TauCeti.mextDeriv η) = 0 := by
    rw [hd']; exact CoreStep2.contractX_zero Y i
  rw [h0, zero_add] at hc
  rw [← hc]
  exact step3_xD_slice_zero Y hη hC i x

set_option maxRecDepth 8000 in
/-- **Lemma T3.** `d*_Yνᵢ = 0`. Proof: `CoreHodgeN.contractX_codiffN`
(`d*ι_{Xᵢ}η = -ι_{Xᵢ}d*η = 0`), `CoreHodgeN.slice_codiffN` for `ι_{Xᵢ}η`: the terms
`(∂ⱼ ι_{Xⱼ}ι_{Xᵢ}η)|_Y` are `x`-derivatives of the slices `b_{ij}`, which vanish identically
(`slice_contDiff_xD`, `xD_contractX`). -/
theorem step3_coclosed {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3} (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η)
    (hcod : codiffN3 Y η = 0) (hB : ∀ i j x, sliceY Y (contractX Y j (contractX Y i η)) x = 0)
    (i : Fin 3) (x : E3) :
    TauCeti.SmoothForm.codifferential Y.ah.orientation (show 1 + 1 + 2 = 4 by norm_num)
      (sliceS Y (contractX_smooth Y hη i) x) = 0 := by
  have hs := contractX_smooth Y hη i
  have h1 : codiffN Y (k := 1) (l := 5) (fr7 rfl) (fr7 rfl) (contractX Y i η) = 0 := by
    have := contractX_codiffN (k := 1) (l := 4) Y (fr7 rfl) (fr7 rfl) (fr7 rfl) (fr7 rfl) hη i
    have e : codiffN Y (k := 2) (l := 4) (fr7 rfl) (fr7 rfl) η = 0 := hcod
    rw [e, CoreStep2.contractX_zero] at this
    exact neg_eq_zero.mp this.symm
  apply Subtype.ext
  funext y
  ext w
  have := slice_codiffN (k := 1) (l := 5) (m := 2) Y (fr7 rfl) (fr7 rfl) (by norm_num) hs x y w
  rw [h1] at this
  have hz : ∀ j, sliceY Y (xD Y j (contractX Y j (contractX Y i η))) x y w = 0 := fun j => by
    rw [step3_xD_slice_zero Y (contractX_smooth Y hs j) (hB i j) j x]; rfl
  simp only [hz, Finset.sum_const_zero, neg_zero, zero_add] at this
  have h0 : sliceY Y (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1) x y w = 0 := rfl
  rw [h0] at this
  exact this.symm

set_option maxRecDepth 8000 in
/-- **Lemma T4.** `x ↦ νᵢ(x)` is harmonic on `ℝ³`. Proof:
`CoreHodgeN.slice_laplacianN2` with `Δ_N(ι_{Xᵢ}η) = ι_{Xᵢ}Δ_Nη = 0` (`contractX_laplacianN3`);
`Δ^H_Y = d*d + dd*` (`TauCeti.SmoothForm.hodgeLaplacian_add_one_add_one`) vanishes on `νᵢ(x)` by
`step3_closed`, `step3_coclosed`. -/
theorem step3_harmonic_x {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3} (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η)
    (hΔ : laplacianN3 Y η = 0) (i : Fin 3)
    (hcl : ∀ x, TauCeti.mextDerivₗ 𝓘₄ 2 (sliceS Y (contractX_smooth Y hη i) x) = 0)
    (hco : ∀ x, TauCeti.SmoothForm.codifferential Y.ah.orientation (show 1 + 1 + 2 = 4 by norm_num)
      (sliceS Y (contractX_smooth Y hη i) x) = 0)
    (x : E3) (y : Y.ah.Y) (w : Fin 2 → TangentSpace 𝓘₄ y) :
    ∑ j, iteratedFDeriv ℝ 2 (fun x' => sliceY Y (contractX Y i η) x' y w) x
      ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] = 0 := by
  have hs := contractX_smooth Y hη i
  have h := slice_laplacianN2 Y hs x y w
  have e : laplacianN2 Y (contractX Y i η) = 0 := by
    rw [← contractX_laplacianN3 Y hη i, hΔ]; exact CoreStep2.contractX_zero Y i
  have hH : TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 2 + 2 = 4 by norm_num)
      (sliceS Y hs x) = 0 := by
    rw [TauCeti.SmoothForm.hodgeLaplacian_add_one_add_one Y.ah.orientation
      (k := 1) (l := 1) (show 1 + 1 + (1 + 1) = 4 by norm_num) (show 1 + 1 + 1 + 1 = 4 by norm_num)]
    rw [hcl x, hco x]
    simp
  rw [e, hH] at h
  have h0 : sliceY Y (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2) x y w = 0 := rfl
  rw [h0] at h
  have h1 : ((0 : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2).val y) w = 0 := rfl
  rw [h1] at h
  linarith

/-- **Lemma T5.** The components are bounded in `x` (for fixed `y`, `w`).
Proof: `|ζ_q(incYL w₀, incYL w₁)| ≤ ‖A⁻¹^*ζ_q‖ ‖A incYL w₀‖ ‖A incYL w₁‖` with `A` the frame and
`‖A incYL w‖` independent of `x` (`phiN_indep_x`); `formNorm (ι_{Xᵢ}η) ≤ formNorm η ≤ C(1+r)^δ ≤ |C|`
(`δ < 0`, `r ≥ 0`). -/
theorem step3_bounded {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3} {C δ : ℝ} (hδ : δ < 0)
    (hdecay : ∀ p, formNorm (phiN Y p) (η p) ≤ C * (1 + Y.ah.r p.2) ^ δ) (i : Fin 3)
    (y : Y.ah.Y) (w : Fin 2 → TangentSpace 𝓘₄ y) :
    ∃ B : ℝ, ∀ x, |sliceY Y (contractX Y i η) x y w| ≤ B := by
  set A : E7 →L[ℝ] E7 := ((frame (phiN Y (0, y)) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) with hA
  refine ⟨|C| * ∏ a, ‖A (incYL (w a))‖, fun x => ?_⟩
  have hr : (1 + Y.ah.r y) ^ δ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Y.ah.r_nonneg y]) hδ.le
  have hr0 : 0 ≤ (1 + Y.ah.r y) ^ δ := Real.rpow_nonneg (by linarith [Y.ah.r_nonneg y]) _
  have hf : formNorm (phiN Y (x, y)) (contractX Y i η (x, y)) ≤ |C| := by
    refine ((formNorm_contractX_le Y η i (x, y)).trans (hdecay (x, y))).trans ?_
    calc C * (1 + Y.ah.r y) ^ δ ≤ |C| * (1 + Y.ah.r y) ^ δ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hr0
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hr (abs_nonneg C)
      _ = |C| := mul_one _
  have hphi : phiN Y (x, y) = phiN Y (0, y) := phiN_indep_x Y 0 x y
  set ζ := contractX Y i η (x, y) with hζ
  set P := pullAlt (((frame (phiN Y (x, y))).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ with hP
  have e : sliceY Y (contractX Y i η) x y w = P (fun a => A (incYL (w a))) := by
    rw [hP, hphi]
    have key : ∀ (ζ' : Alt 2) (v : Fin 2 → E7),
        (pullAlt (((frame (phiN Y (0, y))).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ')
          (fun a => A (v a)) = ζ' v := by
      intro ζ' v
      rw [pullAlt_apply]
      congr 1
      funext a
      simp [hA]
    exact (key (contractX Y i η (x, y)) (fun a => incYL (w a))).symm
  rw [e]
  refine (P.le_opNorm _).trans ?_
  have : ‖P‖ ≤ |C| := hf
  calc ‖P‖ * ∏ a, ‖A (incYL (w a))‖ ≤ |C| * ∏ a, ‖A (incYL (w a))‖ :=
        mul_le_mul_of_nonneg_right this (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := rfl

/-- **Lemma T6.** Liouville on `ℝ³`: a smooth bounded function with `Σⱼ∂ⱼ²f = 0` is
constant. Proof: `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis` (standard basis)
turns the hypothesis into `Δf = 0`; Tau Ceti
`InnerProductSpace.HarmonicOnNhd.exists_const_forall_eq_of_bounded`. -/
theorem liouville_R3 {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hΔ : ∀ x, ∑ j, iteratedFDeriv ℝ 2 f x
      ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] = 0)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) : ∀ x, f x = f 0 := by
  have hL : Laplacian.laplacian f = 0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
    funext x
    simpa using hΔ x
  have hh : InnerProductSpace.HarmonicOnNhd f univ := fun x _ =>
    ⟨(hf.of_le (by norm_cast)).contDiffAt, by rw [hL]⟩
  obtain ⟨c, hc⟩ := hh.exists_const_forall_eq_of_bounded (by
    refine (Metric.isBounded_Icc (-B) B).subset ?_
    rintro _ ⟨x, rfl⟩
    exact abs_le.mp (hB x))
  intro x; rw [hc x, hc 0]

/-! ### Assembly from the lemmas -/

set_option maxRecDepth 10000 in
/-- `CoreKernel.core_step3` from the lemmas (identical statement). -/
theorem core_step3' {δ C : ℝ} (hδ : δ < 0) {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hker : IsKernelDT0 (phiN Y) η)
    (hdecay : ∀ p, formNorm (phiN Y p) (η p) ≤ C * (1 + Y.ah.r p.2) ^ δ)
    (hasd : ∀ i x, TauCeti.RoughForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num)
        (sliceY Y (contractX Y i η) x) = -sliceY Y (contractX Y i η) x)
    (hrest : (∀ p, atPoint η p ![Xv 0, Xv 1, Xv 2] = 0) ∧
      (∀ i j x, sliceY Y (contractX Y j (contractX Y i η)) x = 0) ∧ (∀ x, sliceY Y η x = 0))
    (i : Fin 3) :
    ∃ (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (C' : ℝ),
      TauCeti.mextDerivₗ 𝓘₄ 2 ν = 0 ∧
      TauCeti.SmoothForm.codifferential Y.ah.orientation (show 1 + 1 + 2 = 4 by norm_num) ν = 0 ∧
      TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν = -ν ∧
      (∀ y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (ν.val y) (ν.val y) ≤
        (C' * (1 + Y.ah.r y) ^ δ) ^ 2) ∧
      ∀ x, sliceY Y (contractX Y i η) x = (ν : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ 2) := by
  obtain ⟨hA, hB, hC⟩ := hrest
  have h17 : ∀ p, transport3 (phiN Y p) pi1 (η p) = 0 ∧ transport3 (phiN Y p) pi7 (η p) = 0 :=
    fun p => pi1_pi7_zero_of_asd Y η p (hA p) (fun i j => by rw [hB i j p.1]; rfl)
      (by rw [hC p.1]; rfl) (fun i => congrFun (hasd i p.1) p.2)
  have hΔ := CoreStep2.laplacianN3_eq_zero Y hker (fun p => (h17 p).1) (fun p => (h17 p).2)
  have hcod := CoreStep2.codiffN3_eq_zero Y hker (fun p => (h17 p).1) (fun p => (h17 p).2)
  have hcl := step3_closed Y hη hker.1 hC i
  have hco := step3_coclosed Y hη hcod hB i
  have hs := contractX_smooth Y hη i
  obtain ⟨K, hK0, hK⟩ := slice_inner_le Y 2
  refine ⟨sliceS Y hs 0, K * C, hcl 0, hco 0, ?_, ?_, ?_⟩
  · apply Subtype.ext
    show TauCeti.RoughForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num) (sliceS Y hs 0).val = -(sliceS Y hs 0).val
    rw [sliceS_val]
    exact hasd i 0
  · intro y
    rw [sliceS_val]
    refine (hK _ 0 y).trans ?_
    have h0 : 0 ≤ K * formNorm (phiN Y (0, y)) (contractX Y i η (0, y)) :=
      mul_nonneg hK0 (norm_nonneg _)
    have h1 : K * formNorm (phiN Y (0, y)) (contractX Y i η (0, y)) ≤
        K * C * (1 + Y.ah.r y) ^ δ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((formNorm_contractX_le Y η i (0, y)).trans (hdecay (0, y))) hK0
    exact pow_le_pow_left₀ h0 h1 2
  · intro x
    rw [sliceS_val]
    funext y
    ext w
    obtain ⟨B, hBd⟩ := step3_bounded Y hδ hdecay i y w
    exact liouville_R3 (slice_contDiff_xD Y hs y w).1
      (fun x => step3_harmonic_x Y hη hΔ i hcl hco x y w) hBd x

end CoreStep3
end Existence
end EinsteinSmallDiameter
