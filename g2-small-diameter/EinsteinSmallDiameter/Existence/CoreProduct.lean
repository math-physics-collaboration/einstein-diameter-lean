import EinsteinSmallDiameter.Existence.CoreModelForm
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
import EinsteinSmallDiameter.Construction.Core

/-!
# Calculus on the product `ℝ³ × Y` in the `E7` charts (bridge B1-B2 of the core Liouville proposition)

The chart of `ℝ³ × Y` at `(x, y)` is `e37 ∘ (id × chartAt y)` (`Construction/CoreModel.lean`), so a
tangent vector of `N = ℝ³ × Y` is `e37 (ξ, v)` with `ξ ∈ ℝ³` and `v ∈ T_yY = E4`. We use the
constant coordinate vectors `Xᵢ = e37 (eᵢ, 0)` and the inclusion `ι v = e37 (0, v)`.

Tools (all for arbitrary degree):
* `CoreProduct.contractX i ζ` = `ι_{Xᵢ} ζ` (pointwise `curryLeft`), `CoreProduct.sliceY ζ x` = the
  restriction of `ζ` to the slice `{x} × Y` (a form on `Y`), `CoreProduct.xDeriv i ζ` = `∂_{xᵢ} ζ`.
* Lemmas: `mfderiv_incl`, `sliceY_eq_mpullback`, `mextDeriv_sliceY` (`d_Y ∘ slice = slice ∘ d`),
  `contractX_mextDeriv` (Cartan's formula `ι_X d + d ι_X = ∂ₓ` for the coordinate field `Xᵢ`).
With these, every component of `dζ` is a combination of `∂ₓ` and `d_Y` of components of `ζ`.
-/

open scoped ContDiff Manifold Topology
open Set

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreProduct

open Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The constant coordinate vector `Xᵢ = e37 (eᵢ, 0)` of the `ℝ³` factor. -/
noncomputable def Xv (i : Fin 3) : E7 := e37 (EuclideanSpace.single i 1, 0)

/-- The inclusion `ι : E4 → E7`, `v ↦ e37 (0, v)` (tangent vectors of the `Y` factor). -/
noncomputable def incYL : E4 →L[ℝ] E7 :=
  (e37 : E3 × E4 →L[ℝ] E7).comp (ContinuousLinearMap.inr ℝ E3 E4)

variable (Y : CoreY)

/-- The interior product `ι_{Xᵢ} ζ` of a `(k+1)`-form on `ℝ³ × Y` with the coordinate field `Xᵢ`. -/
noncomputable def contractX {k : ℕ} (i : Fin 3) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)) :
    TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k :=
  fun q => ((atPoint ζ q : Alt (k + 1)).curryLeft (Xv i) : Alt k)

/-- The restriction of a `k`-form on `ℝ³ × Y` to the slice `{x} × Y`, as a `k`-form on `Y`:
`(sliceY ζ x)_y (v₁,…,v_k) = ζ_{(x,y)} (ιv₁,…,ιv_k)`. -/
noncomputable def sliceY {k : ℕ} (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) (x : E3) :
    TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ k :=
  fun y => ((atPoint ζ (x, y) : Alt k).compContinuousLinearMap incYL : E4 [⋀^Fin k]→L[ℝ] ℝ)

/-- The `xᵢ`-derivative of a form on `ℝ³ × Y`, value by value (the charts at `(x, y)` and
`(x + t eᵢ, y)` have the same tangent coordinates, so this is the Lie derivative along `Xᵢ`). -/
noncomputable def xDeriv {k : ℕ} (i : Fin 3) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k)
    (q : E3 × Y.ah.Y) : Alt k :=
  deriv (fun t : ℝ => atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2)) 0

/-- The inclusion `y ↦ (x, y)` of a slice. -/
def incl (x : E3) : Y.ah.Y → E3 × Y.ah.Y := fun y => (x, y)

/-- general: smoothness into the product charts gives smoothness into the `E7` charts. -/
theorem contMDiff_into_aux {N : Type*} [TopologicalSpace N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H N]
    (Y : CoreY) (f : N → E3 × Y.ah.Y)
    (key : ContMDiff J ((𝓘(ℝ, E3)).prod 𝓘(ℝ, E4)) ∞ f) :
    ContMDiff J 𝓘₇ ∞ f := by
  have h : letI := Φ37.toHomeomorph.chartedSpaceComp (E3 × Y.ah.Y)
      ContMDiff J 𝓘₇ ∞ f := by
    letI := Φ37.toHomeomorph.chartedSpaceComp (E3 × Y.ah.Y)
    let D := Φ37.chartedSpaceCompDiffeomorph (E3 × Y.ah.Y)
    exact D.symm.contMDiff.comp key
  rw [← coreChartedSpace_eq] at h
  exact h

theorem contMDiff_incl_aux (Y : CoreY) (x : E3) :
    ContMDiff 𝓘₄ 𝓘₇ ∞ (incl Y x) :=
  contMDiff_into_aux Y _ (contMDiff_const.prodMk contMDiff_id)

theorem contMDiff_slx_aux (Y : CoreY) (y : Y.ah.Y) :
    ContMDiff 𝓘(ℝ, E3) 𝓘₇ ∞ (fun x : E3 => (x, y)) :=
  contMDiff_into_aux Y _ (contMDiff_id.prodMk contMDiff_const)

/-- **Lemma.** The derivative of the slice inclusion is `ι`:
`mfderiv (y ↦ (x, y)) y v = e37 (0, v)`.
Proof: as `ModelAmendments.mfderiv_sndCore` / `CoreModelForm.coreN_mfderiv_snd`: the map written in
the charts is `z ↦ e37 (x, chartAt y ((chartAt y).symm z))`, equal near `chartAt y y` to
`z ↦ e37 (x, z)` (`(chartAt E4 y).right_inv` on the chart target, `extChartAt_comp` for the
composed atlas, `coreN_e37_chart_symm`), whose derivative is `incYL`. -/
theorem mfderiv_incl (x : E3) (y : Y.ah.Y) (v : E4) :
    mfderiv 𝓘₄ 𝓘₇ (incl Y x) y v = incYL v := by
  have hc : ContinuousAt (incl Y x) y := (contMDiff_incl_aux Y x).continuous.continuousAt
  have h : HasMFDerivAt 𝓘₄ 𝓘₇ (incl Y x) y incYL := by
    refine ⟨hc, ?_⟩
    have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × Y.ah.Y) (H := E7) (incl Y x y)
    have hw : ∀ z : E4, writtenInExtChartAt 𝓘₄ 𝓘₇ y (incl Y x) z =
        e37 (x, chartAt E4 y ((chartAt E4 y).symm z)) := by
      intro z
      simp only [writtenInExtChartAt, Function.comp]
      rw [hq]
      simp [incl]
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
    have hg : HasFDerivAt (fun z : E4 => e37 (x, z)) incYL (extChartAt 𝓘₄ y y) := by
      have h1 : HasFDerivAt (fun z : E4 => ((x, z) : E3 × E4)) (ContinuousLinearMap.inr ℝ E3 E4) (extChartAt 𝓘₄ y y) :=
        (hasFDerivAt_const x _).prodMk (hasFDerivAt_id _)
      exact (e37 : E3 × E4 →L[ℝ] E7).hasFDerivAt.comp _ h1
    have hopen : IsOpen (chartAt E4 y).target := (chartAt E4 y).open_target
    have hmem : extChartAt 𝓘₄ y y ∈ (chartAt E4 y).target := by
      simpa [extChartAt] using (chartAt E4 y).map_source (mem_chart_source E4 y)
    refine (hg.congr_of_eventuallyEq ?_)
    filter_upwards [hopen.mem_nhds (by simpa [extChartAt] using hmem)] with z hz
    rw [hw z]
    simp [extChartAt]
    exact (chartAt E4 y).right_inv hz
  rw [h.mfderiv]
  rfl

/-- **Lemma (from `mfderiv_incl`).** The slice is the pull-back by the inclusion.
Proof: `funext y; ext v`; `TauCeti.mpullback_apply`; `mfderiv_incl`. -/
theorem sliceY_eq_mpullback {k : ℕ} (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) (x : E3) :
    sliceY Y ζ x = TauCeti.mpullback 𝓘₄ 𝓘₇ (incl Y x) ζ := by
  funext y
  ext v
  rw [TauCeti.mpullback_apply]
  show (atPoint ζ (x, y) : Alt k) (fun i => incYL (v i)) = _
  congr 1
  funext i
  exact (mfderiv_incl Y x y (v i)).symm

/-- **Lemma (from `sliceY_eq_mpullback`).** `d_Y` commutes with slicing:
`d_Y (ζ|_{x} × Y) = (dζ)|_{x} × Y` for a `C¹` form `ζ` (`C^∞` here).
Proof: `sliceY_eq_mpullback` twice and Tau Ceti `TauCeti.mpullback_mextDeriv` (the inclusion is
smooth: `contMDiff_const.prodMk contMDiff_id`, transported to the composed atlas as in
`Construction.core_isManifold`; `IsSmoothForm 𝓘₇ ∞ ζ` gives the `C¹` hypothesis). -/
theorem mextDeriv_sliceY {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (x : E3) :
    TauCeti.mextDeriv (sliceY Y ζ x) = sliceY Y (TauCeti.mextDeriv ζ) x := by
  rw [sliceY_eq_mpullback, sliceY_eq_mpullback]
  exact (TauCeti.mpullback_mextDeriv ((contMDiff_incl_aux Y x).of_le (by simp))
    ((TauCeti.isSmoothForm_def 1 ζ).mpr (hζ.contMDiff.of_le (by simp)) |> fun h => ((TauCeti.isSmoothBundleForm_def 1 ζ).mpr h))).symm

theorem extChartAt_symm_cp (Y : CoreY) (q : E3 × Y.ah.Y) (z : E7) :
    (extChartAt 𝓘₇ q).symm z = ((e37.symm z).1, (chartAt E4 q.2).symm (e37.symm z).2) := by
  have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × Y.ah.Y) (H := E7) q
  rw [hq]
  simp [chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]
  erw [coreN_e37_chart_symm]
  rfl

theorem extChartAt_cp (Y : CoreY) (q : E3 × Y.ah.Y) (p : E3 × Y.ah.Y) :
    extChartAt 𝓘₇ q p = e37 (p.1, chartAt E4 q.2 p.2) := by
  have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × Y.ah.Y) (H := E7) q
  rw [hq]
  simp [chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]

theorem mem_extChartAt_target_cp (Y : CoreY) (q : E3 × Y.ah.Y) (z : E7) :
    z ∈ (extChartAt 𝓘₇ q).target ↔ (e37.symm z).2 ∈ (chartAt E4 q.2).target := by
  have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × Y.ah.Y) (H := E7) q
  rw [hq]
  simp [chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]
  erw [coreN_e37_chart_symm]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- transition map of the charts of `Y` at `q.2` and `y'`. -/
noncomputable def transG (Y : CoreY) (q2 y' : Y.ah.Y) : E4 → E4 :=
  fun w' => chartAt E4 y' ((chartAt E4 q2).symm w')

theorem differentiableAt_transG (Y : CoreY) (q2 : Y.ah.Y) (w : E4) (hw : w ∈ (chartAt E4 q2).target) :
    DifferentiableAt ℝ (transG Y q2 ((chartAt E4 q2).symm w)) w := by
  set y' := (chartAt E4 q2).symm w with hy'
  have h1 : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (extChartAt 𝓘₄ y') y' :=
    contMDiffAt_extChartAt' (by simp)
  have h2 : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (extChartAt 𝓘₄ q2).symm w := by
    refine ((contMDiffOn_extChartAt_symm (I := 𝓘₄) (n := ∞) q2).contMDiffAt ?_)
    exact (isOpen_extChartAt_target q2).mem_nhds (by simpa [extChartAt] using hw)
  have h3 : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (extChartAt 𝓘₄ y' ∘ (extChartAt 𝓘₄ q2).symm) w :=
    h1.comp w (by simpa [extChartAt] using h2) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have h4 : transG Y q2 y' = extChartAt 𝓘₄ y' ∘ (extChartAt 𝓘₄ q2).symm := by
    funext w'; simp [transG, extChartAt]
  rw [h4]
  exact (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt (by simp)

/-- The derivative of the inverse chart. -/
theorem mfderiv_chartSymm_cp (Y : CoreY) (q : E3 × Y.ah.Y) (z : E7)
    (hz : z ∈ (extChartAt 𝓘₇ q).target) (u : E7) :
    mfderiv 𝓘₇ 𝓘₇ (extChartAt 𝓘₇ q).symm z u =
      e37 ((e37.symm u).1,
        (fderiv ℝ (transG Y q.2 ((chartAt E4 q.2).symm (e37.symm z).2)) (e37.symm z).2)
          (e37.symm u).2) := by
  have hz' : (e37.symm z).2 ∈ (chartAt E4 q.2).target := (mem_extChartAt_target_cp Y q z).1 hz
  set w := (e37.symm z).2 with hw
  set y' := (chartAt E4 q.2).symm w with hy'
  set D := fderiv ℝ (transG Y q.2 y') w with hD
  have hdiff := differentiableAt_transG Y q.2 w hz'
  let L : E7 →L[ℝ] E7 := (e37 : E3 × E4 →L[ℝ] E7).comp
    ((ContinuousLinearMap.fst ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4) |>.prod
      (D.comp ((ContinuousLinearMap.snd ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4))))
  have hcont : ContinuousAt (extChartAt 𝓘₇ q).symm z :=
    (continuousOn_extChartAt_symm q).continuousAt ((isOpen_extChartAt_target q).mem_nhds hz)
  have h : HasMFDerivAt 𝓘₇ 𝓘₇ (extChartAt 𝓘₇ q).symm z L := by
    refine ⟨hcont, ?_⟩
    have hzy : (extChartAt 𝓘₇ q).symm z = (( e37.symm z).1, y') := by
      rw [extChartAt_symm_cp]
    have hw' : ∀ u : E7, writtenInExtChartAt 𝓘₇ 𝓘₇ z (extChartAt 𝓘₇ q).symm u =
        e37 ((e37.symm u).1, transG Y q.2 y' (e37.symm u).2) := by
      intro u
      simp only [writtenInExtChartAt, Function.comp]
      rw [extChartAt_cp, hzy, extChartAt_symm_cp]
      simp [transG, extChartAt_model_space_eq_id]
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
    have hfun : writtenInExtChartAt 𝓘₇ 𝓘₇ z (extChartAt 𝓘₇ q).symm =
        fun u => e37 ((e37.symm u).1, transG Y q.2 y' (e37.symm u).2) := funext hw'
    rw [hfun]
    have h1 : HasFDerivAt (fun u : E7 => (e37.symm u).1)
        ((ContinuousLinearMap.fst ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4)) (extChartAt 𝓘₇ z z) :=
      ((ContinuousLinearMap.fst ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4)).hasFDerivAt
    have h2 : HasFDerivAt (fun u : E7 => transG Y q.2 y' (e37.symm u).2)
        (D.comp ((ContinuousLinearMap.snd ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4))) (extChartAt 𝓘₇ z z) := by
      have hs : HasFDerivAt (fun u : E7 => (e37.symm u).2)
          ((ContinuousLinearMap.snd ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4)) (extChartAt 𝓘₇ z z) :=
        ((ContinuousLinearMap.snd ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4)).hasFDerivAt
      have hz0 : extChartAt 𝓘₇ z z = z := by simp [extChartAt_model_space_eq_id]
      have := (hdiff.hasFDerivAt).comp (extChartAt 𝓘₇ z z) (hz0 ▸ hs)
      exact this
    exact (e37 : E3 × E4 →L[ℝ] E7).hasFDerivAt.comp _ (h1.prodMk h2)
  rw [h.mfderiv]
  rfl

theorem mfderiv_chartSymm_X (Y : CoreY) (q : E3 × Y.ah.Y) (z : E7)
    (hz : z ∈ (extChartAt 𝓘₇ q).target) (i : Fin 3) :
    mfderiv 𝓘₇ 𝓘₇ (extChartAt 𝓘₇ q).symm z (Xv i) = Xv i := by
  rw [mfderiv_chartSymm_cp Y q z hz]
  simp [Xv]
  rfl

theorem mfderiv_chartSymm_id (Y : CoreY) (q : E3 × Y.ah.Y) (z : E7)
    (hz : z ∈ (extChartAt 𝓘₇ q).target) (hy : ((extChartAt 𝓘₇ q).symm z).2 = q.2) (u : E7) :
    mfderiv 𝓘₇ 𝓘₇ (extChartAt 𝓘₇ q).symm z u = u := by
  rw [mfderiv_chartSymm_cp Y q z hz]
  have hz' : (e37.symm z).2 ∈ (chartAt E4 q.2).target := (mem_extChartAt_target_cp Y q z).1 hz
  rw [extChartAt_symm_cp] at hy
  simp only at hy
  rw [hy]
  have hev : transG Y q.2 q.2 =ᶠ[nhds (e37.symm z).2] id := by
    filter_upwards [(chartAt E4 q.2).open_target.mem_nhds hz'] with w hw
    exact (chartAt E4 q.2).right_inv hw
  rw [hev.fderiv_eq]
  simp
  rfl

/-- **Lemma.** Cartan's formula for the coordinate field `Xᵢ`:
`ι_{Xᵢ}(dζ) = ∂_{xᵢ}ζ − d(ι_{Xᵢ}ζ)` for a smooth `(k+1)`-form `ζ` on `ℝ³ × Y`.
Proof: `TauCeti.mextDeriv_eq_extDeriv_inChartAt` at `q`; the chart at `q` is
`e37 ∘ (id × chartAt q.2)` and the chart at `(q.1 + t eᵢ, q.2)` is the same map, so the reading
`ζ.inChartAt q` at `extChartAt q q + t Xᵢ` is `atPoint ζ (q.1 + t eᵢ, q.2)`; then the flat formula
`extDeriv ω z (Fin.cons X v) = fderiv ω z X v − (extDeriv (ι_X ω)) z v` for a constant vector `X`
(Mathlib `extDeriv_apply`, `ContinuousAlternatingMap.alternatizeUncurryFin`, expand along the first
slot), with `ι_X` commuting with the chart reading. -/
theorem contractX_mextDeriv {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) (q : E3 × Y.ah.Y) :
    atPoint (contractX Y i (TauCeti.mextDeriv ζ)) q =
      xDeriv Y i ζ q - atPoint (TauCeti.mextDeriv (contractX Y i ζ)) q := by
  set ψ := extChartAt 𝓘₇ q with hψ
  set z0 := ψ q with hz0
  set X := Xv i with hX
  set R := ζ.inChartAt q with hR
  have hz0e : z0 = e37 (q.1, chartAt E4 q.2 q.2) := extChartAt_cp Y q q
  have hz0t : z0 ∈ ψ.target := mem_extChartAt_target q
  -- R differentiable at z0
  have hRd : DifferentiableAt ℝ R z0 := by
    have := (hζ.contDiffWithinAt_inChartAt_self q).differentiableWithinAt (by simp)
    rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at this
    exact this
  -- Cartan, flat
  have hflat := TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add (V := fun _ : E7 => X) (x := z0) hRd
    (differentiableAt_const X)
  have hflat' : fderiv ℝ R z0 X = (extDeriv R z0).curryLeft X +
      extDeriv (fun y => (R y).curryLeft X) z0 := by
    rw [← hflat]
    simp [TauCeti.lieDerivForm]
  have hd : TauCeti.mextDeriv ζ q = extDeriv R z0 := TauCeti.mextDeriv_eq_extDeriv_inChartAt ζ q
  have hd2 : TauCeti.mextDeriv (contractX Y i ζ) q = extDeriv ((contractX Y i ζ).inChartAt q) z0 :=
    TauCeti.mextDeriv_eq_extDeriv_inChartAt _ q
  -- the contraction commutes with the reading near z0
  have hC : (contractX Y i ζ).inChartAt q =ᶠ[nhds z0] fun y => (R y).curryLeft X := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hz0t] with z hz
    ext v
    have hD := mfderiv_chartSymm_X Y q z hz i
    rw [hR]
    simp only [TauCeti.RoughForm.inChartAt_apply, modelWithCornersSelf_coe, range_id, mfderivWithin_univ,
      ContinuousAlternatingMap.curryLeft_apply_apply, contractX, atPoint]
    refine congrArg (fun w => (ζ _) w) ?_
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hD.symm
    · rfl
  have hline : ∀ t : ℝ, R (z0 + t • X) = atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2) := by
    intro t
    have h1 : e37.symm (z0 + t • X) = (q.1 + t • EuclideanSpace.single i 1, chartAt E4 q.2 q.2) := by
      rw [map_add, map_smul, hz0e, e37.symm_apply_apply, hX, Xv, e37.symm_apply_apply]
      simp
    have hmem : z0 + t • X ∈ ψ.target := by
      refine (mem_extChartAt_target_cp Y q _).2 ?_
      rw [h1]
      exact (chartAt E4 q.2).map_source (mem_chart_source E4 q.2)
    have hΦ : ψ.symm (z0 + t • X) = (q.1 + t • EuclideanSpace.single i 1, q.2) := by
      rw [hψ, extChartAt_symm_cp, h1]
      simp only
      rw [(chartAt E4 q.2).left_inv (mem_chart_source E4 q.2)]
    have hD := mfderiv_chartSymm_id Y q (z0 + t • X) hmem (by rw [← hψ, hΦ]) 
    rw [hR]
    ext v
    simp only [TauCeti.RoughForm.inChartAt_apply, modelWithCornersSelf_coe, range_id, mfderivWithin_univ, atPoint]
    rw [← hΦ]
    congr 1
    funext j
    exact hD (v j)
  have hx : xDeriv Y i ζ q = fderiv ℝ R z0 X := by
    have hder : HasDerivAt (fun t : ℝ => z0 + t • X) X 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const X).const_add z0
    have hR0 : HasFDerivAt R (fderiv ℝ R z0) ((fun t : ℝ => z0 + t • X) 0) := by
      simpa using hRd.hasFDerivAt
    have h := hR0.comp_hasDerivAt (0:ℝ) hder
    have hfun : (fun t : ℝ => atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2)) =
        R ∘ fun t : ℝ => z0 + t • X := funext fun t => (hline t).symm
    unfold xDeriv
    rw [hfun]
    exact h.deriv
  show ((TauCeti.mextDeriv ζ q : Alt (k+1+1)).curryLeft X : Alt (k+1)) = _
  have hd2' : atPoint (TauCeti.mextDeriv (contractX Y i ζ)) q = extDeriv (fun y => (R y).curryLeft X) z0 :=
    hd2.trans hC.extDeriv_eq
  rw [hd, hd2', hx, hflat']
  abel

/-- **Lemma.** The `x`-slices of a smooth function on `ℝ³ × Y` are `C²`.
Proof: `x ↦ (x, y)` is smooth from `ℝ³` (model `𝓘(ℝ, E3)`) to `ℝ³ × Y` (composed atlas over `E7`):
in charts it is `x ↦ e37 (x, chartAt y y)`, affine (`contMDiff_iff`, `extChartAt_comp`); compose
(`ContMDiff.comp`) and use `contMDiff_iff_contDiff`. -/
theorem contDiff_slice_x {u : E3 × Y.ah.Y → ℝ} (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) (y : Y.ah.Y) :
    ContDiff ℝ 2 (fun x => u (x, y)) := by
  have h : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun x : E3 => u (x, y)) :=
    hu.comp (contMDiff_slx_aux Y y)
  exact (contMDiff_iff_contDiff.1 h).of_le (by simp)

/-- **Lemma.** The `y`-slices of a smooth function on `ℝ³ × Y` are `C²`.
Proof: `incl Y x` is smooth (in charts `z ↦ e37 (x, z)` near `chartAt y y`, as in `mfderiv_incl`);
`ContMDiff.comp`, `ContMDiff.of_le`. -/
theorem contMDiff_slice_y {u : E3 × Y.ah.Y → ℝ} (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) (x : E3) :
    ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) 2 (fun y => u (x, y)) :=
  (hu.comp (contMDiff_incl_aux Y x)).of_le (by simp)

end CoreProduct
end Existence
end EinsteinSmallDiameter
