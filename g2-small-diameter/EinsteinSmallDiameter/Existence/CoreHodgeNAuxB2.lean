import EinsteinSmallDiameter.Existence.CoreFrame
import EinsteinSmallDiameter.Existence.CoreProduct

/-!
# Helpers for `CoreHodgeN.lean`, second group, part 2

Slices of a smooth form are smooth in `x`, and their `x`-derivatives are the slices of the
`x`-derivative of the form (`slice_contDiff_xD_aux`); `atPoint_eq_reading` expresses a form along
`x ↦ (x, y)` through its chart reading.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreHodgeNAuxB
open Construction CoreProduct CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- Copy of `CoreHodgeN.xD` (same definition), so that this file does not import `CoreHodgeN`. -/
noncomputable def xDr {k : ℕ} (i : Fin 3) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) :
    TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k :=
  fun q => xDeriv Y i ζ q

/-- Along `x ↦ (x, q.2)` the form is its chart reading at `q` composed with an affine map. -/
theorem atPoint_eq_reading {k : ℕ} (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k)
    (q : E3 × Y.ah.Y) (x' : E3) :
    atPoint ζ (x', q.2) = ζ.inChartAt q (e37 (x', chartAt E4 q.2 q.2)) := by
  set ψ := extChartAt 𝓘₇ q with hψ
  set z := e37 (x', chartAt E4 q.2 q.2) with hz
  have h1 : e37.symm z = (x', chartAt E4 q.2 q.2) := e37.symm_apply_apply _
  have hmem : z ∈ ψ.target := by
    refine (mem_extChartAt_target_cp Y q _).2 ?_
    rw [h1]
    exact (chartAt E4 q.2).map_source (mem_chart_source E4 q.2)
  have hΦ : ψ.symm z = (x', q.2) := by
    rw [hψ, extChartAt_symm_cp, h1]
    simp only
    rw [(chartAt E4 q.2).left_inv (mem_chart_source E4 q.2)]
  have hD := mfderiv_chartSymm_id Y q z hmem (by rw [← hψ, hΦ]) 
  ext v
  simp only [TauCeti.RoughForm.inChartAt_apply, modelWithCornersSelf_coe, range_id, mfderivWithin_univ, atPoint]
  rw [← hΦ]
  congr 1
  funext j
  exact (hD (v j)).symm

theorem contDiff_slice_alt {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (y : Y.ah.Y) :
    ContDiff ℝ ∞ (fun x' : E3 => (atPoint ζ (x', y) : Alt k)) := by
  refine contDiff_iff_contDiffAt.2 fun x0 => ?_
  have hR : ContDiffAt ℝ ∞ (ζ.inChartAt (x0, y)) (e37 (x0, chartAt E4 y y)) := by
    have h := hζ.contDiffWithinAt_inChartAt_self (x0, y)
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
    rw [extChartAt_cp] at h
    exact h
  have hAff : ContDiff ℝ ∞ (fun x' : E3 => e37 (x', chartAt E4 y y)) :=
    (e37 : E3 × E4 →L[ℝ] E7).contDiff.comp (contDiff_id.prodMk contDiff_const)
  have heq : (fun x' : E3 => (atPoint ζ (x', y) : Alt k)) =
      fun x' => ζ.inChartAt (x0, y) (e37 (x', chartAt E4 y y)) := by
    funext x'
    exact atPoint_eq_reading Y ζ (x0, y) x'
  rw [heq]
  exact hR.comp x0 hAff.contDiffAt

theorem slice_contDiff_xD_aux {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (y : Y.ah.Y) (w : Fin k → TangentSpace 𝓘₄ y) :
    ContDiff ℝ ∞ (fun x' => sliceY Y ζ x' y w) ∧
      ∀ x i, fderiv ℝ (fun x' => sliceY Y ζ x' y w) x (EuclideanSpace.single i 1) =
        sliceY Y (xDr Y i ζ) x y w := by
  have hg := contDiff_slice_alt Y hζ y
  let ev : Alt k →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ E7 ℝ (fun j => incYL (w j))
  have hfun : (fun x' => sliceY Y ζ x' y w) = fun x' => ev (atPoint ζ (x', y)) := rfl
  refine ⟨?_, fun x i => ?_⟩
  · rw [hfun]; exact ev.contDiff.comp hg
  · rw [hfun]
    have hd : DifferentiableAt ℝ (fun x' : E3 => (atPoint ζ (x', y) : Alt k)) x :=
      (hg.differentiable (by simp)) x
    have hc : HasFDerivAt (fun x' : E3 => ev (atPoint ζ (x', y)))
        (ev.comp (fderiv ℝ (fun x' : E3 => (atPoint ζ (x', y) : Alt k)) x)) x :=
      ev.hasFDerivAt.comp x hd.hasFDerivAt
    rw [hc.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    have hx : xDeriv Y i ζ (x, y) = fderiv ℝ (fun x' : E3 => (atPoint ζ (x', y) : Alt k)) x
        (EuclideanSpace.single i 1) := by
      unfold xDeriv
      have h1 : HasDerivAt (fun t : ℝ => x + t • (EuclideanSpace.single i 1 : E3))
          (EuclideanSpace.single i 1) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single i 1 : E3)).const_add x
      have h2 : HasFDerivAt (fun x' : E3 => (atPoint ζ (x', y) : Alt k))
          (fderiv ℝ (fun x' : E3 => (atPoint ζ (x', y) : Alt k)) x)
          ((fun t : ℝ => x + t • (EuclideanSpace.single i 1 : E3)) 0) := by
        simpa using hd.hasFDerivAt
      exact (h2.comp_hasDerivAt (0:ℝ) h1).deriv
    show _ = ((xDeriv Y i ζ (x, y) : Alt k).compContinuousLinearMap incYL) w
    rw [hx]
    rfl

end CoreHodgeNAuxB
end Existence
end EinsteinSmallDiameter
