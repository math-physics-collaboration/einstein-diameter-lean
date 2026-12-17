import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesCommAux1

/-!
# `phiExt_d_jets`, lemmas D1a/D1b: generic calculus of `d` on `NX`

Helpers in `ExtGammaDJetLeavesCommAux*.lean`. Mathlib/Tau Ceti facts only.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- **D1a.** `nxFramed` commutes with `d`: `nxPt P n₀ ξ = (n₀, 0) + nxFrameL P n₀ ξ` is affine.
Plan: `nxFramed om η = (om ((n₀,0) + L η)).compContinuousLinearMap L` with `L = nxFrameL P n₀` (unfold `nxPt`, `nxFrameL`,
`Prod.ext`); translation invariance of `extDeriv` (`fderiv_comp_add_left`, unfold `extDeriv`) and
`ContinuousLinearMap.extDeriv_pullback` (Tau Ceti `Analysis/Calculus/DifferentialForm/Basic.lean`). -/
theorem nxFramed_extDeriv (P : Params) (n₀ : E3) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (ξ : NX)
    (h : DifferentiableAt ℝ om (nxPt P n₀ ξ)) :
    nxFramed P n₀ (fun q => extDeriv om q) ξ = extDeriv (nxFramed P n₀ om) ξ := by
  exact nxFramed_extDeriv_aux P n₀ om ξ h

/-- **D1b.** Leibniz for `a ∧ J` (`a` a 1-form, `J` a 2-form): `d(a∧J) = da∧J − a∧dJ`.
Plan: evaluate on `v : Fin 4 → NX`; `extDeriv_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)` (Tau Ceti
`DifferentialForm/Wedge.lean`) with `k = 1`, `l = 2`, `wedge_def`; the `Fin.cast`s are `rfl` on vectors
(`congrArg (fun F => F v) rfl`, never `▸`; pattern `BulkTorsion.bt_leib12`). -/
theorem extDeriv_wedge12 (a : NX → NX [⋀^Fin 1]→L[ℝ] ℝ) (J : NX → NX [⋀^Fin 2]→L[ℝ] ℝ) (ξ : NX)
    (ha : DifferentiableAt ℝ a ξ) (hJ : DifferentiableAt ℝ J ξ) :
    (extDeriv (fun η => ContinuousAlternatingMap.wedge (k := 1) (l := 2) (a η) (J η)) ξ :
        NX [⋀^Fin 4]→L[ℝ] ℝ) =
      (ContinuousAlternatingMap.wedge (k := 2) (l := 2) (extDeriv a ξ : NX [⋀^Fin (1 + 1)]→L[ℝ] ℝ) (J ξ) :
          NX [⋀^Fin (2 + 2)]→L[ℝ] ℝ) -
        (ContinuousAlternatingMap.wedge (k := 1) (l := 3) (a ξ) (extDeriv J ξ : NX [⋀^Fin (2 + 1)]→L[ℝ] ℝ) :
          NX [⋀^Fin (1 + 3)]→L[ℝ] ℝ) := by
  exact extDeriv_wedge12_aux a J ξ ha hJ

/-- **D1b'.** Leibniz for `f • V` (`f` a function, `V` a 3-form): `d(fV) = df∧V + f dV`.
Plan: `fderiv_smul` (`fderiv ℝ (fun η => f η • V η) ξ w = f ξ • DV(ξ) w + Df(ξ) w • V ξ`), unfold `extDeriv`,
`alternatizeUncurryFin_apply`, and `ContinuousAlternatingMap.wedge` of a 1-form with a 3-form evaluated by the shuffle
formula (or: `extDeriv_pairedWedge` with `k = 0`, writing `f • V = wedge (constOfIsEmpty f) V`). -/
theorem extDeriv_smul3 (f : NX → ℝ) (V : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (ξ : NX)
    (hf : DifferentiableAt ℝ f ξ) (hV : DifferentiableAt ℝ V ξ) :
    (extDeriv (fun η => f η • V η) ξ : NX [⋀^Fin 4]→L[ℝ] ℝ) =
      (ContinuousAlternatingMap.wedge (k := 1) (l := 3) (ExtJet.ofS (fderiv ℝ f ξ)) (V ξ) :
          NX [⋀^Fin (1 + 3)]→L[ℝ] ℝ) +
        f ξ • (extDeriv V ξ : NX [⋀^Fin (3 + 1)]→L[ℝ] ℝ) := by
  exact extDeriv_smul3_aux f V ξ hf hV

end DJet
end Approx
end EinsteinSmallDiameter
