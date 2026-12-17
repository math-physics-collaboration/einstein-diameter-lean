import EinsteinSmallDiameter.Approx.ExtGammaDefsU
import EinsteinSmallDiameter.Construction.NearPlaneHard1Aux2
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux1

/-!
# Radial homotopy lemmas of `ExtGammaLeaves.lean`, part 2: `basicPull_extDeriv`, `endRadialK_inv`, ...
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs
open Construction.PrequantumCert

theorem contDiff_endXmap_X1 (P : Params) : ContDiff ℝ ∞ (endXmap P) := by
  have := nph2_contDiff_Xt
  exact contDiff_fst.prodMk ((this.comp contDiff_snd).const_smul P.gs)

theorem basicPull_extDeriv_X1 (P : Params) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (w : W) (ρ : ℝ)
    (hom : ContDiffOn ℝ 2 om {p : NX | ‖p.2‖ < ρ}) (hw : P.gs * sqNorm w.2 < ρ) :
    extDeriv (basicPull P om) w = basicPull P (extDeriv om) w := by
  have hmem : endXmap P w ∈ {p : NX | ‖p.2‖ < ρ} := by
    show ‖P.gs • Xt w.2‖ < ρ
    rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg P.gs_pos.le]; exact hw
  have hopen : IsOpen {p : NX | ‖p.2‖ < ρ} := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hd : DifferentiableAt ℝ om (endXmap P w) :=
    ((hom.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by norm_num))
  exact extDeriv_pullback (r := ∞) hd ((contDiff_endXmap_X1 P).contDiffAt) (by simp)

end Approx
end EinsteinSmallDiameter
