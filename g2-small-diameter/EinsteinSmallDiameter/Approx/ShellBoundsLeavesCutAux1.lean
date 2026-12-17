import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs

/-!
# Easy facts on `shellChi`: `χ_c = 1` high up, `0 ≤ χ_c ≤ 1`, invariance.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sblcx_chi_one (I : ConstructionInput) {q : CoreCover I.P I.AH}
    (h : 3 * Scales.rc I.P / 2 ≤ I.P.gs * I.AH.r q.1.2) : shellChi I q = 1 := by
  have hrc := sr_rc_pos I
  exact cutPsi_one (by linarith) h

theorem sblcx_chi_mem (I : ConstructionInput) (q : CoreCover I.P I.AH) :
    0 ≤ shellChi I q ∧ shellChi I q ≤ 1 := by
  unfold shellChi cutPsi
  have := fcC_cutoff_props.1 (1 + (I.P.gs * I.AH.r q.1.2 - Scales.rc I.P) /
    (3 * Scales.rc I.P / 2 - Scales.rc I.P))
  constructor <;> linarith [this.1, this.2]

theorem sblcx_chi_inv (I : ConstructionInput) (g : coreGroup) (q : CoreCover I.P I.AH) :
    shellChi I (g • q) = shellChi I q :=
  cutPsi_inv _ _ g q

end Approx
end EinsteinSmallDiameter
