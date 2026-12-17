import EinsteinSmallDiameter.Approx.ExtGammaCoreAux7

/-!
# X3: evaluation of `endMuTN`, `endXiFlat`, `endPsiL` on vectors of `W`

All three depend only on the `ℂ²`-components of the vectors: `endMuTN i z ![p] = ½(W_{i+2}^TN(X_{i+1}z, p₂) − W_{i+1}^TN(X_{i+2}z, p₂))`,
`endXiFlat j z ![p] = g_TN(X_j z, p₂)`, `endPsiL z ![p,q,r] = −(ξ₀^♭(p) W₀(q,r) − ξ₀^♭(q) W₀(p,r) + ξ₀^♭(r) W₀(p,q))`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace X3e

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EGM9 EndDefs

theorem endXiFlat_ap (j : Fin 3) (z : C2) (p : W) :
    endXiFlat j z ![p] = gTN z (CoreCorrectionAux.Xz j z) p.2 := by
  unfold endXiFlat gTN
  rw [ExtGammaMatch.sndForm_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    smul_eq_mul, thetaCLM_apply, endV]

theorem endMuTN_ap (i : Fin 3) (z : C2) (p : W) :
    endMuTN i z ![p] = (1 / 2 : ℝ) * (WTN (i + 2) z (CoreCorrectionAux.Xz (i + 1) z) p.2 -
      WTN (i + 1) z (CoreCorrectionAux.Xz (i + 2) z) p.2) := by
  unfold endMuTN
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul]
  have e : ∀ k : Fin 3, (Matrix.vecCons (endXi k z) ![p] : Fin 2 → W) = ![endXi k z, p] := fun _ ↦ rfl
  rw [e, e, ExtGammaMatch.endWTN_apply, ExtGammaMatch.endWTN_apply]
  rfl

theorem endPsiL_ap (z : C2) (p q r : W) :
    endPsiL z ![p, q, r] = -(gTN z (CoreCorrectionAux.Xz 0 z) p.2 * WTN 0 z q.2 r.2 -
      gTN z (CoreCorrectionAux.Xz 0 z) q.2 * WTN 0 z p.2 r.2 + gTN z (CoreCorrectionAux.Xz 0 z) r.2 * WTN 0 z p.2 q.2) := by
  unfold endPsiL
  rw [ContinuousAlternatingMap.neg_apply, EGM9.wedge12_apply, endXiFlat_ap, endXiFlat_ap, endXiFlat_ap,
    ExtGammaMatch.endWTN_apply, ExtGammaMatch.endWTN_apply, ExtGammaMatch.endWTN_apply]

end X3e
end Approx
end EinsteinSmallDiameter
