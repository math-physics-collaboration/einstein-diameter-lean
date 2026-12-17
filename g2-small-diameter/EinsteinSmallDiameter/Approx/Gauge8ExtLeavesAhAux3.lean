import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesAhAux1
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux3

/-! Helpers 3: `coreGroup`-invariance (NA4). -/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs AHEndModel X3b

/-- `coreActNX g` is `(f n, M X)` with `f = coreN g` differentiable and `M` an isometry (diagonal with entries `±1`). -/
theorem coreActNX_form_aux (g : coreGroup) :
    ∃ M : E3 →L[ℝ] E3, (∀ p : NX, coreActNX g p = (coreN g.1 p.1, M p.2)) ∧ (∀ X, ‖M X‖ = ‖X‖) ∧
      Differentiable ℝ (coreN g.1) := by
  obtain ⟨h4, h5, h6⟩ := core_signs g
  obtain ⟨d2, hd1, hd⟩ := cc_coreN_hasFDeriv g.2
  set M : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap (mCore_def (s4 g.1) (s5 g.1) (s6 g.1)) with hM
  have hMa : ∀ X, M X = WithLp.toLp 2 ![s4 g.1 * X 0, s5 g.1 * X 1, s6 g.1 * X 2] := fun X => rfl
  refine ⟨M, fun p => ?_, fun X => ?_, fun n => (hd n).differentiableAt⟩
  · refine Prod.ext rfl ?_
    rw [hMa]
    ext i
    fin_cases i <;> simp [coreActNX, xtOf, xOfXt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, rho_val, rhoMat] <;> ring
  · rw [hMa]
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    congr 1
    simp
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> simp [h4, h5, h6]

theorem gaugeAh_equiv_aux (P : Params) (Fm : Fam) (a b : ℝ)
    (hG : ContDiffOn ℝ ∞ (gaugeG P Fm a b) {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hinv : ∀ (g : coreGroup) (p : NX), ‖p.2‖ < 3 * P.LT / 8 →
      (gaugeG P Fm a b (coreActNX g p)).compContinuousLinearMap (fderiv ℝ (coreActNX g) p) = gaugeG P Fm a b p) :
    ∀ (g : coreGroup) (p : NX), ‖p.2‖ < 3 * P.LT / 8 →
      (gaugeAh P Fm a b (coreActNX g p)).comp (fderiv ℝ (coreActNX g) p) = gaugeAh P Fm a b p := by
  intro g p hp
  obtain ⟨M, hSd, hMn, hfd⟩ := coreActNX_form_aux g
  have hT : ‖(coreActNX g p).2‖ < 3 * P.LT / 8 := by
    rw [hSd p]; show ‖M p.2‖ < _; rw [hMn]; exact hp
  have key := endRadialK_inv'_X1 (gaugeG P Fm a b) (coreActNX g) (coreN g.1) M hSd hMn hfd (3 * P.LT / 8)
    hG.continuousOn (fun q hq => hinv g q hq) p hp
  rw [gaugeAh_of_mem P Fm a b _ hT, gaugeAh_of_mem P Fm a b _ hp, ahE_symm_comp, key]

end GaugeExtX
end Approx
end EinsteinSmallDiameter
