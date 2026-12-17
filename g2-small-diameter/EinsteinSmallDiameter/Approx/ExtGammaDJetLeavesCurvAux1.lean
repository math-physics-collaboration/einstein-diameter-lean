import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesAhAux2

/-!
# D2 helpers: `D Xt` is onto at `z ≠ 0`, `Xt` is onto `ℝ³`, hence `basicPull` is injective on the tube
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX AHEndModel

/-- `D Xt (z)` is surjective for `z ≠ 0`: `(D Xt, θ)` is injective `ℝ⁴ → ℝ³ × ℝ` (`npd7_ker`). -/
theorem dXt_surj (z : C2) (hz : 0 < sqNorm z) : Function.Surjective (fderiv ℝ Xt z) := by
  let L : C2 →L[ℝ] E3 × ℝ := (fderiv ℝ Xt z).prod (thetaCLM z)
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : fderiv ℝ Xt z w = 0 := congrArg Prod.fst hw
    have h2 : theta z w = 0 := by rw [← thetaCLM_apply]; exact congrArg Prod.snd hw
    exact npd7_ker z w hz h1 h2
  have hdim : Module.finrank ℝ C2 = Module.finrank ℝ (E3 × ℝ) := by
    simp [C2, E3, Module.finrank_prod]
  have hsurj : Function.Surjective (L : C2 →ₗ[ℝ] E3 × ℝ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  intro y
  obtain ⟨w, hw⟩ := hsurj (y, 0)
  exact ⟨w, congrArg Prod.fst hw⟩

/-- Every `X ≠ 0` is `g_s Xt z` for some `z` with `g_s |z|² = |X|`. -/
theorem exists_Xt_preimage (P : Params) (X : E3) (hX : 0 < ‖X‖) :
    ∃ z : C2, P.gs • Xt z = X ∧ 0 < sqNorm z ∧ P.gs * sqNorm z = ‖X‖ := by
  obtain ⟨z, hz⟩ := npd_xh_surj ![(P.gs⁻¹ • X) 2, (P.gs⁻¹ • X) 0, -(P.gs⁻¹ • X) 1]
  have hgs := P.gs_pos
  have hXt : Xt z = P.gs⁻¹ • X := by
    ext i
    fin_cases i <;> simp [Xt, hz]
  have h1 : P.gs • Xt z = X := by rw [hXt, smul_smul, mul_inv_cancel₀ hgs.ne', one_smul]
  have h2 : P.gs * sqNorm z = ‖X‖ := by
    rw [← h1, norm_smul, npd_norm_Xt, Real.norm_of_nonneg hgs.le]
  refine ⟨z, h1, ?_, h2⟩
  by_contra h
  have : sqNorm z = 0 := le_antisymm (not_lt.1 h) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  rw [this, mul_zero] at h2
  linarith

/-- `endXmap` has surjective differential at `w` with `z ≠ 0`. -/
theorem fderiv_endXmap_surj (P : Params) (w : W) (hz : 0 < sqNorm w.2) :
    Function.Surjective (fderiv ℝ (endXmap P) w) := by
  have hd : fderiv ℝ (endXmap P) w = (ContinuousLinearMap.fst ℝ E3 C2).prod
      (P.gs • (fderiv ℝ Xt w.2).comp (ContinuousLinearMap.snd ℝ E3 C2)) := fderiv_endXmap_aux P w
  rw [hd]
  intro y
  obtain ⟨c, hc⟩ := dXt_surj w.2 hz (P.gs⁻¹ • y.2)
  refine ⟨(y.1, c), ?_⟩
  ext
  · simp
  · simp [hc, smul_smul, mul_inv_cancel₀ P.gs_pos.ne']

/-- Pull-back along a map with surjective differential is injective. -/
theorem pull_inj {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : F →L[ℝ] NX}
    (hL : Function.Surjective L) {a b : NX [⋀^Fin k]→L[ℝ] ℝ}
    (h : a.compContinuousLinearMap L = b.compContinuousLinearMap L) : a = b := by
  ext v
  choose u hu using fun i => hL (v i)
  have h1 := congrArg (fun f => f u) h
  have h2 : (L ∘ u) = v := funext hu
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h1
  rwa [h2] at h1

end DJet
end Approx
end EinsteinSmallDiameter
