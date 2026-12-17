import EinsteinSmallDiameter.Approx.Gauge8Final
import EinsteinSmallDiameter.Approx.GlocBound3
import EinsteinSmallDiameter.Approx.Phi1RefReadingAux6
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux3

/-!
# `prod_coframe_band'`: sub-lemmas

Contents: `pcb_gprod_apply` (the metric of `φ_prod` on a general `e37 (a', w')`: `|Λ_n a'|² + g_s²|w'|²_Y`),
`pcb_chart_sumsq` (product-frame lemma: sum of the squares of the six frame coefficients of `d chart`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil

namespace EinsteinSmallDiameter
namespace Approx

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

section Metric
open Construction Existence Nil

open CoreFrame in
theorem pcb_gprod_apply (P : Params) (Y : CoreY) (q : CoreCover P Y.ah) (a' : E3) (w' : TangentSpace 𝓘₄ q.1.2) :
    Assembly.formInner (atPoint (phiProd P Y.ah) q) (e37 (a', w')) (e37 (a', w')) =
      ‖dpaLam P q.1.1 a'‖ ^ 2 + P.gs ^ 2 * ‖w'‖ ^ 2 := by
  have h1 := dpa_phiProd_eq P Y q
  have h2 : atPoint (phiN Y) q.1 = pullAlt (adaptedMap Y q.1 : E7 →L[ℝ] E7) stdPhi :=
    phiN_eq_pullAlt_adaptedMap Y q.1
  have h3 : atPoint (phiProd P Y.ah) q =
      pullAlt (((dpaM P Y q).trans (adaptedMap Y q.1) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [h1, h2, ← pullAlt_comp]
    rfl
  rw [h3, Assembly.formInner_frame]
  have hA : ((dpaM P Y q).trans (adaptedMap Y q.1)) (e37 (a', w')) =
      adaptedMap Y q.1 (e37 (dpaLam P q.1.1 a', P.gs • w')) := by
    simp only [ContinuousLinearEquiv.trans_apply, dpaM_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [hA, real_inner_self_eq_norm_sq, Phi1RR2.adapted_norm_sq Y q.1 _ _, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]

end Metric

namespace BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM Assembly.Potentials
open Construction.PrequantumCert

theorem psiPerm_bij (F : Fam) : Function.Bijective (psiPerm F) :=
  Finite.injective_iff_bijective.1 (psiPerm_inj F)

/-- Product-frame lemma, sum of squares of the six frame coefficients of `d chart`. -/
theorem pcb_chart_sumsq (P : Params) (Fm : Fam) (p u : Construction.E3 × Construction.E3) :
    ∑ c : Fin 6, (eLin P (chartF P Fm p.1 p.2) c (fderiv ℝ (npd6C P Fm) p u)) ^ 2 =
      (P.LT * (u.1 0 - p.1 1 * u.1 2) - 2 * Scales.mt P * p.2 0 * u.2 1) ^ 2 + (P.L2 * u.1 1) ^ 2 + (P.L3 * u.1 2) ^ 2 +
        (u.2 0) ^ 2 + (u.2 1) ^ 2 +
        (u.2 2 + 2 * Scales.mt P * (p.2 1 * (P.L2 * u.1 1) + p.2 0 * (P.L3 * u.1 2))) ^ 2 := by
  have hfun : npd6C P Fm = (phiE Fm) ∘ (iotaC P) := funext (npd6C_eq_phiE P Fm)
  have hι : DifferentiableAt ℝ (iotaC P) p := by
    have : ContDiff ℝ ∞ (iotaC P) := by
      have hc : ∀ (k : Fin 3), ContDiff ℝ ∞ (fun q : Construction.E3 × Construction.E3 => q.1 k) := fun k =>
        ((EuclideanSpace.proj k : Construction.E3 →L[ℝ] ℝ).contDiff).comp contDiff_fst
      have hd : ∀ (k : Fin 3), ContDiff ℝ ∞ (fun q : Construction.E3 × Construction.E3 => q.2 k) := fun k =>
        ((EuclideanSpace.proj k : Construction.E3 →L[ℝ] ℝ).contDiff).comp contDiff_snd
      rw [iotaC_eq, contDiff_piLp]
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact this.differentiable (by simp) p
  have hchain : fderiv ℝ (npd6C P Fm) p u = fderiv ℝ (phiE Fm) (iotaC P p) (fderiv ℝ (iotaC P) p u) := by
    rw [hfun, fderiv_comp p (((contDiff_phiE Fm).differentiable (by simp)) _) hι]
    rfl
  have hy : chartF P Fm p.1 p.2 = toE6.symm (phiE Fm (iotaC P p)) := by
    rw [← npd6C_eq_phiE]; simp [npd6C]
  have key : ∀ c, (eLin P (chartF P Fm p.1 p.2) c (fderiv ℝ (npd6C P Fm) p u)) ^ 2 =
      (eLin P (toE6.symm (iotaC P p)) (psiPerm Fm c) (fderiv ℝ (iotaC P) p u)) ^ 2 := by
    intro c
    rw [hchain, hy, fderiv_phiE_frame, mul_pow, sq (psiSign Fm c), psiSign_mul_self, one_mul]
  simp_rw [key]
  have hsum := Equiv.sum_comp (Equiv.ofBijective _ (psiPerm_bij Fm))
    (fun c => (eLin P (toE6.symm (iotaC P p)) c (fderiv ℝ (iotaC P) p u)) ^ 2)
  simp only [Equiv.ofBijective_apply] at hsum
  rw [hsum]
  simp only [iota_eLin, Fin.sum_univ_six]
  simp [Matrix.cons_val]

end BulkTorsion

end Approx
end EinsteinSmallDiameter
