import EinsteinSmallDiameter.Approx.GlocBound3
import EinsteinSmallDiameter.Approx.ExtGammaDefsU

/-!
# `ExtGammaExtAux1`: the pulled-back coframe of `chartF` in explicit form

`hatE_eq`: for `p = (n, X)`, `u = (u₁, u₂)`:
`e^{c+1}(D chartFE p u) = psiSign Fm c * ι_{psiPerm Fm c}(p, u)` with the explicit vector `iotaV` of the product-frame lemma
(`e¹ = λ¹ − 2m̃X⁴dX⁵`, `e² = λ²`, `e³ = λ³`, `e⁴ = dX⁴`, `e⁵ = dX⁵`, `e⁶ = dX⁶ + 2m̃(X⁵λ² + X⁴λ³)`).
Everything of `phiExtNX` evaluated on vectors then becomes scalar algebra.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtX4

open Construction Existence Nil Curv Curv.CM Construction.PrequantumCert EndDefs BulkTorsion

/-- The explicit frame coefficients of `D(chartFE F0)(p) u` (the product-frame lemma). -/
noncomputable def iotaV (P : Params) (p u : NX) : Fin 6 → ℝ :=
  ![P.LT * (u.1 0 - p.1 1 * u.1 2) - 2 * Scales.mt P * p.2 0 * u.2 1,
    P.L2 * u.1 1, P.L3 * u.1 2, u.2 0, u.2 1,
    u.2 2 + 2 * Scales.mt P * (p.2 1 * (P.L2 * u.1 1) + p.2 0 * (P.L3 * u.1 2))]

theorem chartFE_eq_npd6C (P : Params) (Fm : Fam) : chartFE P Fm = npd6C P Fm := rfl

theorem iotaC_differentiable (P : Params) : Differentiable ℝ (iotaC P) := by
  have hc : ∀ (k : Fin 3), ContDiff ℝ ∞ (fun q : NX => q.1 k) := fun k =>
    ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff).comp contDiff_fst
  have hd : ∀ (k : Fin 3), ContDiff ℝ ∞ (fun q : NX => q.2 k) := fun k =>
    ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff).comp contDiff_snd
  have : ContDiff ℝ ∞ (iotaC P) := by
    rw [iotaC_eq, contDiff_piLp]
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact this.differentiable (by simp)

theorem contDiff_chartFE (P : Params) (Fm : Fam) : ContDiff ℝ ∞ (chartFE P Fm) := by
  have h1 : ContDiff ℝ ∞ (iotaC P) := by
    have hc : ∀ (k : Fin 3), ContDiff ℝ ∞ (fun q : NX => q.1 k) := fun k =>
      ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff).comp contDiff_fst
    have hd : ∀ (k : Fin 3), ContDiff ℝ ∞ (fun q : NX => q.2 k) := fun k =>
      ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff).comp contDiff_snd
    rw [iotaC_eq, contDiff_piLp]
    intro i
    fin_cases i <;> simp <;> fun_prop
  have : chartFE P Fm = (phiE Fm) ∘ (iotaC P) := funext (npd6C_eq_phiE P Fm)
  rw [this]
  exact (contDiff_phiE Fm).comp h1

/-- **The product-frame lemma in explicit form**, for every family. -/
theorem hatE_eq (P : Params) (Fm : Fam) (p u : NX) (c : Fin 6) :
    eLin P (chartF P Fm p.1 p.2) c (fderiv ℝ (chartFE P Fm) p u) =
      psiSign Fm c * iotaV P p u (psiPerm Fm c) := by
  have hfun : chartFE P Fm = (phiE Fm) ∘ (iotaC P) := funext (npd6C_eq_phiE P Fm)
  have hchain : fderiv ℝ (chartFE P Fm) p u =
      fderiv ℝ (phiE Fm) (iotaC P p) (fderiv ℝ (iotaC P) p u) := by
    rw [hfun, fderiv_comp p (((contDiff_phiE Fm).differentiable (by simp)) _) (iotaC_differentiable P p)]
    rfl
  have hy : chartF P Fm p.1 p.2 = toE6.symm (phiE Fm (iotaC P p)) := by
    rw [← npd6C_eq_phiE]; simp [npd6C]
  rw [hchain, hy, fderiv_phiE_frame, iota_eLin]
  rfl

end ExtX4
end Approx
end EinsteinSmallDiameter
