import EinsteinSmallDiameter.Approx.ChartNormBil
import EinsteinSmallDiameter.Approx.ChartNormFC
import EinsteinSmallDiameter.Approx.ChartNormLam
import EinsteinSmallDiameter.Approx.ChartNormE6
import EinsteinSmallDiameter.Approx.BulkTorsionFrame
import EinsteinSmallDiameter.Existence.Operators

/-!
# `ChartNormStr`: the structure equations of the scaled chart coframe
-/

open scoped ContDiff Manifold
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Construction Existence Nil Curv BulkTorsion

theorem cn_extDeriv_one (om : E7 → Alt 1) (x : E7) (hom : DifferentiableAt ℝ om x) (u v : E7) :
    extDeriv om x ![u, v] = fderiv ℝ (fun p => om p ![v]) x u - fderiv ℝ (fun p => om p ![u]) x v := by
  rw [extDeriv_apply hom]
  rw [Fin.sum_univ_two]
  have e0 : (0 : Fin 2).removeNth ![u, v] = ![v] := by
    ext j; fin_cases j; rfl
  have e1 : (1 : Fin 2).removeNth ![u, v] = ![u] := by
    ext j; fin_cases j; rfl
  rw [e0, e1]
  simp [sub_eq_add_neg]

/-- the structure 2-forms of the coframe, at a point of the bulk cover -/
noncomputable def strForm (I : ConstructionInput) (q : BulkCover I.D) : Fin 7 → Alt 2 :=
  Fin.cases (motive := fun _ => Alt 2) (frameExp I.P (bulkProj I.D q) (Fval I (bulkProj I.D q)))
    (fun i => dstd (Scales.mt I.P) i)

theorem atPoint_mextDeriv_coform (I : ConstructionInput) (q : BulkCover I.D) (a : Fin 7) :
    atPoint (TauCeti.mextDeriv (coform I a)) q = pullAlt (cofr I q) (strForm I q a) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact bt_dtheta I q
  · exact bt_d_eC I q i

/-- the scaled structure forms in the chart -/
noncomputable def sForm (I : ConstructionInput) (Φ : E7 → BulkCover I.D) (ρ : ℝ) (q : E7) : Fin 7 → Alt 2 :=
  Fin.cases (motive := fun _ => Alt 2) (ρ • FF I (toE6 (bulkProj I.D (Φ q))))
    (fun i => ρ • dstd (Scales.mt I.P) i)

theorem sForm_eq (I : ConstructionInput) (Φ : E7 → BulkCover I.D) (ρ : ℝ) (q : E7) (a : Fin 7) :
    sForm I Φ ρ q a = ρ • strForm I (Φ q) a := by
  refine Fin.cases ?_ (fun i => ?_) a
  · show ρ • FF I (toE6 (bulkProj I.D (Φ q))) = ρ • frameExp I.P (bulkProj I.D (Φ q)) (Fval I (bulkProj I.D (Φ q)))
    rw [FF_eq]
  · rfl

noncomputable def Cst (I : ConstructionInput) (Φ : E7 → BulkCover I.D) (ρ : ℝ) (q : E7) : E7 →L[ℝ] E7 →L[ℝ] E7 :=
  Bil (sForm I Φ ρ q)

theorem cn_cofr_dPhi (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {ρ : ℝ} (hρ : ρ ≠ 0) (q x : E7) :
    cofr I (Φ q) (dPhi Φ q x) = ρ • Lam I Φ ρ q x := by
  unfold Lam
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  rw [smul_inv_smul₀ hρ]

/-- **The structure equation of the scaled chart coframe**: `dΛ = Cst(Λ·,Λ·)`. -/
theorem hstr_chart (I : ConstructionInput) (Φ : E7 → BulkCover I.D)
    (hΦ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ) {ρ : ℝ} (hρ : 0 < ρ) (q u v : E7) :
    fderiv ℝ (Lam I Φ ρ) q u v - fderiv ℝ (Lam I Φ ρ) q v u =
      Cst I Φ ρ q (Lam I Φ ρ q u) (Lam I Φ ρ q v) := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hΛd : Differentiable ℝ (Lam I Φ ρ) := (Lam_smooth I Φ hΦ ρ).differentiable (by simp)
  refine E7.ext fun a => ?_
  rw [map_sub, Cst, Bil_apply, E7.coord_ofFun]
  have hω : ContDiff ℝ ∞ (chartReading Φ (coform I a)) :=
    ShellBoundsAux.sba_reading_cd Φ hΦ (coform I a) (coform_smooth I a)
  have e1 : ∀ x y : E7, E7.coord a (fderiv ℝ (Lam I Φ ρ) q x y) =
      ρ⁻¹ * fderiv ℝ (fun p => chartReading Φ (coform I a) p ![y]) q x := by
    intro x y
    have h1 : fderiv ℝ (fun p => Lam I Φ ρ p y) q x = fderiv ℝ (Lam I Φ ρ) q x y := cn_fd_apply (hΛd q) y x
    have h2 : (fun p => E7.coord a (Lam I Φ ρ p y)) = fun p => ρ⁻¹ * chartReading Φ (coform I a) p ![y] := by
      funext p; exact coord_Lam I Φ ρ p a y
    have h3 : fderiv ℝ (fun p => E7.coord a (Lam I Φ ρ p y)) q x =
        E7.coord a (fderiv ℝ (fun p => Lam I Φ ρ p y) q x) := by
      have hd : DifferentiableAt ℝ (fun p => Lam I Φ ρ p y) q := (hΛd q).clm_apply (differentiableAt_const y)
      have := (E7.coord a).hasFDerivAt.comp q hd.hasFDerivAt
      exact congrArg (fun L => L x) this.fderiv
    rw [← h1, ← h3, h2]
    have hdd : DifferentiableAt ℝ (fun p => chartReading Φ (coform I a) p ![y]) q :=
      ((ContinuousAlternatingMap.apply ℝ E7 ℝ ![y]).contDiff.comp hω).differentiable (by simp) q
    rw [fderiv_const_mul hdd]
    rfl
  rw [e1, e1, ← mul_sub]
  have hd := cn_extDeriv_one (chartReading Φ (coform I a)) q (hω.differentiable (by simp) q) u v
  have h2 : extDeriv (chartReading Φ (coform I a)) q =
      chartReading Φ (TauCeti.mextDeriv (coform I a)) q :=
    (chartReading_mextDeriv Φ (hΦ.of_le (by simp)) (coform I a) ((coform_smooth I a).of_le (by simp)) q).symm
  have h3 : chartReading Φ (TauCeti.mextDeriv (coform I a)) q ![u, v] =
      strForm I (Φ q) a ![ρ • Lam I Φ ρ q u, ρ • Lam I Φ ρ q v] := by
    have e := atPoint_mextDeriv_coform I (Φ q) a
    have e2 : (fun i : Fin 2 => cofr I (Φ q) (dPhi Φ q (![u, v] i))) =
        ![ρ • Lam I Φ ρ q u, ρ • Lam I Φ ρ q v] := by
      funext i; fin_cases i
      · exact cn_cofr_dPhi I Φ hρ0 q u
      · exact cn_cofr_dPhi I Φ hρ0 q v
    rw [cn_chartReading_eq, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [e, pullAlt_apply]
    exact congrArg (strForm I (Φ q) a) e2
  have h4 : strForm I (Φ q) a ![ρ • Lam I Φ ρ q u, ρ • Lam I Φ ρ q v] =
      ρ * ρ * strForm I (Φ q) a ![Lam I Φ ρ q u, Lam I Φ ρ q v] := by
    rw [← bil1_apply, ← bil1_apply, map_smul, map_smul]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [sForm_eq]
  simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [← hd, h2, h3, h4]
  field_simp

end ChartNorm
end Approx
end EinsteinSmallDiameter
