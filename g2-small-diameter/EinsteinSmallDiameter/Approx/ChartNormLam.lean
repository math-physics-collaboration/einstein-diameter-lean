import EinsteinSmallDiameter.Approx.ChartNormY
import EinsteinSmallDiameter.Approx.ShellBoundsAux
import EinsteinSmallDiameter.Approx.BulkTorsionDiff

/-!
# `ChartNormLam`: the scaled chart coframe `Λ = ρ⁻¹ (θ,e)∘dΦ` (`ChartNorm*`)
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

/-- A map into `ℝ⁷` is smooth when its coordinates are. -/
theorem cn_contDiff_E7 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → E7}
    (h : ∀ i, ContDiff ℝ ∞ (fun x => E7.coord i (f x))) : ContDiff ℝ ∞ f := by
  have e : f = fun x => ∑ i, E7.coord i (f x) • E7.e i := by
    funext x; exact E7.eq_sum_e (f x)
  rw [e]
  exact ContDiff.sum fun i _ => (h i).smul contDiff_const

theorem cn_pullAlt_scalar {k : ℕ} (c : ℝ) (A : E7 →L[ℝ] E7) (w : Alt k) :
    pullAlt (c • A) w = c ^ k • pullAlt A w := by
  ext v
  simp only [pullAlt_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have : (fun i => (c • A) (v i)) = fun i => c • A (v i) := by funext i; rfl
  rw [this, w.map_smul_univ]
  simp

/-- The seven coframe forms `θ, e¹, …, e⁶` on the bulk cover. -/
noncomputable def coform (I : ConstructionInput) : Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 1 :=
  Fin.cases (motive := fun _ => TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 1)
    (thetaCover I.D).val (fun i => coframeCover I.D i)

theorem atPoint_coform (I : ConstructionInput) (q : BulkCover I.D) (a : Fin 7) :
    atPoint (coform I a) q = covAlt I q a := by
  refine Fin.cases ?_ (fun i => ?_) a <;> rfl

theorem coform_smooth (I : ConstructionInput) (a : Fin 7) : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (coform I a) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact (thetaCover I.D).property
  · have hcf : TauCeti.IsSmoothForm 𝓘(ℝ, E6) ∞ (coframe I.P i) := (eta_smooth i).smul _
    exact hcf.mpullback (bt_bulkProj_smooth I.D)

/-- The differential of the chart, as an endomorphism of `ℝ⁷`. -/
noncomputable def dPhi {I : ConstructionInput} (Φ : E7 → BulkCover I.D) (p : E7) : E7 →L[ℝ] E7 :=
  mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p

/-- The scaled chart coframe. -/
noncomputable def Lam (I : ConstructionInput) (Φ : E7 → BulkCover I.D) (ρ : ℝ) (p : E7) : E7 →L[ℝ] E7 :=
  ρ⁻¹ • (cofr I (Φ p)).comp (dPhi Φ p)

theorem cn_chartReading_eq {I : ConstructionInput} {k : ℕ} (Φ : E7 → BulkCover I.D)
    (u : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ k) (p : E7) :
    chartReading Φ u p = (atPoint u (Φ p)).compContinuousLinearMap (dPhi Φ p) := rfl

theorem cn_reading_apply {I : ConstructionInput} (Φ : E7 → BulkCover I.D)
    (u : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 1) (p v : E7) :
    chartReading Φ u p ![v] = atPoint u (Φ p) ![dPhi Φ p v] := by
  rw [cn_chartReading_eq, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i
  rfl

theorem coord_Lam (I : ConstructionInput) (Φ : E7 → BulkCover I.D) (ρ : ℝ) (p : E7) (a : Fin 7) (v : E7) :
    E7.coord a (Lam I Φ ρ p v) = ρ⁻¹ * chartReading Φ (coform I a) p ![v] := by
  unfold Lam
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, E7.coord_smul]
  rw [coord_cofr, cn_reading_apply, atPoint_coform]

theorem Lam_smooth (I : ConstructionInput) (Φ : E7 → BulkCover I.D)
    (hΦ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ) (ρ : ℝ) : ContDiff ℝ ∞ (Lam I Φ ρ) := by
  rw [contDiff_clm_apply_iff]
  intro v
  refine cn_contDiff_E7 fun a => ?_
  have h1 : ContDiff ℝ ∞ (chartReading Φ (coform I a)) :=
    ShellBoundsAux.sba_reading_cd Φ hΦ (coform I a) (coform_smooth I a)
  have h2 : ContDiff ℝ ∞ (fun p => chartReading Φ (coform I a) p ![v]) :=
    (ContinuousAlternatingMap.apply ℝ E7 ℝ ![v]).contDiff.comp h1
  simp only [coord_Lam]
  exact contDiff_const.mul h2

end ChartNorm
end Approx
end EinsteinSmallDiameter
