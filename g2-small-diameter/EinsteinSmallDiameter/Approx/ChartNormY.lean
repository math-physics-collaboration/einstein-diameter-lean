import EinsteinSmallDiameter.Approx.BulkTorsionAssembly
import EinsteinSmallDiameter.Approx.BulkTorsionFrame
import EinsteinSmallDiameter.Approx.BulkTorsionCoframe

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Construction Existence Nil Curv BulkTorsion

theorem mfderiv_toE6 (y : H) : mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (toE6 : H → E6) y = ContinuousLinearMap.id ℝ E6 := by
  have h3 : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) (toE6 : H → E6) y :=
    (contMDiff_toE6.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) _
  rw [mfderiv, if_pos h3]
  have hw : (writtenInExtChartAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) y (toE6 : H → E6) : E6 → E6) = id := by
    funext z
    show toE6 ((extChartAt 𝓘(ℝ, E6) y).symm z) = z
    rw [extChartAt_symm_toE6]; simp
  rw [hw, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  ext w
  simp
  rfl

/-- the differential of `Y = toE6 ∘ bulkProj ∘ Φ` is `projD ∘ dΦ`. -/
theorem fderiv_Y (I : ConstructionInput) (Φ : E7 → BulkCover I.D)
    (hΦ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ) (q : E7) :
    fderiv ℝ (fun p => toE6 (bulkProj I.D (Φ p))) q =
      (projD I (Φ q)).comp (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ q) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ q := (hΦ.mdifferentiable (by simp)) q
  have h2 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D) (Φ q) :=
    ((bt_bulkProj_smooth I.D).mdifferentiable (by simp)) _
  have h3 : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) (toE6 : H → E6) (bulkProj I.D (Φ q)) :=
    (contMDiff_toE6.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) _
  have hc1 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D ∘ Φ) q := h2.comp q h1
  have e1 := mfderiv_comp (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E6)) q h2 h1
  have e2 := mfderiv_comp (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E6)) (I'' := 𝓘(ℝ, E6)) q h3 hc1
  have e3 : fderiv ℝ (fun p => toE6 (bulkProj I.D (Φ p))) q =
      mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) (toE6 ∘ (bulkProj I.D ∘ Φ)) q := (mfderiv_eq_fderiv).symm
  rw [e3, e2, mfderiv_toE6, e1]
  rfl

theorem cn_projD_expand (I : ConstructionInput) (p : BulkCover I.D) (w : E7) :
    projD I p w = ∑ i : Fin 6, E7.coord i.succ (cofr I p w) • frameVec I.P (bulkProj I.D p) i := by
  conv_lhs => rw [bt_frame_expand I.P (bulkProj I.D p) (projD I p w)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coord_cofr, covAlt_succ]

/-- **Frame expansion of `dY`**: `dY_q v = Σ_i (θ,e)(dΦ v)_{i+1} · E_i(Y q)`. -/
theorem frame_rel (I : ConstructionInput) (Φ : E7 → BulkCover I.D)
    (hΦ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ) (q v : E7) :
    fderiv ℝ (fun p => toE6 (bulkProj I.D (Φ p))) q v =
      ∑ i : Fin 6, E7.coord i.succ (cofr I (Φ q) (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ q v)) •
        Xf I.P i (toE6 (bulkProj I.D (Φ q))) := by
  have h1 : fderiv ℝ (fun p => toE6 (bulkProj I.D (Φ p))) q v =
      projD I (Φ q) (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ q v) := by
    rw [fderiv_Y I Φ hΦ q]; rfl
  rw [h1, cn_projD_expand I (Φ q) (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ q v)]
  simp [Xf]

end ChartNorm
end Approx
end EinsteinSmallDiameter
