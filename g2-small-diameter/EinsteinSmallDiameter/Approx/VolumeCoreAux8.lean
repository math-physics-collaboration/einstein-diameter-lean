import EinsteinSmallDiameter.Approx.VolumeCoreAux4
import EinsteinSmallDiameter.Approx.VolumeCoreAux7

/-! Helpers for `VolumeCore` (V4): the Jacobian of the chart parametrisation of the core cover. -/

open MeasureTheory Set Filter Bundle
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.CoreFrame Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The standard basis of `E4` as a `Module.Basis`. -/
noncomputable def vcaB4 : Module.Basis (Fin 4) ℝ E4 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ : OrthonormalBasis (Fin 4) ℝ E4).toBasis

theorem vcaB4_apply (k : Fin 4) : vcaB4 k = EuclideanSpace.single k (1 : ℝ) := by
  show (EuclideanSpace.basisFun (Fin 4) ℝ) k = _
  simp

theorem vca_jac_eq (P : Params) (Y : CoreY) (q0 : CoreCover P Y.ah) (κ : E4 → Y.ah.Y) (x : E7)
    (hκ : ContMDiffAt 𝓘₄ 𝓘₄ ∞ κ (wProj x)) (h : P.gs * Y.ah.r (κ (wProj x)) < P.r1) :
    Real.sqrt (Matrix.of fun i j : Fin 7 => Assembly.formInner (atPoint (phiProd P Y.ah) (vcaf P Y.ah κ q0 x))
      (mfderiv 𝓘₇ 𝓘₇ (vcaf P Y.ah κ q0) x (E7.e i)) (mfderiv 𝓘₇ 𝓘₇ (vcaf P Y.ah κ q0) x (E7.e j))).det =
      P.LT * P.L2 * P.L3 * P.gs ^ 4 * TauCeti.riemannianJacobian (I := 𝓘₄) vcaB4 κ (wProj x) := by
  have hy : (vcaf P Y.ah κ q0 x).1.2 = κ (wProj x) := by
    rw [show (vcaf P Y.ah κ q0 x).1 = ((vcaf P Y.ah κ q0 x : CoreCover P Y.ah) : E3 × Y.ah.Y) from rfl,
      vcaf_val P Y.ah κ q0 x h]
    rfl
  obtain ⟨D, hD⟩ : ∃ D : E4 →L[ℝ] E4, D = mfderiv 𝓘₄ 𝓘₄ κ (wProj x) := ⟨_, rfl⟩
  have hm : ∀ i : Fin 7, mfderiv 𝓘₇ 𝓘₇ (vcaf P Y.ah κ q0) x (E7.e i) =
      e37 (tProj (E7.e i), D (wProj (E7.e i))) := by
    intro i; rw [hD]; exact vcaf_mfderiv P Y.ah κ q0 x hκ h _
  simp only [hm]
  rw [vca_gram_det P Y _ (κ (wProj x)) hy D]
  unfold TauCeti.riemannianJacobian
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hg := P.gs_pos
  have hgram : (Matrix.gram ℝ (fun k : Fin 4 => vcaTan (κ (wProj x)) D
      (EuclideanSpace.single k (1 : ℝ)))) =
      Matrix.gram ℝ (fun i => mfderiv 𝓘(ℝ, E4) 𝓘₄ κ (wProj x) (vcaB4 i)) := by
    ext i j
    simp only [Matrix.gram_apply, vcaB4_apply]
    rw [hD]
    rfl
  rw [hgram]
  rw [show (P.LT * P.L2 * P.L3) ^ 2 * (P.gs ^ 2) ^ 4 = (P.LT * P.L2 * P.L3 * P.gs ^ 4) ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end Approx
end EinsteinSmallDiameter
