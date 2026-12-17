import EinsteinSmallDiameter.Approx.VolumeCoreAux1

/-! Helpers for `VolumeCore` (V4): the Gram determinant of `φ_prod` on the coordinate split. -/

open MeasureTheory Set Filter Bundle
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.CoreFrame Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem vca_prod_bilin (P : Params) (Y : CoreY) (q : CoreCover P Y.ah) (u u' : E3)
    (w w' : TangentSpace 𝓘₄ q.1.2) :
    Assembly.formInner (atPoint (phiProd P Y.ah) q) (e37 (u, w)) (e37 (u', w')) =
      ∑ k : Fin 3, dpaLam P q.1.1 u k * dpaLam P q.1.1 u' k + P.gs ^ 2 * inner ℝ w w' := by
  set B := Assembly.formInner (atPoint (phiProd P Y.ah) q) with hB
  have h1 := vca_prod_inner_eq P Y q (u + u') (w + w')
  have h2 := vca_prod_inner_eq P Y q u w
  have h3 := vca_prod_inner_eq P Y q u' w'
  have hs : e37 (u + u', w + w') = e37 (u, w) + e37 (u', w') := by
    rw [← map_add]; rfl
  have e1 : B (e37 (u, w) + e37 (u', w')) (e37 (u, w) + e37 (u', w')) =
      B (e37 (u, w)) (e37 (u, w)) + 2 * B (e37 (u, w)) (e37 (u', w')) + B (e37 (u', w')) (e37 (u', w')) := by
    simp only [map_add, add_apply]
    rw [hB, Assembly.formInner_symm _ (e37 (u', w')) (e37 (u, w))]; ring
  have hl : ∀ (i : Fin 3) (a : E3) (c : TangentSpace 𝓘₄ q.1.2), lam P Y.ah i q ![e37 (a, c)] = dpaLam P q.1.1 a i := by
    intro i a c
    rw [dpa_lam_apply]; simp
  simp only [hl] at h1 h2 h3
  rw [hs, e1] at h1
  have n1 : ‖w + w'‖ ^ 2 = ‖w‖ ^ 2 + 2 * inner ℝ w w' + ‖w'‖ ^ 2 := norm_add_sq_real w w'
  rw [n1] at h1
  simp only [Fin.sum_univ_three, map_add, PiLp.add_apply] at h1 h2 h3 ⊢
  nlinarith [h1, h2, h3]

end Approx
end EinsteinSmallDiameter
