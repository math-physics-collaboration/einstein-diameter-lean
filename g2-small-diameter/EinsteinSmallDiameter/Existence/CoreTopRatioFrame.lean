import EinsteinSmallDiameter.Existence.CoreMultiplierDefs
import EinsteinSmallDiameter.Existence.CoreFrame

/-!
# Frame formula for `topRatio` (low-level copy, used by `CoreStep1UAux`)

Verbatim copies of `sia_top_comp_det`, `sia_vol_e`, `sia_topRatio_frame`, `sia_topRatio_pullAlt34`
of `SpacesIntegralsAux.lean` under the names `ctr_*`. `SpacesIntegralsAux` sits above
`CoreLiouville` (through `SpacesFlat`), while `CoreStep1UAux` must sit below it (it is used by the core
Liouville theorems), so the four lemmas are duplicated here. No new mathematics.
-/

open scoped ContDiff Manifold Topology
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

open scoped RealInnerProductSpace

theorem ctr_top_comp_det (top : Alt 7) (S : E7 ≃L[ℝ] E7)
    (hS : LinearMap.det (S : E7 →ₗ[ℝ] E7) = 1) :
    top (fun i => S (E7.e i)) = top (fun i => E7.e i) := by
  have h1 := (top.toAlternatingMap).eq_smul_basis_det G2.eb.toBasis
  have key : ∀ v : Fin 7 → E7, top v = top (fun i => G2.eb.toBasis i) * G2.eb.toBasis.det v := by
    intro v
    have := congrArg (fun g => g v) h1
    simpa using this
  have e : ∀ i, G2.eb.toBasis i = E7.e i := by intro i; simp [G2.eb_apply]
  have e1 : (fun i => E7.e i) = (fun i => G2.eb.toBasis i) := by
    funext i; rw [e]
  have e2 : (fun i => S (E7.e i)) = (S : E7 →ₗ[ℝ] E7) ∘ fun i => G2.eb.toBasis i := by
    funext i; simp [e]
  rw [e2, key, Module.Basis.det_comp, hS, one_mul, Module.Basis.det_self, mul_one, e1]

theorem ctr_vol_e : (G2.o7.volumeForm : AlternatingMap ℝ E7 ℝ (Fin 7)) (fun i => E7.e i) = -1 := by
  have := G2.vol_o7_e
  convert this using 2
  funext i; fin_cases i <;> rfl

theorem ctr_topRatio_frame (A : E7 ≃L[ℝ] E7) (top : Alt 7) :
    topRatio (pullAlt (A : E7 →L[ℝ] E7) stdPhi) top = -top (fun i => A.symm (E7.e i)) := by
  set w := pullAlt (A : E7 →L[ℝ] E7) stdPhi with hw
  set B := frame w with hBdef
  have hB : w = pullAlt (B : E7 →L[ℝ] E7) stdPhi := frame_spec ⟨A, rfl⟩
  have hden : volφ w (fun i => B.symm (E7.e i)) = -1 := by
    have h : volφ w (fun i => B.symm (E7.e i)) =
        (G2.o7.volumeForm : AlternatingMap ℝ E7 ℝ (Fin 7)) (fun i => B (B.symm (E7.e i))) := by
      unfold volφ pullAlt
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rfl
    rw [h]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact ctr_vol_e
  unfold topRatio
  rw [← hBdef, hden, div_neg, div_one]
  congr 1
  rw [stdPhi_eq_phi0] at hw hB
  have hC := pullAlt_phi0_trans_symm (hw.symm.trans hB : pullAlt (A : E7 →L[ℝ] E7) G2.phi0 = pullAlt (B : E7 →L[ℝ] E7) G2.phi0)
  have hg := gram_det _ hC
  have hdet := det_eq_one _ hg
  set C := A.symm.trans B with hCdef
  have hdet' : LinearMap.det ((C.symm : E7 ≃L[ℝ] E7) : E7 →ₗ[ℝ] E7) = 1 := by
    have h1 := LinearMap.det_comp ((C.symm : E7 ≃L[ℝ] E7) : E7 →ₗ[ℝ] E7) (C : E7 →ₗ[ℝ] E7)
    have h2 : ((C.symm : E7 ≃L[ℝ] E7) : E7 →ₗ[ℝ] E7).comp (C : E7 →ₗ[ℝ] E7) = LinearMap.id := by
      ext v; simp
    rw [h2, LinearMap.det_id, hdet, mul_one] at h1
    exact h1.symm
  have key := ctr_top_comp_det (top.compContinuousLinearMap (A.symm : E7 →L[ℝ] E7)) C.symm hdet'
  have e3 : ∀ i, B.symm (E7.e i) = A.symm (C.symm (E7.e i)) := by
    intro i
    simp [hCdef]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
    Function.comp_def] at key
  simp only [e3]
  exact key


theorem ctr_topRatio_pullAlt34 (A : E7 ≃L[ℝ] E7) (top : E7 [⋀^Fin (3 + 4)]→L[ℝ] ℝ) :
    topRatio (pullAlt (A : E7 →L[ℝ] E7) stdPhi) top =
      -(pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) top) (fun i : Fin (3 + 4) => E7.e i) := by
  rw [ctr_topRatio_frame, pullAlt_apply]
  simp only [ContinuousLinearEquiv.coe_coe]

end Existence
end EinsteinSmallDiameter
