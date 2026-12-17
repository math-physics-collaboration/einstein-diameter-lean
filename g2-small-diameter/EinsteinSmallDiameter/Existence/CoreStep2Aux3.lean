import EinsteinSmallDiameter.Existence.CoreStep2Aux2

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Module
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep2Aux
open Construction CoreFrame AsdAux
local notation "𝓘₄" => 𝓘(ℝ, E4)
variable (Y : CoreY)

theorem vol_adapted (y : Y.ah.Y) :
    letI := Y.ah.orientation.fact_finrank_tangentSpace y
    (Y.ah.orientation.orientationAt y).volumeForm ⇑(adaptedBasis Y y) = -1 := by
  have h := CoreStep1AuxB.volY_F Y y
  exact h

theorem W_decomp_Y (y : Y.ah.Y) :
    letI := Y.ah.orientation.fact_finrank_tangentSpace y
    (Y.ah.W 0).val y = E2 ![adaptedBasis Y y 0, adaptedBasis Y y 1] - E2 ![adaptedBasis Y y 2, adaptedBasis Y y 3] ∧
    (Y.ah.W 1).val y = E2 ![adaptedBasis Y y 0, adaptedBasis Y y 2] + E2 ![adaptedBasis Y y 1, adaptedBasis Y y 3] ∧
    (Y.ah.W 2).val y = E2 ![adaptedBasis Y y 0, adaptedBasis Y y 3] - E2 ![adaptedBasis Y y 1, adaptedBasis Y y 2] := by
  letI := Y.ah.orientation.fact_finrank_tangentSpace y
  have hs := vol_adapted Y y
  set F := adaptedBasis Y y with hF
  have oi := fun i j => orthonormal_iff_ite.1 F.orthonormal i j
  refine ⟨?_, ?_, ?_⟩
  · have := W_decomp (Y.ah.orientation.orientationAt y) F hs ((Y.ah.W 0).val y) 0 1 2 3 1 (-1) (fun p q _ => by
      have h := (adaptedBasis_spec Y y (F p) (F q)).1
      simp only [hF] at h
      rw [h]; fin_cases p <;> fin_cases q <;> simp)
    rw [this, one_smul]; ext v; simp [sub_eq_add_neg]
  · have := W_decomp (Y.ah.orientation.orientationAt y) F hs ((Y.ah.W 1).val y) 0 2 1 3 1 1 (fun p q _ => by
      have h := (adaptedBasis_spec Y y (F p) (F q)).2.1
      simp only [hF] at h
      rw [h]; fin_cases p <;> fin_cases q <;> simp)
    rw [this]; simp
  · have := W_decomp (Y.ah.orientation.orientationAt y) F hs ((Y.ah.W 2).val y) 0 3 1 2 1 (-1) (fun p q _ => by
      have h := (adaptedBasis_spec Y y (F p) (F q)).2.2
      simp only [hF] at h
      rw [h]; fin_cases p <;> fin_cases q <;> simp)
    rw [this, one_smul]; ext v; simp [sub_eq_add_neg]


theorem star_W_Y (y : Y.ah.Y) (j : Fin 3) :
    letI := Y.ah.orientation.fact_finrank_tangentSpace y
    (Y.ah.orientation.orientationAt y).formHodgeStar (show 2 + 2 = finrank ℝ (TangentSpace 𝓘₄ y) from
      (Y.ah.orientation.fact_finrank_tangentSpace y).out.symm) ((Y.ah.W j).val y) =
      (Y.ah.W j).val y := by
  letI := Y.ah.orientation.fact_finrank_tangentSpace y
  have hs := vol_adapted Y y
  obtain ⟨w0, w1, w2⟩ := W_decomp_Y Y y
  set F := adaptedBasis Y y
  set o := Y.ah.orientation.orientationAt y
  fin_cases j
  · simp only [Fin.zero_eta]
    rw [w0, map_sub, sE01 o F hs, sE23 o F hs]; abel
  · simp only [Fin.mk_one]
    rw [w1, map_add, sE02 o F hs, sE13 o F hs]; abel
  · show _ = (Y.ah.W 2).val y
    rw [show ((⟨2, by omega⟩ : Fin 3)) = 2 from rfl, w2, map_sub, sE03 o F hs, sE12 o F hs]; abel

theorem asd_of_wedge_W_pt (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (y : Y.ah.Y)
    (h : ∀ j, (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
      (TauCeti.SmoothForm.wedge ν (Y.ah.W j))).val y ![] = 0) :
    (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν).val y =
      -ν.val y := by
  letI := Y.ah.orientation.fact_finrank_tangentSpace y
  have hs := vol_adapted Y y
  obtain ⟨w0, w1, w2⟩ := W_decomp_Y Y y
  set F := adaptedBasis Y y
  set o := Y.ah.orientation.orientationAt y
  have hkl : 2 + 2 = finrank ℝ (TangentSpace 𝓘₄ y) := (Y.ah.orientation.fact_finrank_tangentSpace y).out.symm
  have hin : ∀ j, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (ν.val y) ((Y.ah.W j).val y) = 0 := by
    intro j
    have hj := h j
    rw [TauCeti.SmoothForm.coe_hodgeStar, TauCeti.RoughForm.hodgeStar_apply,
      TauCeti.SmoothForm.coe_wedge_apply] at hj
    have e := o.formHodgeStar_wedge_formHodgeStar_apply_zero hkl
      (show (2 + 2) + 0 = finrank ℝ (TangentSpace 𝓘₄ y) by omega) (ν.val y) ((Y.ah.W j).val y)
    rw [star_W_Y Y y j] at e
    rw [← e]
    convert hj using 2
  have a0 := hin 0
  have a1 := hin 1
  have a2 := hin 2
  rw [w0] at a0
  rw [w1] at a1
  rw [w2] at a2
  simp only [map_sub, map_add, inner_sub_right, inner_add_right, inner_E2] at a0 a1 a2
  rw [TauCeti.SmoothForm.coe_hodgeStar, TauCeti.RoughForm.hodgeStar_apply]
  exact asd_alg o F hs hkl (ν.val y) (by linarith) (by linarith) (by linarith)

end CoreStep2Aux
end Existence
end EinsteinSmallDiameter
