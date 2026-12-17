import EinsteinSmallDiameter.Existence.CoreStep2Aux5
import EinsteinSmallDiameter.Existence.CoreStep2Aux6
import EinsteinSmallDiameter.Existence.CoreVector

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Module
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep2Aux
open Construction CoreProduct CoreFrame CoreHodgeN
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)
variable (Y : CoreY)

/-- the test 3-form `-∗E1(v)` at `y` -/
noncomputable def Zform (y : Y.ah.Y) (v : TangentSpace 𝓘₄ y) :
    (TangentSpace 𝓘₄ y) [⋀^Fin 3]→L[ℝ] ℝ :=
  letI := Y.ah.orientation.fact_finrank_tangentSpace y;
  -((Y.ah.orientation.orientationAt y).formHodgeStar
    (by have h := (Y.ah.orientation.fact_finrank_tangentSpace y).out; omega) (E1 ![v]))

set_option maxRecDepth 8000 in
theorem star3_val (α : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 3) (y : Y.ah.Y) (v : TangentSpace 𝓘₄ y) :
    (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 3 + 1 = 4 by norm_num) α).val y ![v] =
      TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 3 (α.val y) (Zform Y y v) := by
  letI := Y.ah.orientation.fact_finrank_tangentSpace y
  rw [TauCeti.SmoothForm.coe_hodgeStar, TauCeti.RoughForm.hodgeStar_apply]
  exact star3_apply (Y.ah.orientation.orientationAt y)
    (by have h := (Y.ah.orientation.fact_finrank_tangentSpace y).out; omega)
    (by have h := (Y.ah.orientation.fact_finrank_tangentSpace y).out; omega) (α.val y) ![v]


set_option maxRecDepth 8000 in
theorem harm3_slice_zero {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (hΔ : laplacianN3 Y ζ = 0) {C δ : ℝ} (hδ : δ < 0)
    (hdec : ∀ p, formNorm (phiN Y p) (ζ p) ≤ C * (1 + Y.ah.r p.2) ^ δ) (x : E3) :
    sliceY Y ζ x = 0 := by
  obtain ⟨K, hK0, hK⟩ := slice_inner_le Y 3
  set β : E3 → TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 1 := fun x =>
    TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 3 + 1 = 4 by norm_num) (sliceS Y hζ x)
    with hβ
  have hbv : ∀ x y (v : TangentSpace 𝓘₄ y), (β x).val y ![v] =
      TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 3 (sliceY Y ζ x y) (Zform Y y v) := by
    intro x y v
    rw [hβ]
    simp only
    rw [star3_val, sliceS_val]
  have hiso : ∀ x y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 ((β x).val y) ((β x).val y) =
      TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 3 (sliceY Y ζ x y) (sliceY Y ζ x y) := by
    intro x y
    letI := Y.ah.orientation.fact_finrank_tangentSpace y
    have e : (β x).val y = (Y.ah.orientation.orientationAt y).formHodgeStar
        (by have h := (Y.ah.orientation.fact_finrank_tangentSpace y).out; omega)
        (sliceY Y ζ x y) := by
      rw [hβ]; simp only
      rw [TauCeti.SmoothForm.coe_hodgeStar, TauCeti.RoughForm.hodgeStar_apply, sliceS_val]
    rw [e]
    exact (Y.ah.orientation.orientationAt y).alternatingFormInner_formHodgeStar _ _ _
  have h := CoreVector.prodHodgeHarmonic1_eq_zero Y β
    (fun y v => by
      simp only [hbv]
      exact ((lin_slice Y hζ y (Zform Y y v)).1).of_le (by simp))
    (by
      have := slice_inner_continuous_k Y hζ
      refine this.congr fun q => ?_
      exact (hiso q.1 q.2).symm)
    (fun x y v => by
      have e1 : (fun x' => (β x').val y ![v]) = fun x' =>
          TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 3 (sliceY Y ζ x' y) (Zform Y y v) :=
        funext fun x' => hbv x' y v
      rw [e1]
      have hG : ∀ w, ∑ j, iteratedFDeriv ℝ 2 (fun x' => sliceY Y ζ x' y w) x
          ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] =
          (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 3 + 1 = 4 by norm_num)
            (sliceS Y hζ x)).val y w := by
        intro w
        have := slice_laplacianN3 Y hζ x y w
        rw [hΔ] at this
        have z : sliceY Y (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) x y w = 0 := rfl
        rw [z] at this
        linarith
      rw [(lin_slice Y hζ y (Zform Y y v)).2 x _ hG]
      have hc := TauCeti.SmoothForm.hodgeStar_hodgeLaplacian Y.ah.orientation
        (show 3 + 1 = 4 by norm_num) (show 1 + 3 = 4 by norm_num) (sliceS Y hζ x)
      have e2 : TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 1 + 3 = 4 by norm_num) (β x) =
          TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 3 + 1 = 4 by norm_num)
            (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 3 + 1 = 4 by norm_num)
              (sliceS Y hζ x)) := hc.symm
      rw [e2, star3_val])
    (C := K * C) hδ
    (fun x y => by
      rw [hiso]
      refine (hK ζ x y).trans ?_
      have h0 : 0 ≤ K * formNorm (phiN Y (x, y)) (ζ (x, y)) :=
        mul_nonneg hK0 (norm_nonneg _)
      have h1 : K * formNorm (phiN Y (x, y)) (ζ (x, y)) ≤ K * C * (1 + Y.ah.r y) ^ δ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdec (x, y)) hK0
      exact pow_le_pow_left₀ h0 h1 2)
  have hz : (sliceS Y hζ x) = 0 := by
    have h1 := TauCeti.SmoothForm.hodgeStar_hodgeStar Y.ah.orientation (show 3 + 1 = 4 by norm_num)
      (show 1 + 3 = 4 by norm_num) (sliceS Y hζ x)
    have h2 : TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 3 + 1 = 4 by norm_num)
        (sliceS Y hζ x) = 0 := h x
    rw [h2, map_zero] at h1
    have h3 : ((-1 : ℝ) ^ (3 * 1)) • sliceS Y hζ x = 0 := h1.symm
    norm_num at h3
    exact h3
  rw [← sliceS_val Y hζ x, hz]
  rfl

end CoreStep2Aux
end Existence
end EinsteinSmallDiameter
