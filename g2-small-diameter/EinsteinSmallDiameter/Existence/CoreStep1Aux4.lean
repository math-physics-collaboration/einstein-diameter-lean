import EinsteinSmallDiameter.Existence.CoreStep1Aux2
import EinsteinSmallDiameter.Existence.PackageFieldsAux
import EinsteinSmallDiameter.Existence.CoreStep1Aux3

/-!
# Helper lemmas for `CoreStep1.lean`: smoothness of `fN`

`smooth_of_ratio`: a function `F` with `ω₁ = F ω₂` on frames (smooth top forms) is smooth, by reading
the forms in the tangent trivialisation; `fN_smooth'` follows from `⟨η,φ⟩/7 = (η∧ψ)/(φ∧ψ)`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1Aux4
open Construction G2 CoreStep1Aux

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable (Y : CoreY)

theorem ThetaN_smooth' : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun q : E3 × Y.ah.Y => Theta (phiN Y q)) :=
  isSmoothForm_Theta (phiN Y) (phiN_smooth' Y) (phiN_positive Y)

theorem rough_wedge_apply_phi (x : E3 × Y.ah.Y) :
    (TauCeti.RoughForm.wedge (phiN Y) (fun q : E3 × Y.ah.Y => Theta (phiN Y q)) x : Alt 7) =
      ContinuousAlternatingMap.wedge (phiN Y x) (Theta (phiN Y x)) := rfl

theorem rough_wedge_apply_eta (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (x : E3 × Y.ah.Y) :
    (TauCeti.RoughForm.wedge η (fun q : E3 × Y.ah.Y => Theta (phiN Y q)) x : Alt 7) =
      ContinuousAlternatingMap.wedge (η x) (Theta (phiN Y x)) := rfl

/-- A function `F` with `ω₁ = F ω₂` on linearly independent frames, `ω₂` nowhere zero on frames, for
smooth top forms `ω₁, ω₂`, is smooth. -/
theorem smooth_of_ratio {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]
    {ω₁ ω₂ : TauCeti.RoughForm 𝓘₇ M ℝ 7} (h1 : TauCeti.IsSmoothForm 𝓘₇ ∞ ω₁)
    (h2 : TauCeti.IsSmoothForm 𝓘₇ ∞ ω₂) (F : M → ℝ)
    (hω : ∀ y (v : Fin 7 → E7), LinearIndependent ℝ v → ω₂ y v ≠ 0 ∧ ω₁ y v = F y * ω₂ y v)
    (x₀ : M) : ContMDiffAt 𝓘₇ 𝓘(ℝ, ℝ) ∞ F x₀ := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply] at h1 h2
  have a1 := h1 x₀ (eb : Fin 7 → E7)
  have a2 := h2 x₀ (eb : Fin 7 → E7)
  have hbase : ∀ᶠ y in 𝓝 x₀, y ∈ (trivializationAt E7 (TangentSpace 𝓘₇) x₀).baseSet :=
    (trivializationAt E7 (TangentSpace 𝓘₇) x₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x₀)
  have hli : ∀ y ∈ (trivializationAt E7 (TangentSpace 𝓘₇) x₀).baseSet, LinearIndependent ℝ
      (((trivializationAt E7 (TangentSpace 𝓘₇) x₀).symmL ℝ y : E7 →L[ℝ] TangentSpace 𝓘₇ y) ∘
        (eb : Fin 7 → E7)) := by
    intro y hy
    refine eb.toBasis.linearIndependent.map'
      (((trivializationAt E7 (TangentSpace 𝓘₇) x₀).symmL ℝ y : E7 →L[ℝ] TangentSpace 𝓘₇ y).toLinearMap) ?_
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have := (trivializationAt E7 (TangentSpace 𝓘₇) x₀).continuousLinearMapAt_symmL (R := ℝ) hy u
    simp only [ContinuousLinearMap.coe_coe] at hu
    calc u = (trivializationAt E7 (TangentSpace 𝓘₇) x₀).continuousLinearMapAt ℝ y
          ((trivializationAt E7 (TangentSpace 𝓘₇) x₀).symmL ℝ y u) := this.symm
      _ = 0 := by rw [hu]; exact map_zero _
  have hx := hbase.self_of_nhds
  refine (a1.div₀ a2 (hω x₀ _ (hli x₀ hx)).1).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with y hy
  have := hω y _ (hli y hy)
  simp only [Pi.div_apply]
  rw [this.2]
  field_simp [this.1]

theorem fN_smooth' {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ (CoreKernel.fN Y η) := by
  intro x₀
  refine smooth_of_ratio (hη.wedge (ThetaN_smooth' Y)) ((phiN_smooth' Y).wedge (ThetaN_smooth' Y))
    _ (fun y v hv => ?_) x₀
  have h0 := CoreStep1Aux3.volφ_ne_zero_of_li (w := phiN Y y) hv
  have h7 := wedge_Theta_eq_volφ (phiN_positive Y y)
  have hr := CoreStep1Aux3.inner3_div_seven_eq_ratio (phiN_positive Y y) (η y) hv
  have hne : (ContinuousAlternatingMap.wedge (phiN Y y) (Theta (phiN Y y)) : Alt 7) v ≠ 0 := by
    rw [h7]; simpa using h0
  refine ⟨?_, ?_⟩
  · rw [rough_wedge_apply_phi]; exact hne
  · rw [rough_wedge_apply_phi, rough_wedge_apply_eta]
    unfold CoreKernel.fN
    rw [hr]
    field_simp
    rfl

end CoreStep1Aux4
end Existence
end EinsteinSmallDiameter
