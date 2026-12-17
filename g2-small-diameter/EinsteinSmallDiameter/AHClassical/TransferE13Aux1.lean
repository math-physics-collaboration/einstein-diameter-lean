import EinsteinSmallDiameter.AHClassical.ToDataDefs

/-!
# Lemma E13: smooth forms that agree on the principal set agree everywhere

`principal_dense` and `SmoothBundleForm.eq_of_forall_mem_dense` (Tau Ceti: smooth sections are continuous maps
into the Hausdorff total space of the alternating bundle).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter.AHClassical.TransferE13Aux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- **E13.** Two smooth forms on `Y` that agree at every principal point are equal. -/
theorem eq_of_principal' (Q : AtiyahHitchinClassical) {k : ℕ} (α β : TauCeti.RoughForm 𝓘₄ Q.Y ℝ k)
    (hα : TauCeti.IsSmoothForm 𝓘₄ ∞ α) (hβ : TauCeti.IsSmoothForm 𝓘₄ ∞ β)
    (h : ∀ y, Real.pi < Q.r y → α y = β y) : α = β := by
  have := TauCeti.SmoothBundleForm.eq_of_forall_mem_dense (I := 𝓘₄) (V := Bundle.Trivial Q.Y ℝ)
    Q.principal_dense (φ := ⟨α, hα.mem_smoothBundleForms⟩) (ψ := ⟨β, hβ.mem_smoothBundleForms⟩)
    (fun y hy ↦ h y hy)
  exact congrArg Subtype.val this

end EinsteinSmallDiameter.AHClassical.TransferE13Aux1
