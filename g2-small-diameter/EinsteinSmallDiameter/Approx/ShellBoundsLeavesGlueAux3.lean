import EinsteinSmallDiameter.Approx.ShellBoundsLeavesGlueAux2

/-!
# Helpers for `ShellBoundsLeavesGlue`: `sblg_descend`

The generic descent of compatible forms along two families of local diffeomorphisms.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sblga_descend {M N₁ N₂ : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]
    [TopologicalSpace N₁] [ChartedSpace E7 N₁] [IsManifold 𝓘(ℝ, E7) ∞ N₁]
    [TopologicalSpace N₂] [ChartedSpace E7 N₂] [IsManifold 𝓘(ℝ, E7) ∞ N₂] {ι : Type} {k : ℕ}
    (f : N₁ → M) (hmap : ι → N₂ → M) (hf : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ f)
    (hh : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (hmap i)) (V : Set N₁) (hV : IsOpen V)
    (om₁ : TauCeti.RoughForm 𝓘(ℝ, E7) N₁ ℝ k) (om₂ : ι → TauCeti.RoughForm 𝓘(ℝ, E7) N₂ ℝ k)
    (hom₁ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om₁) (hom₂ : ∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (om₂ i))
    (hcov : ∀ x : M, (∃ p ∈ V, f p = x) ∨ ∃ i q, hmap i q = x)
    (h11 : ∀ p ∈ V, ∀ p' ∈ V, f p = f p' → ∃ U : Set N₁, IsOpen U ∧ p ∈ U ∧ ∃ ℓ : N₁ → N₁,
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ p = p' ∧ (∀ y ∈ U, f (ℓ y) = f y) ∧
      ∀ y ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ om₁) y = atPoint om₁ y)
    (h12 : ∀ p ∈ V, ∀ i q, hmap i q = f p → ∃ U : Set N₂, IsOpen U ∧ q ∈ U ∧ ∃ ℓ : N₂ → N₁,
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = p ∧ (∀ y ∈ U, f (ℓ y) = hmap i y) ∧
      ∀ y ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ om₁) y = atPoint (om₂ i) y)
    (h22 : ∀ i i' q q', hmap i q = hmap i' q' → ∃ U : Set N₂, IsOpen U ∧ q ∈ U ∧ ∃ ℓ : N₂ → N₂,
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = q' ∧ (∀ y ∈ U, hmap i' (ℓ y) = hmap i y) ∧
      ∀ y ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (om₂ i')) y = atPoint (om₂ i) y) :
    ∃ om : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om ∧
      (∀ p ∈ V, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) f om) p = atPoint om₁ p) ∧
      ∀ i q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (hmap i) om) q = atPoint (om₂ i) q := by
  classical
  -- the values of `om` at the images
  have key1 : ∀ p ∈ V, ∀ p' ∈ V, f p = f p' → sbgV M f om₁ p = sbgV M f om₁ p' := by
    intro p hp p' hp' hpp
    obtain ⟨U, hU, hpU, ℓ, hℓ, hℓp, hfℓ, hℓω⟩ := h11 p hp p' hp' hpp
    have := sbgV_eq (M := M) f f om₁ om₁ p (hf p) (ℓ := ℓ) (by rw [hℓp]; exact hf p') U hU hpU hℓ hfℓ
      (hℓω p hpU)
    rwa [hℓp] at this
  have key12 : ∀ p ∈ V, ∀ i q, hmap i q = f p →
      sbgV M (hmap i) (om₂ i) q = sbgV M f om₁ p := by
    intro p hp i q hq
    obtain ⟨U, hU, hqU, ℓ, hℓ, hℓq, hfℓ, hℓω⟩ := h12 p hp i q hq
    have := sbgV_eq (M := M) (hmap i) f (om₂ i) om₁ q (hh i q) (ℓ := ℓ) (by rw [hℓq]; exact hf p) U hU hqU
      hℓ hfℓ (hℓω q hqU)
    rwa [hℓq] at this
  have key22 : ∀ i i' q q', hmap i q = hmap i' q' →
      sbgV M (hmap i) (om₂ i) q = sbgV M (hmap i') (om₂ i') q' := by
    intro i i' q q' hq
    obtain ⟨U, hU, hqU, ℓ, hℓ, hℓq, hfℓ, hℓω⟩ := h22 i i' q q' hq
    have := sbgV_eq (M := M) (hmap i) (hmap i') (om₂ i) (om₂ i') q (hh i q) (ℓ := ℓ)
      (by rw [hℓq]; exact hh i' q') U hU hqU hℓ hfℓ (hℓω q hqU)
    rwa [hℓq] at this
  have hex : ∀ x : M, ∃ v : E7 [⋀^Fin k]→L[ℝ] ℝ,
      (∀ p ∈ V, f p = x → v = sbgV M f om₁ p) ∧
      ∀ i q, hmap i q = x → v = sbgV M (hmap i) (om₂ i) q := by
    intro x
    rcases hcov x with ⟨p, hp, hpx⟩ | ⟨i, q, hq⟩
    · refine ⟨sbgV M f om₁ p, fun p' hp' h' ↦ key1 p hp p' hp' (hpx.trans h'.symm),
        fun i' q' h' ↦ ?_⟩
      exact (key12 p hp i' q' (h'.trans hpx.symm)).symm
    · refine ⟨sbgV M (hmap i) (om₂ i) q, fun p' hp' h' ↦ ?_, fun i' q' h' ↦ ?_⟩
      · exact key12 p' hp' i q (hq.trans h'.symm)
      · exact key22 i i' q q' (hq.trans h'.symm)
  choose om hom using hex
  have hom1 : ∀ p ∈ V, om (f p) = sbgV M f om₁ p := fun p hp ↦ (hom (f p)).1 p hp rfl
  have hom2 : ∀ i q, om (hmap i q) = sbgV M (hmap i) (om₂ i) q := fun i q ↦ (hom (hmap i q)).2 i q rfl
  have hA : ∀ p ∈ V, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) f om) p = atPoint om₁ p := by
    intro p hp
    ext v
    show TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) f om p v = om₁ p v
    refine Eq.trans (TauCeti.mpullback_apply f om p v) ?_
    exact (congrArg (fun L ↦ L (fun i ↦ sbgD (M := M) f p (v i))) (hom1 p hp)).trans
      (sbgV_pull f om₁ p ((hf p).isInvertible_mfderiv (by simp)) v)
  have hB : ∀ i q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (hmap i) om) q = atPoint (om₂ i) q := by
    intro i q
    ext v
    show TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (hmap i) om q v = om₂ i q v
    refine Eq.trans (TauCeti.mpullback_apply (hmap i) om q v) ?_
    exact (congrArg (fun L ↦ L (fun j ↦ sbgD (M := M) (hmap i) q (v j))) (hom2 i q)).trans
      (sbgV_pull (hmap i) (om₂ i) q ((hh i q).isInvertible_mfderiv (by simp)) v)
  refine ⟨om, ?_, hA, hB⟩
  refine (TauCeti.isSmoothForm_def (I := 𝓘(ℝ, E7)) ∞ om).2 ?_
  intro x
  rcases hcov x with ⟨p, hp, rfl⟩ | ⟨i, q, rfl⟩
  · refine ((hf p).contMDiffAt_mpullback_form_iff (m := ∞) (by simp)).1 ?_
    refine ((TauCeti.isSmoothForm_def _ _).1 hom₁ p).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hp] with y hy
    exact congrArg _ (hA y hy)
  · refine ((hh i q).contMDiffAt_mpullback_form_iff (m := ∞) (by simp)).1 ?_
    refine ((TauCeti.isSmoothForm_def _ _).1 (hom₂ i) q).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y ↦ congrArg _ (hB i y)

end Approx
end EinsteinSmallDiameter
