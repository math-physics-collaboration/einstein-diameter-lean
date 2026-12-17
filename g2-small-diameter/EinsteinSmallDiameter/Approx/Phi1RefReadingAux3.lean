import EinsteinSmallDiameter.Approx.Phi1RefReadingAux2

/-!
# Phi1RefReadingAux3: the metric of `Y` in the atlas charts is bounded below on the compact part
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Bundle

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem tangent_cont (AH : AtiyahHitchinData) (i : AH.Y) :
    ContinuousOn (fun x : E4 × E4 ↦
      (⟨atlasχ AH i x.1, (mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) x.1) x.2⟩ : TotalSpace E4 (TangentSpace 𝓘₄ : AH.Y → Type _)))
      (ball (atlasC AH i) (2 * atlasρ AH i) ×ˢ Set.univ) := by
  have H := (atlas_smooth AH i).continuousOn_tangentMapWithin (n := ∞) (by simp) isOpen_ball.uniqueMDiffOn
  have hg : Continuous (fun x : E4 × E4 ↦ ((tangentBundleModelSpaceHomeomorph 𝓘₄).symm (x.1, x.2) :
      TangentBundle 𝓘₄ E4)) := (tangentBundleModelSpaceHomeomorph 𝓘₄).symm.continuous
  have := H.comp hg.continuousOn (fun x (hx : x ∈ ball (atlasC AH i) (2 * atlasρ AH i) ×ˢ Set.univ) ↦ hx.1)
  refine this.congr (fun x (hx : x ∈ ball (atlasC AH i) (2 * atlasρ AH i) ×ˢ Set.univ) ↦ ?_)
  have h1 := mfderivWithin_of_isOpen (I := 𝓘₄) (I' := 𝓘₄) (f := atlasχ AH i) isOpen_ball hx.1
  show _ = (⟨atlasχ AH i x.1, (mfderivWithin 𝓘₄ 𝓘₄ (atlasχ AH i)
    (ball (atlasC AH i) (2 * atlasρ AH i)) x.1) x.2⟩ : TotalSpace E4 (TangentSpace 𝓘₄ : AH.Y → Type _))
  rw [h1]

theorem ynorm_cont (AH : AtiyahHitchinData) (i : AH.Y) :
    ContinuousOn (fun x : E4 × E4 ↦ ‖(mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) x.1) x.2‖ ^ 2)
      (ball (atlasC AH i) (2 * atlasρ AH i) ×ˢ Set.univ) := by
  have h := ContinuousOn.inner_bundle (F := E4) (E := (TangentSpace 𝓘₄ : AH.Y → Type _))
    (b := fun x : E4 × E4 ↦ atlasχ AH i x.1)
    (v := fun x ↦ (mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) x.1) x.2) (w := fun x ↦ (mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) x.1) x.2)
    (tangent_cont AH i) (tangent_cont AH i)
  refine h.congr (fun x _ ↦ ?_)
  exact (real_inner_self_eq_norm_sq _).symm

theorem ymetric_lower (AH : AtiyahHitchinData) (i : AH.Y) :
    ∃ m : ℝ, 0 < m ∧ ∀ b ∈ closedBall (atlasC AH i) (3 / 2 * atlasρ AH i), ∀ u : E4,
      m * ‖u‖ ^ 2 ≤ ‖(mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) u‖ ^ 2 := by
  have hρ := atlasρ_pos AH i
  have hsub : closedBall (atlasC AH i) (3 / 2 * atlasρ AH i) ⊆ ball (atlasC AH i) (2 * atlasρ AH i) :=
    closedBall_subset_ball (by linarith)
  have hK : IsCompact (closedBall (atlasC AH i) (3 / 2 * atlasρ AH i) ×ˢ sphere (0 : E4) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hne : (closedBall (atlasC AH i) (3 / 2 * atlasρ AH i) ×ˢ sphere (0 : E4) 1).Nonempty := by
    exact ⟨(atlasC AH i, EuclideanSpace.single 0 1), mem_closedBall_self (by linarith),
      by rw [mem_sphere_zero_iff_norm]; exact (PiLp.norm_single 2 (fun _ : Fin 4 => ℝ) 0 1).trans (by simp)⟩
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne ((ynorm_cont AH i).mono (fun x hx ↦ ⟨hsub hx.1, trivial⟩))
  refine ⟨‖(mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) x0.1) x0.2‖ ^ 2, ?_, fun b hb u ↦ ?_⟩
  · have hinj := atlas_inv AH i (hsub hx0.1)
    obtain ⟨e, he⟩ := atlas_inv AH i (a := x0.1) (hsub hx0.1)
    have hu0 : x0.2 ≠ 0 := by
      intro h0
      have := hx0.2
      simp [h0] at this
    have : (mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) x0.1) x0.2 ≠ 0 := by
      rw [← he]
      exact (e.map_ne_zero_iff).2 hu0
    positivity
  · by_cases hu : u = 0
    · subst hu; simp
    have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
    have h1 := hmin (a := (b, ‖u‖⁻¹ • u)) ⟨hb, by simp [norm_smul, hnu.ne']⟩
    simp only [Set.mem_setOf_eq] at h1
    have h2 : (mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) (‖u‖⁻¹ • u) = ‖u‖⁻¹ • (mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) u :=
      map_smul _ _ _
    rw [h2, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnu)] at h1
    have h3 : (‖u‖⁻¹ ^ 2 * ‖(mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) u‖ ^ 2) * ‖u‖ ^ 2 =
        ‖(mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) u‖ ^ 2 := by field_simp
    calc _ ≤ (‖u‖⁻¹ ^ 2 * ‖(mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) u‖ ^ 2) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := h3

end Phi1RR2
end Approx
end EinsteinSmallDiameter
