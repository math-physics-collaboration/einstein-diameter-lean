import EinsteinSmallDiameter.Approx.GreenUnitAux
import EinsteinSmallDiameter.Assembly.Potentials
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The Green function of the unit square lattice (`exists_green_unit'`)

Same statement as `Approx.exists_green_unit` in `Forms.lean`, proved from the complex-plane
construction of `GreenUnitAux.lean` by transport along the isometry `ℝ² ≃ ℂ`.
-/

open scoped ContDiff
open Real InnerProductSpace Laplacian

namespace EinsteinSmallDiameter
namespace Approx

open GreenUnitC

/-- Existence of the Green function of the square lattice `ℤ²` in the plane (statement of
`exists_green_unit`). -/
theorem exists_green_unit' :
    ∃ (G g : Assembly.Potentials.E2 → ℝ) (C : ℝ),
      (∀ x, G (x + EuclideanSpace.single 0 1) = G x) ∧
      (∀ x, G (x + EuclideanSpace.single 1 1) = G x) ∧
      ContDiffOn ℝ ∞ G (Assembly.Potentials.rectLattice 1 1)ᶜ ∧
      (∀ x ∉ Assembly.Potentials.rectLattice 1 1, Laplacian.laplacian G x = -2 * Real.pi) ∧
      ContDiffOn ℝ ∞ g (Metric.ball 0 (1 / 2)) ∧
      (∀ x ∈ Metric.ball (0 : Assembly.Potentials.E2) (1 / 2), x ≠ 0 → G x = Real.log ‖x‖ + g x) ∧
      (∀ k ≤ 6, ∀ x ∈ Metric.ball (0 : Assembly.Potentials.E2) (1 / 2),
        ‖iteratedFDeriv ℝ k g x‖ ≤ C) := by
  let l : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hl : ∀ x, l x = x 0 + x 1 * Complex.I := fun x => rfl
  have hre : ∀ x, (l x).re = x 0 := fun x => by simp [hl]
  have him : ∀ x, (l x).im = x 1 := fun x => by simp [hl]
  have hnorm : ∀ x, ‖l x‖ = ‖x‖ := fun x => l.norm_map x
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 2), x ∉ Assembly.Potentials.rectLattice 1 1 → l x ∉ Zl := by
    intro x hx hz
    apply hx
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hz
    exact ⟨a, b, by rw [← hre, ha]; simp, by rw [← him, hb]; simp⟩
  obtain ⟨g, C, hgd, hgl, hgb⟩ := local_form
  have hball : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) →
      l x ∈ Metric.ball (0 : ℂ) 1 := by
    intro x hx
    have : ‖x‖ < 1 / 2 := by simpa using hx
    simp only [mem_ball_zero_iff, hnorm]; linarith
  have hball2 : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) →
      l x ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    intro x hx
    simpa [hnorm] using hx
  refine ⟨GG ∘ l, g ∘ l, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have : l (x + EuclideanSpace.single 0 1) = l x + 1 := by
      rw [map_add]; congr 1; simp [hl]
    simp only [Function.comp, this, GG_add_one]
  · intro x
    have : l (x + EuclideanSpace.single 1 1) = l x + Complex.I := by
      rw [map_add]; congr 1; simp [hl]
    simp only [Function.comp, this, GG_add_I]
  · exact contDiffOn_GG.comp l.contDiff.contDiffOn (fun x hx => hmem x hx)
  · intro x hx
    have := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right l GG) x
    simp only [Function.comp] at this ⊢
    rw [this]
    exact laplacian_GG _ (hmem x hx)
  · exact hgd.comp l.contDiff.contDiffOn (fun x hx => hball x hx)
  · intro x hx hx0
    have h0 : l x ≠ 0 := fun h => hx0 (l.map_eq_zero_iff.1 h)
    have := hgl (l x) (hball x hx) h0
    simpa [Function.comp, hnorm] using this
  · intro k hk x hx
    rw [l.norm_iteratedFDeriv_comp_right g x k]
    exact hgb k hk (l x) (hball2 x hx)

end Approx
end EinsteinSmallDiameter
