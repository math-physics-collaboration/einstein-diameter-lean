import EinsteinSmallDiameter.Approx.AtlasCptAux12

/-!
# Core compact pieces: `coreCpt_pieces_cover`

Proof of the lemma CC6 from `acpt_ydata` (finite family of normalised charts of the fixed package, transported along `(Is N).AH = Yc.ah`)
and `acpt_member_cover` (one member).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

theorem coreCpt_pieces_cover' (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cP > 0, ∃ Cy : ℝ, ∀ c₀ ∈ Set.Ioc (0 : ℝ) cP, ∀ k,
      ∃ (m : ℕ) (B : Fin m → CoreCptPiece (Is (k + Sf.N₀))),
      (∀ j, CoreCptPieceOK (Is (k + Sf.N₀)) c₀ Cy (B j)) ∧
      ∀ x : (Sf.datum hI k).M, (Sf.datum hI k).r x ≤ 3 * (Is (k + Sf.N₀)).P.R / 2 →
        ∃ j, ∃ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ (B j), coreCptPsi (Is (k + Sf.N₀)) c₀ (B j) q 0 = x := by
  obtain ⟨R₁, hR₁pos, hR₁⟩ := hI.R_eq
  obtain ⟨δmin, hδmin, C, hC, hdata⟩ := acpt_ydata Yc.ah (3 * R₁ / 2) (show 0 < R₁ / 4 by positivity)
  refine ⟨δmin / (8 * R₁), by positivity, C, fun c₀ hc₀ k => ?_⟩
  have hdata' : CptYData (Is (k + Sf.N₀)).AH (3 * R₁ / 2) (R₁ / 4) δmin C := by
    rw [hY]; exact hdata
  have hc : 8 * c₀ * R₁ ≤ δmin := by
    have := hc₀.2
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨ι, hι, B, hB, hcov⟩ := acpt_member_cover (Is (k + Sf.N₀)) (hR₁ _) (hI.r1_eq _) hδmin hc₀.1 hc hdata'
  refine ⟨Fintype.card ι, fun j => B ((Fintype.equivFin ι).symm j), fun j => hB _, fun x hx => ?_⟩
  obtain ⟨j, q, hq, hqx⟩ := hcov x hx
  refine ⟨Fintype.equivFin ι j, q, ?_, ?_⟩
  · simpa using hq
  · simpa using hqx

end Approx
end EinsteinSmallDiameter
