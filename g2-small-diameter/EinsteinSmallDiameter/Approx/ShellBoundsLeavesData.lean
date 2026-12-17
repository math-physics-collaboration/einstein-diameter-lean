import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDataAux2

/-!
# Shell data with the lower band

One lemma: `exists_shellData''` together with `ShellLow`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- **Lemma (`ShellSplit.shellData_of_pieces` with the band `[3r_c/4, 2r_c]`).** For the family, for large `N`,
shell data with `err = Cε log(1/ε)`, `C ≥ 1`, whose bounds and shell identity also hold on the lower band
(`ShellLow`).
Proof plan: repeat the proof of `shellData_of_pieces` (same pieces as in `exists_shellData''`: `exists_phiAddCore`,
`exists_WTNY`, `matching_triple'`, `exists_extGamma'`, `phi1_small'`, `aCore_small'`, `phiProd_smooth`, `phiProd_inv`,
`aCore_smooth`, `aCore_inv`) and record in addition: `Γ_small`, `dΓ_small` on `[3r_c/4, 2r_c] ⊆ [r_c/2, 2r_c]` (region of
`ExtGammaSpec`); `D_small` there: on a chart ball inside `{g_s r_Y ≥ 3r_c/4}` the cut-off `ψ = 1 − cutoff(4g_s r_Y/r_c − 1)`
equals `1`, so the reading of `D = ψ·(ω − φ_core − dΓ)` is that of `ω − φ_core − dΓ`, bounded exactly as in the existing
`D_small` (matching + `ExtGammaSpec` third clause, regions `[r_c/2, 2r_c]`); `split` on `{g_s r_Y ≥ 3r_c/4}`: `ψ = 1`
there and `ω = ν^*φ_add` (`LiftsPhiAdd` at `r_c/2`), so `ℓ^*φ_add = ω = φ_core + dΓ + D = omegaOf S F`.
`C = 1 + |C₄| + |C₅| + |C₆| ≥ 1` as in `shellData_of_pieces`. (The existing `exists_shellData''` is NOT enough: an
arbitrary `ShellData` carries no information on `Γ`, `D` below `r_c`.) -/
theorem sbld_exists_shellData3 {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C N₀ : ℝ) (K : ℝ → ℝ), 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∃ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ∧ ShellLow S :=
  sbld_pieces_low hI hF hY (fun N F ↦ exists_phiAddCore hI hF N F) (fun N ↦ exists_WTNY (Is N).AH)
    (matching_triple' hI hY) (exists_extGamma' hI hF hY) (phi1_small' hI hY) (aCore_small' hI hY)
    (fun N ↦ phiProd_smooth _ _) (fun N g q ↦ phiProd_inv _ _ g q) (fun N F ↦ aCore_smooth hI N F)
    (fun N F g q ↦ aCore_inv hI N F g q)

end Approx
end EinsteinSmallDiameter
