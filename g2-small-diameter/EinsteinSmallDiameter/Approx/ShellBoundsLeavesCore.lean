import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsion
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux2
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux10

/-!
# The approximate solution on the core cover, `φ_C^app = φ_core + d(χ_cΓ) + χ_cD`

Content: the definition of the approximate solution, closeness and shell part of the torsion theorem for the approximate solution.

Lemmas (all for members `N ≥ N₀` of the family, shell data with the lower band and `err = Cε log(1/ε)`, `C ≥ 1`):
smoothness and invariance of `phiC`, `shellG`, `shellE`; `phiC = φ_core` on `{g_s r_Y ≤ r_c}`; `phiC = ω` on
`{g_s r_Y > 3r_c/2}`; `close3` (three scaled derivatives of `phiC − φ_prod`, all charts of `{g_s r_Y ≤ 2r_c}`); the torsion
with two derivatives on `[r_c/2, 2r_c]`; the pointwise consequences (closeness, positivity, shell torsion).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- **Lemma.** `phiC S F`, `shellG S F`, `shellE S F` are smooth (`phiCore_smooth` with `phiProd_smooth`,
`S.φ₁_smooth`, `aCore_smooth`; `sblc_chi_smooth`; `S.Γ_smooth`, `S.D_smooth`; smoothness of `mextDeriv` of a smooth form
and of products with smooth functions, `TauCeti.IsSmoothForm.fun_smul`). -/
theorem sblk_smooth {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) {K : ℝ → ℝ} (N : ℕ)
    (S : ShellData (Is N) K) (F : Fam) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiC S F) ∧ TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (shellG S F) ∧
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (shellE S F) := by
  exact sblkx_smooth hI N S F

/-- **Lemma.** `phiC S F`, `shellG S F`, `shellE S F` are `coreGroup`-invariant (`phiCore_inv` with
`S.φ₁_inv`, `phiProd_inv`, `aCore_inv`; `S.Γ_inv`, `S.D_inv`; `sblc_chi_inv`; `mextDeriv` commutes with the pull-back by
the smooth map `g • ·`, `TauCeti.mpullback_mextDeriv`). -/
theorem sblk_inv {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) {K : ℝ → ℝ} (N : ℕ)
    (S : ShellData (Is N) K) (F : Fam) (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH) :
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') (phiC S F)) q =
        atPoint (phiC S F) q ∧
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') (shellG S F)) q =
        atPoint (shellG S F) q ∧
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') (shellE S F)) q =
        atPoint (shellE S F) q := by
  exact sblkx_inv hI N S F g q

/-- **Lemma (the approximate solution on the core).** On `{g_s r_Y ≤ r_c}`, `phiC = φ_prod + m̃φ₁ + a_Fλ¹²³` (the right side
of `CoverForms.core_eq`). Proof plan: `χ_c(q) = 0` (`sblc_chi_zero`) and `d(χ_cΓ)(q) = dχ_c(q)∧Γ(q) + χ_c(q)dΓ(q) = 0`:
`dχ_c(q) = 0` because `χ_c ≥ 0` (`sblc_chi_mem`) attains its minimum `0` at `q` (`IsLocalMin.fderiv_eq_zero`). -/
theorem sblk_core_eq (I : ConstructionInput) {K : ℝ → ℝ} (S : ShellData I K) (F : Fam) (q : CoreCover I.P I.AH)
    (hq : I.P.gs * I.AH.r q.1.2 ≤ Scales.rc I.P) :
    atPoint (phiC S F) q = atPoint (phiProd I.P I.AH) q + Scales.mt I.P • atPoint S.φ₁ q +
      aCore I F q • w12 (lam I.P I.AH 0 q) (w11 (lam I.P I.AH 1 q) (lam I.P I.AH 2 q)) := by
  exact sblkx_core_eq I S F q hq

/-- **Lemma.** On `{g_s r_Y > 3r_c/2}`, `phiC = ω_F` and `shellG = 0`, `shellE = 0`: `χ_c ≡ 1` on that open
set (`sblc_chi_one`), so `χ_cΓ = Γ` near `q` and `d(χ_cΓ)(q) = dΓ(q)` (locality of `mextDeriv`,
`Filter.EventuallyEq`). -/
theorem sblk_eq_omega (I : ConstructionInput) {K : ℝ → ℝ} (S : ShellData I K) (F : Fam) (q : CoreCover I.P I.AH)
    (hq : 3 * Scales.rc I.P / 2 < I.P.gs * I.AH.r q.1.2) :
    atPoint (phiC S F) q = atPoint (omegaOf S F) q ∧ atPoint (shellG S F) q = 0 ∧ atPoint (shellE S F) q = 0 := by
  exact sblkx_eq_omega I S F q hq

/-- **Lemma (closeness with three derivatives, `close3`).** `CoreChartSmall K_c 0 (2r_c) (phiC − φ_prod) 3 err`.
Proof plan: `phiC − φ_prod = (φ_core − φ_prod) + d(χ_cΓ) + χ_cD`; first term `S.core_small`; second `sblo_loc_dsmul`
(`Γ`, `k = 2`, `ℓ = r_c`, `lo = r_c`, `lo' = 7r_c/8`: `ShellLow.Γ_small`, `ShellLow.dΓ_small` restricted to `[7r_c/8, 2r_c]`,
`sblc_chi_chart`, `sblc_margin`, `sblc_chi_zero`); third `sblo_loc_smul` (`D`, `ShellLow.D_small`, `|τ₀|r_c ≤ 1`);
additivity of `CoreChartSmall` (triangle inequality for `holderENormOn`, linearity of `chartReading`). -/
theorem sblk_close3 {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (Kc : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kc A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ F : Fam,
      CoreChartSmall (Is N) Kc 0 (2 * Scales.rc (Is N).P)
        (fun q ↦ (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) 3 S.err := by
  exact sblkx_close3 hI hF hY K C hC

/-- **Lemma (shell torsion with two derivatives, `shell_torsion3`).**
`CoreChartSmall K_t (r_c/2) (2r_c) T₁(phiC) 2 (|τ₀|·err)`.
Proof plan: `d phiC = dφ_core + d(χ_cD) = τ₀ψ_prod + d(χ_cD)` (`S.φ₁_eq`, `d(a_Fλ¹²³) = 0`, `dd = 0`), so
`T₁(phiC) = τ₀(Θ(φ_prod) − Θ(phiC)) + d(χ_cD)` (`theta_phiProd`); first term: `apa5_theta_comp` on the scaled readings with
`sblk_close3` (both readings in a fixed admissible compact set: `C³` bounds plus the pointwise closeness
`sblk_close`/`sblo_pos_close`); second term: `sblo_loc_dsmul` with `Γ := D` (`k = 3`, `j = 2`, `ℓ = r_c`,
`e = |τ₀|err`): `ShellLow.D_small` (lowered from `j = 3` to `j = 2`), `sblt_dD_band`, `sblc_chi_chart`, `sblc_margin`. -/
theorem sblk_torsion3 {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (Kt : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kt A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ F : Fam,
      CoreChartSmall (Is N) Kt (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P)
        (fun q ↦ torsionOf (Scales.τ₀ (Is N).P) (phiC S F) q) 2 (|Scales.τ₀ (Is N).P| * S.err) := by
  exact sblkx_torsion3 hI hF hY K C hC

/-- **Lemma (pointwise consequences).** There are `X ≥ 0` and `N₀` such that for the shell data as above, at every
point `q` of the core cover: `|phiC − φ_prod|_{φ_prod} ≤ X·err` (field `close`), `phiC` is positive (field `positiveC`),
and on `{g_s r_Y ≥ r_c}`, `|T₁(phiC)|_{phiC} ≤ |τ₀|·X·err` (field `shell_torsionC`).
Proof plan: `sblo_pointwise` applied to `sblk_close3` (region `0 ≤ g_s r_Y ≤ 2r_c`; lower it to `−1 < g_s r_Y` using
`r_Y ≥ 0`, and `g_s r_Y < r₁ = 2r_c` on the core cover) and to `sblk_torsion3` (`r_c/2 < r_c ≤ g_s r_Y`); positivity and the
change of reference form `φ_prod → phiC` by `sblo_pos_close` (for `N ≥ N₀`, `X·err ≤ δ₀` since `ε log(1/ε) → 0`). -/
theorem sblk_pointwise {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (X N₀ : ℝ), 0 ≤ X ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ (F : Fam)
      (q : CoreCover (Is N).P (Is N).AH),
      formNorm (atPoint (phiProd (Is N).P (Is N).AH) q)
          (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q) ≤ X * S.err ∧
        IsPositive (atPoint (phiC S F) q) ∧
        (Scales.rc (Is N).P ≤ (Is N).P.gs * (Is N).AH.r q.1.2 →
          formNorm (atPoint (phiC S F) q) (torsionOf (Scales.τ₀ (Is N).P) (phiC S F) q) ≤
            |Scales.τ₀ (Is N).P| * (X * S.err)) := by
  exact sblkx_pointwise hI hF hY K C hC

end Approx
end EinsteinSmallDiameter
