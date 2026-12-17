import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCut
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLoc
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux1
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux2
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux5
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux14

/-!
# Torsion of `ω = ν^*φ_add` in core charts of the band

Content: the bulk torsion proposition (bulk torsion with derivatives),
the shell part of the torsion theorem for the approximate solution (`dD = T₁(ω) + τ₀(Θ(ω) − ψ_prod)`).

On the core side `T₁(φ_C^app) = τ₀(Θ(φ_prod) − Θ(φ_C^app)) + d(χ_cD)`, and the band bound of `dD` needs the torsion of
`ω = φ_core + dΓ + D = ν^*φ_add` in CORE charts. The bulk torsion block (`BulkTorsion*`, `ChartNorm*`) bounds `T₁(φ_add)` in
BULK charts; the transfer goes through a lift of the core chart to the bulk cover (covering space lifting on the simply
connected ball). The direction core → bulk is not circular: the `φ_add`-reading of the lifted chart is the `ω`-reading of
the core chart, which is the `φ_prod`-reading plus readings bounded by `ShellData` in `φ_prod`-admissible charts.

Lemmas: `sblt_bulk_torsion_chart` (chart-universal bulk torsion), `sblt_lift_chart` (covering lift), `sblt_omega_reading`
(the readings agree), `sblt_torsion_band` (`T₁(ω)` in core charts), `sblt_dD_band` (`dD` in core charts).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- **Lemma (the bulk torsion proposition with derivatives, chart-universal form of `BulkTorsion.bt_chart_add`).** For large
`N`, in every chart of the bulk cover with the admissibility bounds `BulkAdmB` on `{r ≥ L_T/64}` (scale `s ≤ r`,
constant `A`), `‖s⁻⁴Φ^*T₁(φ_add)‖_{C²(B₁)} ≤ K_b(A)·|τ₀|ε log(1/ε)`.
Proof plan: the proof of `bt_chart_add` / `ChartNorm.cn_chart_norm_main` with the unit ball instead of `B_{c₀}` and the
scale `s` instead of `ρ(x)` (no atlas is used there except through these two numbers; `s ≤ r ≤ C ϱ` replaces
`ρ(x) ≤ 2ϱ`); `bt_tStd_bound`, `bt_aStd_bound`, `bt_cvec_near`, `bt_identity`, `bt_hF_smooth`; the chart is smooth only on
the ball (`ContMDiffOn`), which is all the chart calculus uses. -/
theorem sblt_bulk_torsion_chart {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (Kb : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kb A) ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (Φ : E7 → BulkCover (Is N).D) (s A : ℝ), BulkAdmB (Is N) ((Is N).P.LT / 64) Φ s A →
      holderENormOn 2 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N))) p) ≤
        ENNReal.ofReal (Kb A * (|Scales.τ₀ (Is N).P| *
          (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)))) := by
  exact SBLTAux5.bulk_torsion_chart hI hF

/-- **Lemma (covering lift of a ball chart).** A chart `Φc` of the core cover, smooth on the unit ball with image
in `{g_s r_Y > R}`, lifts to the bulk cover through `ν_F`: there is `ΦB`, smooth on the ball, with
`bulkMap ∘ ΦB = coreMap F ∘ Φc` on the ball, through any prescribed point `p₀` over `ν_F(Φc 0)`.
Proof plan: `v ↦ ν_F(Φc v)` is a continuous map of the (convex, hence simply connected) ball into `Bulk`; the quotient
`BulkCover → Bulk` by the free properly discontinuous action of `Π̂` is a covering map
(`isCoveringMap_quotientMk_of_properlyDiscontinuousSMul`, the instances behind `TauCeti.isLocalDiffeomorph_quotientMk`);
`IsCoveringMap.existsUnique_continuousMap_lifts` gives the lift with `ΦB 0 = p₀`; it is smooth since the quotient map is a
local diffeomorphism; `bulkMap (ΦB v) = glueInl [ΦB v] = glueInl (ν_F (Φc v)) = coreMap F (Φc v)` (`coreMap_bulkMap`). -/
theorem sblt_lift_chart (I : ConstructionInput) (F : Fam) (Φc : E7 → CoreCover I.P I.AH)
    (hΦ : ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φc (ball 0 1))
    (hR : ∀ p ∈ ball (0 : E7) 1, I.P.R < I.P.gs * I.AH.r (Φc p).1.2)
    (p₀ : BulkCover I.D) (hp₀ : I.N.ν F (Φc 0) = Quotient.mk _ p₀) :
    ∃ ΦB : E7 → BulkCover I.D, ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ΦB (ball 0 1) ∧ ΦB 0 = p₀ ∧
      ∀ p ∈ ball (0 : E7) 1, bulkMap I (ΦB p) = coreMap I F (Φc p) := by
  exact SBLTAux1.lift_chart I F Φc hΦ hR p₀ hp₀

/-- **Lemma (the two readings agree).** If `bulkMap ∘ ΦB = coreMap F ∘ Φc` on the unit ball (both smooth there)
and `Φc` maps the ball into `{g_s r_Y ≥ 3r_c/4}`, then the reading of `φ_add` through `ΦB` is the reading of
`ω_F = omegaOf S F` through `Φc` on the ball.
Proof plan: at `v`, `q = Φc v` has `ν_F(q) = [ΦB v]` (`sblg_coreMap_eq_bulkMap`); `ShellLow.split` gives a local lift `ℓ`
with `ℓ q = ΦB v` and `ℓ^*φ_add = ω_F` near `q`; `ΦB` and `ℓ ∘ Φc` are two continuous lifts of the same map into `Bulk`
that agree at `v`, hence near `v` (uniqueness of lifts for the covering, or: they differ by a locally constant element of
the discrete group `Π̂`); so `chartReading ΦB φ_add v = chartReading Φc (ℓ^*φ_add) v = chartReading Φc ω_F v`
(`AtlasPartsAux3.apa_reading_comp`-type chain rule, `PointRef.chartReading_chain`). -/
theorem sblt_omega_reading {I : ConstructionInput} {K : ℝ → ℝ} (S : ShellData I K) (hL : ShellLow S) (F : Fam)
    (Φc : E7 → CoreCover I.P I.AH) (ΦB : E7 → BulkCover I.D)
    (hΦc : ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φc (ball 0 1)) (hΦB : ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ΦB (ball 0 1))
    (hreg : ∀ p ∈ ball (0 : E7) 1, 3 * Scales.rc I.P / 4 ≤ I.P.gs * I.AH.r (Φc p).1.2)
    (hcomm : ∀ p ∈ ball (0 : E7) 1, bulkMap I (ΦB p) = coreMap I F (Φc p)) :
    ∀ p ∈ ball (0 : E7) 1, chartReading ΦB (phiAdd I) p = chartReading Φc (omegaOf S F) p := by
  exact SBLTAux2.omega_reading S hL F Φc ΦB hΦc hΦB hreg hcomm

/-- **Lemma (`T₁(ω)` in core charts of the band).** For large `N`, for shell data with the lower band and
`err = Cε log(1/ε)`, `C ≥ 1`: `CoreChartSmall K_ω (7r_c/8) (2r_c) T₁(ω_F) 2 (|τ₀|·err)`.
Proof plan: for an admissible core chart `Φc` (region `[7r_c/8, 2r_c]`, constant `A`) lift it (`sblt_lift_chart`) to `ΦB`;
`T₁` readings agree on the ball (`sblt_omega_reading` + naturality of `d` on the open ball and pointwise `Θ`); `ΦB` is
`BulkAdmB` on `{r ≥ 7r_c/8} ⊆ {r ≥ L_T/64}` with constant `A' = 2(A + K(A))`: the `φ_add`-reading is the `ω`-reading
`= φ_prod-reading + (ω − φ_prod)-reading`, `C³` part by `core_small`, `ShellLow.dΓ_small`, `ShellLow.D_small`
(`sblo_ccs_ball`), metric lower bound and positivity POINTWISE from `sblo_pointwise` (`|ω − φ_prod|_{φ_prod} ≤ C err`)
and `sblo_pos_close` — uniform in `A`, so `N₀` does not depend on `A`; scale `s ≤ max(g_s, g_s r_Y) = r` on the band.
Then `sblt_bulk_torsion_chart` and `ε log(1/ε) ≤ err` (`C ≥ 1`). -/
theorem sblt_torsion_band {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (Kω : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kω A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ F : Fam,
      CoreChartSmall (Is N) Kω (7 * Scales.rc (Is N).P / 8) (2 * Scales.rc (Is N).P)
        (fun q ↦ torsionOf (Scales.τ₀ (Is N).P) (omegaOf S F) q) 2 (|Scales.τ₀ (Is N).P| * S.err) := by
  exact sbltB_main hI hF hY K C hC

/-- **Lemma (`dD` in core charts of the band).** Under the hypotheses of `sblt_torsion_band`,
`CoreChartSmall K_D (7r_c/8) (2r_c) dD_F 2 (|τ₀|·err)`.
Proof plan: `D = ω − φ_core − dΓ` (definition of `omegaOf`), `dφ_core = τ₀ψ_prod` (`S.φ₁_eq` and `d(a_Fλ¹²³) = 0`: `a_F`
depends on `n` only and `λ¹²³ = L_TL₂L₃ dn¹²³`), `dd = 0`; so `dD = T₁(ω) + τ₀(Θ(ω) − Θ(φ_prod))`
(`CoreTheta.theta_phiProd`); the first term by `sblt_torsion_band`, the second by `AtlasPartsAux5.apa5_theta_comp` on
the scaled readings (`Θ(λw) = λ^{4/3}Θ(w)`, both readings in a fixed admissible compact set by the pointwise argument of
`sblt_torsion_band`) and the band bound of `ω − φ_prod` (`≤ K(A)·err`); `CoreChartSmall` is additive. -/
theorem sblt_dD_band {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (KD : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ KD A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ F : Fam,
      CoreChartSmall (Is N) KD (7 * Scales.rc (Is N).P / 8) (2 * Scales.rc (Is N).P)
        (fun q ↦ atPoint (k := 4) (TauCeti.mextDeriv (S.D F)) q) 2 (|Scales.τ₀ (Is N).P| * S.err) := by
  exact sbltD_main hI hF hY K C hC

end Approx
end EinsteinSmallDiameter
