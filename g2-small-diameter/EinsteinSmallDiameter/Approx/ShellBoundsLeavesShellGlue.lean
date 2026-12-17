import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCore
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesGlue
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesShellGlueAux5

/-!
# The shell forms glued on `M`

The approximate solution `φ_M` (from `φ_add` on `{r > 3r_c/2}` and
`phiC` on the cores) and the band data `G_M`, `E_M` (from `0` and `shellG`, `shellE`) as forms on `M`, plus the generic
facts about pull-backs used by the assembly, and the bulk-side fields of `CoverForms`/`TubeData`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- **Lemma (three applications of `sblg_glue`, `a = 3r_c/2`).** For large `N` and shell data with the lower
band, smooth forms `φ_M`, `G_M`, `E_M` on `M` with `bulkMap^*φ_M = φ_add`, `bulkMap^*G_M = 0`, `bulkMap^*E_M = 0` on
`{r > 3r_c/2}` and `coreMap F^*φ_M = phiC S F`, `coreMap F^*G_M = shellG S F`, `coreMap F^*E_M = shellE S F`.
Proof plan: `sblg_glue` with `a = 3r_c/2` (`R ≤ L_T/16 < 3r_c/2 < r₁ = 2r_c` by `FamilyScales.r1_eq`, `R_small`);
smoothness `phiAdd_smooth`, `sblk_smooth`; invariance `phiAdd_pihat_inv` (`L₂ = L₃`), `sblk_inv`; compatibility at
`g_s r_Y(q) > 3r_c/2`: `ShellLow.split` (`3r_c/4 ≤ g_s r_Y`) gives `ℓ` with `ℓ^*φ_add = ω_F` on `U`; on
`U ∩ {g_s r_Y > 3r_c/2}` (open) `ω_F = phiC`, `shellG = shellE = 0` (`sblk_eq_omega`), and `ℓ^*0 = 0`. -/
theorem sblsg_glue_shell {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K, ShellLow S →
      ∃ (φM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3)
        (GM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 2)
        (EM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3),
        TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φM ∧ TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ GM ∧
        TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ EM ∧
        (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
            (bulkProj (Is N).D p) →
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p = atPoint (phiAdd (Is N)) p ∧
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) p = 0 ∧
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p = 0) ∧
        ∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) φM) q = atPoint (phiC S F) q ∧
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) GM) q = atPoint (shellG S F) q ∧
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) EM) q = atPoint (shellE S F) q := by
  exact sblsga_glue_shell hI hF hY K

/-- **Lemma.** The pull-back of a smooth form by a smooth map is smooth (Tau Ceti `ContMDiffAt.mpullback_form`, as
in the proof of `ShellSplit.exists_phiAddCore`). -/
theorem sbla_pull_smooth {X Y : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘(ℝ, E7) ∞ X]
    [TopologicalSpace Y] [ChartedSpace E7 Y] [IsManifold 𝓘(ℝ, E7) ∞ Y] {k : ℕ} {f : X → Y}
    (hf : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ f) {om : TauCeti.RoughForm 𝓘(ℝ, E7) Y ℝ k}
    (hom : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) f om) := by
  exact sblsga_pull_smooth hf hom

/-- **Lemma.** The pull-back of a positive form by a local diffeomorphism is positive (`mfderiv` invertible,
`PackageFieldsAux.isPositive_pullAlt`). -/
theorem sbla_pull_pos {X Y : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘(ℝ, E7) ∞ X]
    [TopologicalSpace Y] [ChartedSpace E7 Y] [IsManifold 𝓘(ℝ, E7) ∞ Y] {f : X → Y}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ f) {om : TauCeti.RoughForm 𝓘(ℝ, E7) Y ℝ 3}
    (hom : ∀ y, IsPositive (om y)) (x : X) :
    IsPositive (atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) f om) x) := by
  exact sblsga_pull_pos hf hom x

/-- **Lemma.** `Π̂`-invariance of `bulkMap^*ω` (`bulkMap ∘ (g • ·) = bulkMap`, `bulkMap_invariant`; the action is
smooth, `Construction/Bulk.lean`; chain rule for `mpullback`). -/
theorem sbla_invB (I : ConstructionInput) {k : ℕ} (om : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ k)
    (g : Pihat) (p : BulkCover I.D) :
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p' : BulkCover I.D ↦ g • p')
      (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) om)) p =
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) om) p := by
  exact sblsga_invB I om g p

/-- **Lemma (positivity of `φ_M`).** For large `N`: every value of `φ_M` is positive. Proof: `r_M x < r₁` gives
`x = coreMap F q` and `phiC` is positive (`sblk_pointwise`); otherwise `x = bulkMap p` with `r(p) ≥ r₁ = 2r_c > 3r_c/2`,
where the pull-back is `φ_add`, positive by `BulkTorsionReduce.bulk_torsion_pointwise'`; transfer through the invertible
differential (`isPositive_pullAlt`). -/
theorem sbla_phiM_pos {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S →
      ∀ φM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3,
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p = atPoint (phiAdd (Is N)) p) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) φM) q = atPoint (phiC S F) q) →
      ∀ x, IsPositive (φM x) := by
  exact sblsga_phiM_pos hI hF hY K C hC

/-- **Lemma (field `shell_torsionB`).** For large `N`, at bulk points with `r_c ≤ r ≤ 2r_c`,
`|T₁(bulkMap^*φ_M)|_{bulkMap^*φ_M} ≤ |τ₀|·X·err`. Proof: for `r(p) < r₁ = 2r_c`, `p` corresponds to a core point `q`
(`ν_surj`, `ν_radius`, local lift `lift_exists` with `bulkMap ∘ ℓ = coreMap F`), naturality of `T₁` and `formNorm` under the
local diffeomorphism `ℓ`, and `sblk_pointwise`; for `r(p) = 2r_c`, the pull-back is `φ_add` on the open set
`{r > 3r_c/2}`, so `T₁` agrees there (locality of `d`) and `bulk_torsion_pointwise'` applies (`ε log(1/ε) ≤ err`). -/
theorem sbla_torsionB {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (X N₀ : ℝ), 0 ≤ X ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S →
      ∀ φM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φM →
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p = atPoint (phiAdd (Is N)) p) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) φM) q = atPoint (phiC S F) q) →
      ∀ p : BulkCover (Is N).D,
        Scales.rc (Is N).P ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
        rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) ≤ 2 * Scales.rc (Is N).P →
        formNorm (atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p)
          (torsionOf (Scales.τ₀ (Is N).P) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p) ≤
          |Scales.τ₀ (Is N).P| * (X * S.err) := by
  exact sblsga_torsionB hI hF hY K C hC

/-- **Lemma (the identity of `TubeData`).** For large `N`, on `{r ≥ r_c}`:
`bulkMap^*φ_M = φ_add − d(bulkMap^*G_M) − bulkMap^*E_M`. Proof: for `r(p) > 3r_c/2` all three pull-backs are the bulk
pieces (`φ_add`, `0`, `0`) near `p` (locality of `d`); for `r_c ≤ r(p) ≤ 3r_c/2 < r₁`, take the core point `q` and the lift
`ℓ` of `ShellLow.split` (`ℓ^*φ_add = ω_F` near `q`, `bulkMap ∘ ℓ = coreMap F`); pulled back by `ℓ` the difference is
`phiC − ω_F + d(shellG) + shellE = 0` (`d((1 − χ)Γ) = dΓ − d(χΓ)`, `(1 − χ)D = D − χD`, `mextDeriv` commutes with `ℓ^*`
on the open set), and `ℓ` is a local diffeomorphism at `q`. -/
theorem sbla_tube_identity {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K, ShellLow S →
      ∀ (φM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3)
        (GM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 2)
        (EM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3),
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φM → TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ GM →
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ EM →
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p = atPoint (phiAdd (Is N)) p ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) p = 0 ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p = 0) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) φM) q = atPoint (phiC S F) q ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) GM) q = atPoint (shellG S F) q ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) EM) q = atPoint (shellE S F) q) →
      ∀ p : BulkCover (Is N).D,
        Scales.rc (Is N).P ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p =
          atPoint (phiAdd (Is N)) p -
            atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM)) p -
            atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p := by
  exact sblsga_tube_identity hI hF hY K

/-- **Lemma (shape of `close3`).** A `CoreChartSmall` bound of `phiC − φ_prod` on `[0, 2r_c]` gives the field
`CoverForms.close3` (`r_Y ≥ 0`, `chartReading` is linear: `ContinuousAlternatingMap.compContinuousLinearMap` of a
difference; monotonicity of `ENNReal.ofReal`). -/
theorem sbla_close3_field (I : ConstructionInput) {K : ℝ → ℝ} (S : ShellData I K) (F : Fam) {Kc K' : ℝ → ℝ}
    {e e' : ℝ} (h : CoreChartSmall I Kc 0 (2 * Scales.rc I.P)
      (fun q ↦ (atPoint (phiC S F) q - atPoint (phiProd I.P I.AH) q : Alt 3)) 3 e)
    (hK : ∀ A, Kc A * e ≤ K' A * e') :
    ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), 0 < s → ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (∀ p ∈ Metric.ball (0 : E7) 1, I.P.gs * I.AH.r (Φ p).1.2 ≤ 2 * Scales.rc I.P ∧
        s ≤ max I.P.gs (I.P.gs * I.AH.r (Φ p).1.2)) →
      holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) ≤
        ENNReal.ofReal A →
      (∀ p ∈ Metric.ball (0 : E7) 1, ∀ v : E7,
        A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2) →
      (∀ p ∈ Metric.ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p)) →
      holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 •
        (chartReading Φ (phiC S F) p - chartReading Φ (phiProd I.P I.AH) p)) ≤ ENNReal.ofReal (K' A * e') := by
  exact sblsga_close3_field I S F h hK

/-- **Lemma (shape of `shell_torsion3`).** A `CoreChartSmall` bound of `T₁(phiC)` on `[r_c/2, 2r_c]` gives the field
`CoverForms.shell_torsion3` (`torsionOf` unfolds to the expression of the field; monotonicity of `ENNReal.ofReal`). -/
theorem sbla_torsion3_field (I : ConstructionInput) {K : ℝ → ℝ} (S : ShellData I K) (F : Fam) {Kt K' : ℝ → ℝ}
    {e e' : ℝ} (h : CoreChartSmall I Kt (Scales.rc I.P / 2) (2 * Scales.rc I.P)
      (fun q ↦ torsionOf (Scales.τ₀ I.P) (phiC S F) q) 2 (|Scales.τ₀ I.P| * e))
    (hK : ∀ A, Kt A * (|Scales.τ₀ I.P| * e) ≤ K' A * |Scales.τ₀ I.P| * e') :
    ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), 0 < s → ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (∀ p ∈ Metric.ball (0 : E7) 1, Scales.rc I.P / 2 ≤ I.P.gs * I.AH.r (Φ p).1.2 ∧
        I.P.gs * I.AH.r (Φ p).1.2 ≤ 2 * Scales.rc I.P ∧ s ≤ max I.P.gs (I.P.gs * I.AH.r (Φ p).1.2)) →
      holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) ≤
        ENNReal.ofReal A →
      (∀ p ∈ Metric.ball (0 : E7) 1, ∀ v : E7,
        A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2) →
      (∀ p ∈ Metric.ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p)) →
      holderENormOn 2 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ I.P) (phiC S F)) p) ≤
        ENNReal.ofReal (K' A * |Scales.τ₀ I.P| * e') := by
  exact sblsga_torsion3_field I S F h hK

/-- Monotonicity of `BulkChartSmall` in the size. -/
theorem sbla_bcs_mono {I : ConstructionInput} {K : ℝ → ℝ} {lo : ℝ} {k : ℕ}
    {om : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ k} {j : ℕ} {e e' : ℝ} (hK : ∀ A, 0 ≤ K A) (he : e ≤ e')
    (h : BulkChartSmall I K lo om j e) : BulkChartSmall I K lo om j e' := by
  intro Φ s A hs hΦ hr h1 h2 h3
  exact (h Φ s A hs hΦ hr h1 h2 h3).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (hK A)))

end Approx
end EinsteinSmallDiameter
