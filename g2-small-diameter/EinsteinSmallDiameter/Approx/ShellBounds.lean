import EinsteinSmallDiameter.Approx.ShellReduce
import EinsteinSmallDiameter.Approx.BulkTorsionReduce
import EinsteinSmallDiameter.Approx.ShellBoundsDefs
import EinsteinSmallDiameter.Approx.ShellBoundsAux2
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesGlue
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesAssembly

/-!
# The band `r_c ≤ r ≤ 4r_c` on the bulk side: bulk charts straddling `r = 2r_c`

**The gap.** Bulk-type charts whose ball meets both `{r < 2r_c}` and `{r > 2r_c}` are covered neither by
`shell_torsion3` (core cover, ends at `r₁ = 2r_c`) nor by `bt_far` (`φ_app = φ_add` only on `{r ≥ 2r_c}`).

**The construction.**
1. The concrete atlas uses core-type charts for centres with `r < 3r_c/2` (balls inside `{r < 2r_c}`) and bulk-type charts
   only for centres with `r ≥ 3r_c/2`, whose balls lie in `{r ≥ r_c}`: `CoverAtlas3` (bulk threshold `r_c` instead of
   `L_T/64`), delivered by `AtlasFamily.exists_famAtlas_models3`.
2. On `{r ≥ r_c}` the approximate solution is `φ_add − dG − E` on the bulk cover with `G = (1−χ_c)Γ`, `E = (1−χ_c)D`
   transported from `ShellData` (they vanish for `r ≥ 2r_c`): `TubeData` (chart-universal bounds `BulkChartSmall` with
   the reference structure `φ_add`). It is produced together with the cover forms (`coverFormsT_of_shellData`) and transported to `ApproxSolution` (`TubeBounds`).
3. `bt_band`: for a bulk chart with ball in `{r ≥ r_c}`, `T₁(φ_app) = T₁(φ_add) − dE − τ₀(Θ(φ_add − dG − E) − Θ(φ_add))`;
   the first term by the bulk analysis in ANY bulk chart (`bt_chart_add`, proved from the `bt_*` lemmas exactly as
   `bt_far`), the rest by `TubeData` (`bt_band_diff`); `ρ(x) ≥ r_c` on such charts, so `s⁻¹|τ₀|r_c ≲ |τ₀|`.

The diameter gap (`bulk_speed_shell`, band `L_T/16 ≤ r ≤ 2r_c`) is handled separately in `ShellBoundsDiam.lean`
(order `0` only, through the core-side `close` and the geometric comparison of `g_prod` with the bulk coframe), because
the band reaches below `r_c`, where `ShellData` records no relation between `φ_app` and `φ_add`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

/-- **Lemma (assembly of the approximate solution).** From shell data,
cover forms with error `C'·err` AND their band data.
Proof plan: `φC F := φ_core + d(χ_cΓ_F) + χ_c D_F` (`χ_c = 1 − cutoff(g_s r_Y/r_c)`); `φB := φ_add`
where `r ≥ 2r_c` and the transported `φC F` (through the local lifts of `split`) where `r < 2r_c`: on the overlap
`φ_add = φ_core + dΓ + D` makes the two descriptions agree where `χ_c = 1`; invariance from `φ₁_inv`, `aCore_inv`,
`Γ_inv`, `D_inv`; `close`, `close3` from `core_small`, `Γ_small`, `dΓ_small`, `D_small` (product rule, `|dχ_c| ≤ C/r_c`;
the cut-off's chart bounds need `|∇^j r_Y| ≤ C r_Y^{1−j}` on the end, which depends on the package: hence `hY`);
torsion: `T₁(φ_app) = dχ_c∧D + χ_cT₁(φ_add) + τ₀[(1 − χ_c)ψ_prod + χ_cΘ(φ_add) − Θ(φ_app)]` (`φ₁_eq`), with
`bulk_torsion_pointwise'`; positivity by openness. Band data: `G := (1−χ_c)Γ`, `E := (1−χ_c)D` transported to the bulk
cover (well defined by invariance, extended by `0` for `r ≥ 2r_c`); identity `φB = φ_add − dG − E` on `{r ≥ r_c}`
from `split`; bounds by the chart transfer between the core and bulk covers on the band (`ShellReduce.PointRef`,
`ccs_of_pointRef`: `φ_add` and `ν_*φ_prod` are close there, so the admissible charts of the two sides coincide up
to `A ↦ 2A`). -/
theorem coverFormsT_of_shellData {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH) {C N₀ : ℝ} {K : ℝ → ℝ}
    (hS : ∀ N : ℕ, N₀ ≤ N → ∃ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) :
    ∃ (C' N₀' : ℝ) (K' Kt : ℝ → ℝ), ∀ N : ℕ, N₀' ≤ N → ∃ Cf : CoverForms (Is N) K',
      Cf.err = C' * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ∧ TubeData (Is N) Cf.φB Cf.err Kt :=
  -- `hS` is not used: the shell data come with the lower band from `sbld_exists_shellData3`
  sbla_coverFormsT_family hI hF hY

/-- **Lemma (generic gluing and naturality; strengthens `SolutionParts.approxSolution_of_coverForms`).** Cover
forms glue to an approximate solution whose pull-back to the bulk cover is `φB`.
Proof plan: that of `approxSolution_of_coverForms` (descend `φB`, `φC F`, glue over `I.glueMap`); the identity
`bulkMap^*φ = φB` is step (1) of that plan. -/
theorem approxSolution_of_coverForms_pull (I : ConstructionInput) {K : ℝ → ℝ} (Cf : CoverForms I K) :
    ∃ S : ApproxSolution I (l4Inputs I) K, S.err = Cf.err ∧
      ∀ p, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) S.φ) p = atPoint Cf.φB p :=
  sblg_approxSolution_pull I Cf

/-- Band data transfer along an equality of the forms. -/
theorem tubeData_congr (I : ConstructionInput) {φ φ' : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3}
    {err : ℝ} {Kt : ℝ → ℝ} (h : TubeData I φ err Kt) (he : ∀ p, atPoint φ' p = atPoint φ p) :
    TubeData I φ' err Kt := by
  obtain ⟨G, E, hG, hE, heq, h1, h2⟩ := h
  exact ⟨G, E, hG, hE, fun p hp ↦ (he p).trans (heq p hp), h1, h2⟩

/-- **The approximate solutions with band data** (from `exists_shellData''`, `coverFormsT_of_shellData`,
`approxSolution_of_coverForms_pull`). -/
theorem exists_approxSolutionT {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C N₀ : ℝ) (K Kt : ℝ → ℝ), ∀ N : ℕ, N₀ ≤ N → ∃ S : ApproxSolution (Is N) (l4Inputs (Is N)) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ∧ TubeBounds S Kt := by
  obtain ⟨C, N₀, K, hS⟩ := exists_shellData'' hI hF hY
  obtain ⟨C', N₀', K', Kt, h⟩ := coverFormsT_of_shellData hI hF hY hS
  refine ⟨C', N₀', K', Kt, fun N hN ↦ ?_⟩
  obtain ⟨Cf, hCf, hT⟩ := h N hN
  obtain ⟨S, hS1, hS2⟩ := approxSolution_of_coverForms_pull (Is N) Cf
  refine ⟨S, hS1.trans hCf, ?_⟩
  unfold TubeBounds
  rw [hS1]
  exact tubeData_congr _ hT hS2

/-- **The family of approximate solutions with band data** (replaces `Verify.exists_solFamily` at the top). -/
theorem exists_solFamilyT {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (Sf : SolFamily Is) (Kt : ℝ → ℝ), ∀ k, TubeBounds (Sf.S k) Kt := by
  obtain ⟨C, N₀, K, Kt, h⟩ := exists_approxSolutionT hI hF hY
  have hN : ∀ k : ℕ, N₀ ≤ ((k + ⌈N₀⌉₊ : ℕ) : ℝ) := fun k ↦ by
    have := Nat.le_ceil N₀
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  choose S hS hT using fun k : ℕ ↦ h (k + ⌈N₀⌉₊) (hN k)
  exact ⟨⟨⌈N₀⌉₊, K, C, S, hS⟩, Kt, hT⟩

variable {Is : ℕ → ConstructionInput}

/-- **The explicit atlas with bulk charts away from the shell**: `CoverAtlas` with the bulk threshold `r_c` instead of
`L_T/64` (supplied by `AtlasFamily.exists_famAtlas_models3`). -/
def CoverAtlas3 (hI : FamilyScales Is) (Sf : SolFamily Is) (G : HGeometry (Sf.datum hI) α₀) : Prop :=
  ∃ A₀ : ℝ, ∀ k (x : (Sf.datum hI k).M),
    (∃ Φ : E7 → BulkCover (Is (k + Sf.N₀)).D, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ ∧
      (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ ∧
      (∀ p ∈ ball (0 : E7) G.c₀, Scales.rc (Is (k + Sf.N₀)).P ≤
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p))) ∧
      holderENormOn 3 0 (ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) ≤
          ENNReal.ofReal A₀ ∧
      ∀ p ∈ ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) v‖ ^ 2) ∨
    (∃ (F : Fam) (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ ∧ (G.atlas k).chart x = Sf.coreMapD hI k F ∘ Φ ∧
      CoreRegion hI Sf k G.c₀ Φ ∧
      (∀ p ∈ ball (0 : E7) G.c₀, (Sf.datum hI k).ρ x ≤ 2 * max (Is (k + Sf.N₀)).P.gs
          ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ p).1.2)) ∧
      holderENormOn 3 0 (ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
          chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) ≤ ENNReal.ofReal A₀ ∧
      ∀ p ∈ ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
          chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) v‖ ^ 2)

/-- `CoverAtlas3` implies `CoverAtlas` (`L_T/64 ≤ r_c = L_T/8`). -/
theorem coverAtlas_of_3 (hI : FamilyScales Is) (Sf : SolFamily Is) (G : HGeometry (Sf.datum hI) α₀)
    (h : CoverAtlas3 hI Sf G) : CoverAtlas hI Sf G := by
  obtain ⟨A₀, hA⟩ := h
  refine ⟨A₀, fun k x ↦ ?_⟩
  rcases hA k x with ⟨Φ, hΦ, hc, hr, h3, hm⟩ | hcore
  · refine Or.inl ⟨Φ, hΦ, hc, fun p hp ↦ le_trans ?_ (hr p hp), h3, hm⟩
    have := (Is (k + Sf.N₀)).P.LT_pos
    show (Is (k + Sf.N₀)).P.LT / 64 ≤ Scales.rc (Is (k + Sf.N₀)).P
    unfold Scales.rc; linarith
  · exact Or.inr hcore

/-- **The bulk torsion in ANY bulk-type chart of the atlas** (`φ_add` itself, not `φ_app`; from the `bt_*`
lemmas exactly as `bt_far`, without `bt_transfer`). -/
theorem bt_chart_add (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (G : HGeometry (Sf.datum hI) α₀) (A₀ : ℝ) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k → ∀ (x : (Sf.datum hI k).M)
      (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D), ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ →
      (∀ p ∈ ball (0 : E7) G.c₀, (Is (k + Sf.N₀)).P.LT / 64 ≤
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p))) →
      holderENormOn 3 0 (Metric.ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) ≤
          ENNReal.ofReal A₀ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) v‖ ^ 2) →
      holderENormOn 1 α₀ (ball 0 G.c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is (k + Sf.N₀)).P) (phiAdd (Is (k + Sf.N₀)))) p) ≤
        torsionRHS (Sf.datum hI k) C := by
  obtain ⟨Ct, Nt, hCt, ht⟩ := bt_tStd_bound hI hF
  obtain ⟨δ₁, K₁, hδ₁, -, -, hK₁⟩ := bt_aStd_bound
  obtain ⟨Nc, hNc⟩ := bt_cvec_near hI hδ₁
  obtain ⟨K, k₁, hKc⟩ := bt_chart_norm hI hF Sf G A₀
  obtain ⟨k₂, hk₂⟩ := bt_index_large (max Nt Nc) Sf.N₀
  refine ⟨K * Ct, max k₁ k₂, fun k hk x Φ hΦ hch hy64 h3 hm ↦ ?_⟩
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 := hk₂ k ((le_max_right _ _).trans hk)
  have hNt : Nt ≤ ((k + Sf.N₀ : ℕ) : ℝ) := (le_max_left _ _).trans hk2
  have hNc' : Nc ≤ ((k + Sf.N₀ : ℕ) : ℝ) := (le_max_right _ _).trans hk2
  have hLT := (Is (k + Sf.N₀)).P.LT_pos
  set B : ℝ := |Scales.τ₀ (Is (k + Sf.N₀)).P| * (Ct * (Scales.ε (Is (k + Sf.N₀)).P *
    Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P))) with hB
  have hεlog : 0 ≤ Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) := by
    have hg0 : 0 < (Is (k + Sf.N₀)).P.gs := (Sf.datum hI k).gs_pos
    have hglt : (Is (k + Sf.N₀)).P.gs < (Is (k + Sf.N₀)).P.LT := (Sf.datum hI k).gs_lt
    have hε0 : 0 < Scales.ε (Is (k + Sf.N₀)).P := div_pos hg0 hLT
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    unfold Scales.ε
    rw [one_div_div, le_div_iff₀ hg0]; linarith
  have hB0 : 0 ≤ B := by positivity
  have hnorm := hKc k hk1 x Φ hΦ hch (fun p hp ↦ hy64 p hp) h3 hm (tStd (Is (k + Sf.N₀))) B hB0
    (bt_tStd_smooth' hI hF (k + Sf.N₀))
    (fun p hp l hl ↦ ht (k + Sf.N₀) hNt _ (hy64 p hp) l hl)
    (fun p hp ↦ by
      obtain ⟨hnear, hrpos⟩ := hNc (k + Sf.N₀) hNc' _ (hy64 p hp)
      have hb1 : cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D (Φ p)) ∈
          Metric.ball (1 : Fin 4 → ℝ) δ₁ := by
        rw [mem_ball_iff_norm]; exact hnear
      exact bt_identity (Is (k + Sf.N₀)) (Φ p) (fun F ↦ bt_hF_smooth hI (k + Sf.N₀) F _ hrpos) (hK₁ _ hb1).1)
  refine hnorm.trans (le_of_eq ?_)
  unfold torsionRHS
  congr 1
  have hd : (Sf.datum hI k).gs = (Is (k + Sf.N₀)).P.gs ∧ (Sf.datum hI k).LT = (Is (k + Sf.N₀)).P.LT ∧
      (Sf.datum hI k).τ₀ = Scales.τ₀ (Is (k + Sf.N₀)).P := ⟨rfl, rfl, rfl⟩
  rw [hd.1, hd.2.1, hd.2.2, hB]
  unfold Scales.ε
  rw [one_div_div]
  ring

/-- Pointwise naturality of `T₁` of an arbitrary datum under a local diffeomorphism `f`, read through `Φ`. -/
theorem bt_transfer_pt_gen (D : G2Datum) {N : Type} [TopologicalSpace N] [ChartedSpace E7 N]
    [IsManifold 𝓘(ℝ, E7) ∞ N] (f : N → D.M) (hf : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ f)
    (hld : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ f) (Φ : E7 → N)
    (hΦ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ) (p : E7) :
    chartReading (f ∘ Φ) D.T₁ p =
      chartReading Φ (torsionOf D.τ₀ (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) f D.φ)) p := by
  rw [apa_reading_comp D.toSevenManifold f hf Φ hΦ _ p]
  have h2 := apa_T1_pull D f hf hld (Φ p)
  unfold chartReading
  refine congrArg (fun w : Alt 4 => w.compContinuousLinearMap (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p)) ?_
  exact h2

theorem bt_datum_tau (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) :
    (Sf.datum hI k).τ₀ = Scales.τ₀ (Is (k + Sf.N₀)).P := rfl

/-- **Lemma (naturality, general form of `bt_transfer`).** For a bulk-type chart `Φ_x = bulkMap ∘ Φ`, the chart
norm of `T₁(φ_app)` is that of `T₁(bulkMap^*φ_app)` read through `Φ` (no region condition).
Proof plan: `chartReading (bulkMap ∘ Φ) T₁ = chartReading Φ (bulkMap^*T₁)` (`apa_read_pull`-type chain rule),
`bulkMap^*(dφ) = d(bulkMap^*φ)` (`TauCeti.mpullback_mextDeriv`, `bulkMap_smooth`), `bulkMap^*Θ(φ) = Θ(bulkMap^*φ)`
(`ThetaSmooth.Theta_pullAlt`, invertible differential: `bulkMap_localDiffeo`); `D.T₁ = torsionOf D.τ₀ D.φ` by
definition. -/
theorem bt_transfer_gen (hI : FamilyScales Is) (Sf : SolFamily Is) (G : HGeometry (Sf.datum hI) α₀)
    (k : ℕ) (x : (Sf.datum hI k).M) (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D)
    (hΦ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ) (hch : (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ) :
    torsionChart (Sf.datum hI k) (G.atlas k) x =
      holderENormOn 1 α₀ (ball 0 G.c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is (k + Sf.N₀)).P)
          (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is (k + Sf.N₀))) (Sf.S k).φ)) p) := by
  unfold torsionChart
  rw [hch]
  refine holderENormOn_congr_open 1 α₀ Metric.isOpen_ball (fun p _ => ?_)
  have hf0 : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (Sf.bulkMapD hI k) := bulkMap_smooth _
  have hld : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (Sf.bulkMapD hI k) := bulkMap_localDiffeo _
  have h := bt_transfer_pt_gen (Sf.datum hI k) (Sf.bulkMapD hI k) hf0 hld Φ hΦ p
  rw [bt_datum_tau] at h
  exact congrArg (fun w => ((Sf.datum hI k).ρ x)⁻¹ ^ 4 • w) h

/-- **Lemma (the band difference).** For a bulk-type chart with ball in `{r ≥ r_c}` and the `CoverAtlas`
bounds `A₀`, the chart norm of `T₁(bulkMap^*φ_app)` exceeds that of `T₁(φ_add)` by at most `C|τ₀|ε log(1/ε)`.
Proof plan: `TubeBounds`: on the ball `bulkMap^*φ_app = φ_add − dG − E`, so (naturality of `d` on the open ball)
`T₁(φ_app) − T₁(φ_add) = −dE − τ₀(Θ(φ_add − dG − E) − Θ(φ_add))`. Dilate the chart by `c₀` and use the scale
`s = c₀ρ(x)/2` (as in `torsion_chart_coreShell`; `s ≤ rmin` on the ball from `rho_compare` and `ρ ≤ r` for `r ≥ g_s`;
positivity of the reading from `isInvertible` and `bt_phiAdd_pos_norm`); `BulkChartSmall` gives
`‖s⁻²Φ^*G‖_{C³} ≤ Kt(A)r_c err`, `‖s⁻³Φ^*E‖_{C³} ≤ Kt(A)|τ₀|r_c err`; `ρ(x) ≥ r_c` (centre in `{r ≥ r_c}`, `L_b > r_c`), so
`‖s⁻⁴Φ^*dE‖_{C²} ≤ C|τ₀|err` and `‖s⁻³Φ^*(dG + E)‖_{C²} ≤ C err`; the `Θ`-difference by `AtlasPartsAux5.apa5_theta_comp`
(admissible compact set, for `err ≤ δ`, i.e. `k ≥ k₀`); `C² ⇒ C^{1,α}` (`AtlasPartsAux.apa_c2_c1`) and the triangle
inequality for `holderENormOn`. `err = Sf.C ε log(1/ε)`. -/
theorem bt_band_diff (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (G : HGeometry (Sf.datum hI) α₀) (A₀ : ℝ) {Kt : ℝ → ℝ} (hT : ∀ k, TubeBounds (Sf.S k) Kt) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k → ∀ (x : (Sf.datum hI k).M)
      (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D), ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ →
      (∀ p ∈ ball (0 : E7) G.c₀, Scales.rc (Is (k + Sf.N₀)).P ≤
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p))) →
      holderENormOn 3 0 (ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) ≤
          ENNReal.ofReal A₀ →
      (∀ p ∈ ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) v‖ ^ 2) →
      holderENormOn 1 α₀ (ball 0 G.c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is (k + Sf.N₀)).P)
          (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is (k + Sf.N₀))) (Sf.S k).φ)) p) ≤
      holderENormOn 1 α₀ (ball 0 G.c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is (k + Sf.N₀)).P) (phiAdd (Is (k + Sf.N₀)))) p) +
        torsionRHS (Sf.datum hI k) C :=
  ShellBoundsAux.sba_band_diff hI hF Sf G A₀ hT

theorem torsionRHS_mono (D : G2Datum) {C C' : ℝ} (h : C ≤ C') : torsionRHS D C ≤ torsionRHS D C' := by
  rw [torsionRHS_eq, torsionRHS_eq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (torsionP_pos D).le)

theorem torsionRHS_add (D : G2Datum) {C C' : ℝ} (h : 0 ≤ C) (h' : 0 ≤ C') :
    torsionRHS D C + torsionRHS D C' = torsionRHS D (C + C') := by
  rw [torsionRHS_eq, torsionRHS_eq, torsionRHS_eq, ← ENNReal.ofReal_add
    (mul_nonneg h (torsionP_pos D).le) (mul_nonneg h' (torsionP_pos D).le)]
  congr 1; ring

/-- **The band charts** (from `bt_transfer_gen`, `bt_chart_add`, `bt_band_diff`). -/
theorem bt_band (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (G : HGeometry (Sf.datum hI) α₀) (hG : CoverAtlas hI Sf G) (A₀ : ℝ) {Kt : ℝ → ℝ}
    (hT : ∀ k, TubeBounds (Sf.S k) Kt) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k → ∀ (x : (Sf.datum hI k).M)
      (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D), ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ →
      (∀ p ∈ ball (0 : E7) G.c₀, Scales.rc (Is (k + Sf.N₀)).P ≤
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p))) →
      holderENormOn 3 0 (ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) ≤
          ENNReal.ofReal A₀ →
      (∀ p ∈ ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) v‖ ^ 2) →
      torsionChart (Sf.datum hI k) (G.atlas k) x ≤ torsionRHS (Sf.datum hI k) C := by
  obtain ⟨C₁, k₁, h₁⟩ := bt_chart_add hI hF Sf G A₀
  obtain ⟨C₂, k₂, h₂⟩ := bt_band_diff hI hF Sf G A₀ hT
  refine ⟨max C₁ 0 + max C₂ 0, max k₁ k₂, fun k hk x Φ hΦ hch hr h3 hm ↦ ?_⟩
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans hk
  have h64 : ∀ p ∈ ball (0 : E7) G.c₀, (Is (k + Sf.N₀)).P.LT / 64 ≤
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ p)) := by
    intro p hp
    refine le_trans ?_ (hr p hp)
    have := (Is (k + Sf.N₀)).P.LT_pos
    unfold Scales.rc; linarith
  rw [bt_transfer_gen hI Sf G k x Φ hΦ hch, ← torsionRHS_add _ (le_max_right _ _) (le_max_right _ _)]
  refine (h₂ k hk2 x Φ hΦ hch hr h3 hm).trans (add_le_add ?_ (torsionRHS_mono _ (le_max_left _ _)))
  exact (h₁ k hk1 x Φ hΦ hch h64 h3 hm).trans (torsionRHS_mono _ (le_max_left _ _))

/-- **Bulk-type charts with ball in `{r ≥ r_c}`** (from `bt_far`, `bt_band`, `bt_early`; replaces
`AtlasParts.torsion_chart_bulkType` for atlases with `CoverAtlas3`). -/
theorem torsion_chart_bulkType3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (Sf : SolFamily Is) (G : HGeometry (Sf.datum hI) α₀) (hG : CoverAtlas hI Sf G) (A₀ : ℝ) {Kt : ℝ → ℝ}
    (hT : ∀ k, TubeBounds (Sf.S k) Kt) :
    ∃ C : ℝ, ∀ k (x : (Sf.datum hI k).M) (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D),
      ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ → (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ →
      (∀ p ∈ ball (0 : E7) G.c₀, Scales.rc (Is (k + Sf.N₀)).P ≤
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p))) →
      holderENormOn 3 0 (ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) ≤
          ENNReal.ofReal A₀ →
      (∀ p ∈ ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) v‖ ^ 2) →
      torsionChart (Sf.datum hI k) (G.atlas k) x ≤ torsionRHS (Sf.datum hI k) C := by
  obtain ⟨C₁, k₁, h1⟩ := bt_far hI hF Sf G A₀
  obtain ⟨C₂, k₂, h2⟩ := bt_band hI hF Sf G hG A₀ hT
  choose Ck hCk using fun k ↦ bt_early hI Sf G k
  set K := max k₁ k₂ with hKdef
  set S : ℝ := ∑ k ∈ Finset.range K, |Ck k| / torsionP (Sf.datum hI k) with hS
  refine ⟨max (max C₁ C₂) S, fun k x Φ hΦ hch hr h3 hm ↦ ?_⟩
  have hP := torsionP_pos (Sf.datum hI k)
  by_cases hk : K ≤ k
  · have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
    have hk2 : k₂ ≤ k := (le_max_right _ _).trans hk
    by_cases hfar : ∀ p ∈ ball (0 : E7) G.c₀, 2 * Scales.rc (Is (k + Sf.N₀)).P <
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p))
    · exact (h1 k hk1 x Φ hΦ hch hfar h3 hm).trans
        (torsionRHS_mono _ ((le_max_left _ _).trans (le_max_left _ _)))
    · exact (h2 k hk2 x Φ hΦ hch hr h3 hm).trans
        (torsionRHS_mono _ ((le_max_right _ _).trans (le_max_left _ _)))
  · have hk := not_le.mp hk
    rw [torsionRHS_eq]
    refine (hCk k x).trans (ENNReal.ofReal_le_ofReal ?_)
    have hterm : |Ck k| / torsionP (Sf.datum hI k) ≤ S :=
      Finset.single_le_sum (f := fun k ↦ |Ck k| / torsionP (Sf.datum hI k))
        (fun j _ ↦ div_nonneg (abs_nonneg _) (torsionP_pos _).le) (Finset.mem_range.mpr hk)
    have h4 : |Ck k| = (|Ck k| / torsionP (Sf.datum hI k)) * torsionP (Sf.datum hI k) := by
      field_simp
    calc Ck k ≤ |Ck k| := le_abs_self _
      _ = (|Ck k| / torsionP (Sf.datum hI k)) * torsionP (Sf.datum hI k) := h4
      _ ≤ S * torsionP (Sf.datum hI k) := mul_le_mul_of_nonneg_right hterm hP.le
      _ ≤ max (max C₁ C₂) S * torsionP (Sf.datum hI k) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le

/-- **The torsion assumption for an atlas with `CoverAtlas3` and band data** (replaces `AtlasParts.fam_torsion2` at the top). -/
theorem fam_torsion3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (G : HGeometry (Sf.datum hI) α₀) (hG3 : CoverAtlas3 hI Sf G) {Kt : ℝ → ℝ}
    (hT : ∀ k, TubeBounds (Sf.S k) Kt) : HTorsion (Sf.datum hI) α₀ G δ₀ := by
  have hG := coverAtlas_of_3 hI Sf G hG3
  obtain ⟨A₀, hA⟩ := hG3
  obtain ⟨C1, h1⟩ := torsion_chart_bulkType3 hI hF Sf G hG A₀ hT
  obtain ⟨C2, h2⟩ := torsion_chart_coreType hI hF Sf G A₀
  obtain ⟨hr1, hr2⟩ := torsion_rate hI Sf
  set C := max C1 C2 with hC
  refine ⟨⟨fun k ↦ C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT *
      Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)), ?_, ?_, fun k ↦ ?_⟩⟩
  · simpa using hr1.const_mul C
  · have := hr2.const_mul C
    simp only [mul_zero] at this
    refine this.congr fun k ↦ ?_
    ring
  · have hE := epsLog_nonneg (Sf.datum hI k)
    have hτ : 0 ≤ |(Sf.datum hI k).τ₀| := abs_nonneg _
    have key : ∀ Ci : ℝ, Ci ≤ C →
        ENNReal.ofReal (Ci * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
          Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs) * |(Sf.datum hI k).τ₀|) ≤
        ENNReal.ofReal (C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT *
          Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)) * |(Sf.datum hI k).τ₀|) := by
      intro Ci hCi
      apply ENNReal.ofReal_le_ofReal
      have := mul_le_mul_of_nonneg_right hCi hE
      calc Ci * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
            Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs) * |(Sf.datum hI k).τ₀|
          = Ci * ((Sf.datum hI k).gs / (Sf.datum hI k).LT *
            Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)) * |(Sf.datum hI k).τ₀| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this hτ
    unfold ScaleAtlas.weightedNorm
    refine iSup_le fun x ↦ ?_
    have hw : ((Sf.datum hI k).w 0 x)⁻¹ * (Sf.datum hI k).ρ x ^ (0 : ℝ) = 1 := by
      simp [G2Datum.w]
    rw [hw, ENNReal.ofReal_one, one_mul]
    change torsionChart (Sf.datum hI k) (G.atlas k) x ≤ _
    rcases hA k x with ⟨Φ, hΦ, hc, hr, h3, hm⟩ | ⟨F, Φ, hΦ, hc, hreg, hρ, hC3, hmet⟩
    · refine (h1 k x Φ hΦ hc hr h3 hm).trans ?_
      rw [torsionRHS]
      exact key C1 (le_max_left _ _)
    · exact (h2 k x F Φ hΦ hc hreg hρ hC3 hmet).trans (key C2 (le_max_right _ _))

end Approx
end EinsteinSmallDiameter
