import EinsteinSmallDiameter.Approx.AtlasRawGeneric
import EinsteinSmallDiameter.Approx.AtlasBulkAux9
import EinsteinSmallDiameter.Approx.ShellBoundsDefs4
import EinsteinSmallDiameter.Approx.AtlasBulkKernelTail
import EinsteinSmallDiameter.Approx.AtlasBulkCoverTail
import EinsteinSmallDiameter.Approx.AtlasBulkRawAux6
import EinsteinSmallDiameter.Approx.AtlasModelsLeaves
import EinsteinSmallDiameter.Approx.AtlasEndKernelAux6

/-!
# Lemmas of the atlas chart families: bulk

Per family type (bulk `B*`, core end `CE*`, core compact `CC*`): smoothness
of the raw family on valid pieces, compactness of the parameter set, the scale-atlas clauses (`GoodScaleChart`), the
clauses of `CoverAtlas3` and `KernelAtlas`, and the existence of finitely many valid pieces covering the regime
(`r ≥ 3r_c/2`, `3R/2 ≤ r ≤ 3r_c/2`, `r ≤ 3R/2`). Then transitions (A5) and models (A1′)–(A8) for every atlas all of
whose charts are family charts (`IsFamChart`): the lemmas `famAtlas_transitions`, `famAtlas_models`
(the blow-up models lemma). Monotonicity in the constants: `GoodScaleChart.mono`,
`CoverClause3.mono`, `KernelClause.mono`.

Constants: `c₀` is common to all families (each lemma gives a threshold, the parent takes the minimum); `C₀`, `A₀`, `A₁`
may depend on `c₀` (and on the bound `Cy` of the core compact pieces), never on the member `k` or the piece.

**Tail of the family.** The bulk statements
that need curvature bounds (`raw`, `cover`, `kernel`) are true only for LATE members (`N ≥ N₁`: `|c_F − 1| ≤ ½`, curvature
jets `cn_FF_jets`/`bt_beta_bound_proved`, `4R ≤ r_c`, small `err`), and the library bounds have the form `∃ C N₀, ∀ N ≥ N₀`
with `N₀` independent of the family `Sf` and of `c₀`. So they are stated as TAIL lemmas (`bulk_raw_tail`,
`bulk_cover_tail`, `bulk_kernel_tail`: `∃ N₁, ∀ Sf, N₁ ≤ Sf.N₀ → [statement for all k]`), bundled into `BulkTail hI Sf`
(`exists_bulkTail`), and the consumers take `hB : BulkTail hI Sf`; the top (`Top.target_of_inputs`) chooses the family with
`Sf.N₀ ≥ N₁` (`TopChain.exists_solFamilyT_ge`). No early-member statement is needed in the bulk.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-! ### Bulk family -/

/-- **B1.** The bulk family of a valid piece is smooth on `E8 × E7`.
Proof plan: `hLift` is smooth in `(w, p)` (`cofr` smooth — coframe forms smooth — and invertible, `bt_cofr_iso`;
`ContinuousLinearMap.inverse` smooth on invertibles, `contDiffAt_ring_inverse`-type); `hFlow` is smooth where the flow is
defined (Tau Ceti `contMDiffAt_flowOf_comp`, `isOpen_flowDomain`); the squashed parameters stay in a compact set on which
the flow is defined up to time `1`: the base curve of the horizontal flow is the left-invariant flow of `H` (coframe
speed `|w|`), which stays in `{rmin ≥ r_c}` by the margin of `BulkPieceOK` (`rmin` `2`-Lipschitz in the coframe:
check `|d rPlane|_{coframe} ≤ 1 + 2m̃ r` from `XP` and `eta`, `m̃L_b ≤ 1/8`), and a maximal horizontal trajectory over
a compact part of the base cannot escape (`D.proj` proper over compact sets: compact fibres). `rotB` smooth
(`rot_smooth_joint`), `sqBall`, `sqIcc` smooth (`Real.smoothTransition.contDiff`), `bulkMap_smooth`. -/
theorem bulkPsi_smooth (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B) :
    ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₇ ∞ (fun qv : E8 × E7 ↦ bulkPsi I c₀ B qv.1 qv.2) :=
  abx_bulkPsi_smooth I c₀ B hB

/-- **B2.** The parameter set of a valid bulk piece is compact: closed (continuity of
`q ↦ rhoI (bulkPsi q 0)`, from `bulkPsi_smooth`; `rhoI` continuous: `I.rM` continuous) and bounded (all eight
coordinates bounded: `q06`, `q 6`, `q 7`; `EuclideanSpace` norm). -/
theorem bulkKp_compact (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B) :
    IsCompact (bulkKp I c₀ B) :=
  abx_bulkKp_compact I c₀ B hB

/-- **The bulk statements for a family all of whose members are late** For every member `k`, every valid bulk piece and every parameter: raw charts
(`raw`), the bulk alternative of `CoverClause3` (`cover`) and of `KernelClause` (`kernel`), each with one constant for
all `k` (depending on `c₀` only). Supplied by `exists_bulkTail` for every family with `Sf.N₀ ≥ N₁`; consumed by
`bulk_raw`, `bulk_good`, `bulk_cover_clause`, `bulk_kernel_clause`. -/
structure BulkTail (hI : FamilyScales Is) (Sf : SolFamily Is) : Prop where
  raw : ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A, 0 < A ∧ ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
    BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
      ∃ raw, RawChart (Sf.datum hI k) c₀ A (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q) raw
  cover : ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
    BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
      CoverClause3 hI Sf k c₀ A₀ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q)
  kernel : ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A₁ : ℝ, ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
    BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
      KernelClause hI Sf k c₀ A₁ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q)
  /-- Models in threshold form (the blow-up models lemma): the
  statement consumed by `famAtlas_models`, filled by `AtlasModelsLeaves.models_tail`. -/
  models : ModelsStmt hI Sf
  /-- Kernel clause of the core-end charts in tail form (`AtlasEndKernelAux6.coreEnd_kernel_tail'`: the jets of
  the gauge potential, `GaugeExtX.gaugeA_jets`, hold for late members only). Consumed by `coreEnd_kernel_clause`. -/
  endKernel : ∃ cE > 0, ∀ c₀ ∈ Set.Ioc 0 cE, ∃ A₁ : ℝ, ∀ k (B : CoreEndPiece (Is (k + Sf.N₀))),
    CoreEndPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ B,
      3 * (Is (k + Sf.N₀)).P.R / 2 ≤ (Sf.datum hI k).r (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0) →
      KernelClause hI Sf k c₀ A₁ (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0) (coreEndPsi (Is (k + Sf.N₀)) c₀ B q)

/-- **B3 (tail form).** There is `N₁` (depending on
the error constant `C`, the function `K` of the approximate solutions and the band function `Kt`, NOT on the family `Sf`
nor on `c₀`) such that for every family with these constants, band data and `Sf.N₀ ≥ N₁`, the raw charts of all valid bulk
pieces of all members exist with one constant `A` (depending on `c₀`).
Proof plan: `raw = bulkMap ∘ bulkChartUp (bulkCentre B q) s̃` with `s̃ = q 7 = ρ(x)` (squash identity on
the parameter set). (1) Exponential gauge: `s⁻¹raw̃^*eᵃ = dvᵃ − ½ s c^a_{bc}vᵇdvᶜ`, `s⁻¹raw̃^*θ̃ = dv⁰ + s⁻¹𝔞`,
`|∇ᵏ𝔞| ≤ C(m̃s + g_s/s + ε)` (the charts lemma, (1)–(2); `bt_beta_bound`, curvature bounds via `hF`), all on `B(0, 2c₀)`
(margin of `BulkPieceOK`, `abx_rmin_chart`; `abx_bulk_e_raw`). (2) `s⁻³raw̃^*φ_add` is `C³`-bounded, positive, metric
`≍ eucl` (`|c_F − 1| ≤ ½`, `bt_cvec_near`; order-3 jets: `AtlasBulkJet3Aux*`). (3) `φ_app = φ_add` where `rmin ≥ 2r_c`
(`ApproxSolution.bulk_eq`); on the band `r_c ≤ rmin ≤ 2r_c`, `bulkMap^*φ_app = φ_add − dG − E` (order-4 band data
`TubeBounds4`; `TubeBounds` (order 3) is not enough: `C³` of the `φ_app` reading needs `C⁴` of `G`).
`C³` part: `BulkChartSmall … G 4` on the raw chart rescaled to the unit ball (scale `s' = 2c₀ρ`, `ρ ≥ r_c/2` in the band;
`s⁻³Φ^*dG = s⁻¹d(s⁻²Φ^*G)` costs `r_c/s' ≲ 1/c₀`), absorbed into `A` (may depend on `c₀`). Positivity is free
(`ApproxSolution.positive`, raw is a local diffeomorphism). Metric part (threshold must NOT depend on `c₀`): the POINTWISE
clause of `TubeData4`, `|dG + E|_{g_add} ≤ Cp·err` on `{rmin ≥ r_c}`, converted to the reading by `sba_reading_id`-type
`frame` calculus (template `AtlasEndRawAux16.appRaw_generic`); `err = C ε log(1/ε) → 0` (`Sf.err_eq`, `hC`), so for
`N ≥ N₁` the perturbation is below half the margin of (2). (4) `rho`: `rmin` moves by
`≤ 2·(coframe length) ≤ 4c₀s`, `ρ = min(r, L_b)`, `c₀ ≤ 1/16`. -/
theorem bulk_raw_tail (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
    ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A, 0 < A ∧ ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
      BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q) raw :=
  abr_bulk_raw_tail' hI hF C K Kt Cp

/-- **B4 (tail form).** There is `N₁` (independent of `Sf` and `c₀`) such that for every family with
`Sf.N₀ ≥ N₁` the bulk charts satisfy the bulk alternative of `CoverClause3` with one constant. FALSE without the tail
condition in general: for early members `|c_F − 1|` need not be `≤ ½` and `φ_add` need not be positive on `{rmin ≥ r_c}`.
Proof plan: `Φ = fun v ↦ bulkChartUp (bulkCentre B q) (sqIcc s₁ s₂ q₇) (sqBall c₀ v)` (smooth: `abx_chart_smoothAt`,
`abx_hdom_squash`), so `Ψx = bulkMapD ∘ Φ` by definition; `rmin ≥ r_c` on the ball (`abx_rmin_chart`); the `C³` bound of
`s⁻³Φ^*φ_add` and its positivity lower bound: as in B3 step (2) (no tube correction: `φ_add` itself; `eᵃ`:
`abx_bulk_e_squash` with `m = 1`; `θ̃` in `C³` needs the order-3 jets of `AtlasBulkJet3Aux*`). `N₁` from `bt_cvec_near`
(`δ` with `‖c − 1‖ < δ ⇒` margin), `cn_FF_jets`/`cn_FF_jets2`/order 3 and `bt_beta_bound_proved` (all `∃ C N₀, ∀ N ≥ N₀`,
independent of `Sf`, `c₀`). -/
theorem bulk_cover_tail (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
    ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
      BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        CoverClause3 hI Sf k c₀ A₀ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q) :=
  bulk_cover_tail' hI hF

/-- **B5 (tail form; `AtlasBulkKernelTail.bulk_kernel_tail'`).** There is `N₁` (independent of `Sf` and `c₀`) such that for every family with
`Sf.N₀ ≥ N₁` the bulk charts satisfy alternative (b) of `KernelClause` with one constant (same `Φ` as B4).
Plan: `eᵃ`: `abx_bulk_e_squash` (`m = 0`, bound 5);
cut-off: take `N₁ ≥ 48R₁/π` so that `4R ≤ r_c` (`R/L_T = 3R₁/(2π(N+N₁'))`, `r_c = L_T/8`), then `rmin ≥ r_c ≥ 4R` on the
ball (`abx_rmin_chart`) and `cutoff(rmin/(2R)) = 0` there (`cutoff_of_ge`): norm `0`, NO second frame derivative of `rmin`
needed; `θ̃`: `abt_chart_theta` + `abk_R_bounds` (`AtlasBulkKernelAux1`, `k = 2`) with `cn_FF_jets`, `cn_FF_jets2`,
`abt_beta_jets`, `sba_holder2_of_enorm`. All thresholds are `∃ C N₀, ∀ N ≥ N₀` library bounds, independent of `Sf`, `c₀`.
(The late half `bulk_kernel_late'` being proved in `AtlasBulkKernelAux*` must be stated in THIS quantifier order: `N₁`
before `Sf` and before `c₀`.) -/
theorem bulk_kernel_tail (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
    ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A₁ : ℝ, ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
      BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        KernelClause hI Sf k c₀ A₁ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q) :=
  bulk_kernel_tail' hI hF

/-- **The bulk tail exists** (from B3, B4, B5): for given constants `C`, `K`, `Kt` there is `N₁` such that every
family with these constants, band data and `Sf.N₀ ≥ N₁` satisfies `BulkTail`. Used by `Top.target_of_inputs`. -/
theorem exists_bulkTail (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      BulkTail hI Sf := by
  obtain ⟨N1, h1⟩ := bulk_raw_tail hI hF Yc hY C K Kt Cp
  obtain ⟨N2, h2⟩ := bulk_cover_tail hI hF
  obtain ⟨N3, h3⟩ := bulk_kernel_tail hI hF
  obtain ⟨N4, h4⟩ := models_tail hI hF Yc hY C K Kt Cp
  obtain ⟨N5, h5⟩ := coreEnd_kernel_tail' hI hF
  refine ⟨max (max (max N1 N4) (max N2 N3)) N5, fun Sf hC hK hT hN' => ?_⟩
  have hN : max (max N1 N4) (max N2 N3) ≤ Sf.N₀ := (le_max_left _ _).trans hN'
  exact
    ⟨h1 Sf hC hK hT (((le_max_left _ _).trans (le_max_left _ _)).trans hN),
    h2 Sf ((le_max_left _ _).trans ((le_max_right _ _).trans hN)),
    h3 Sf ((le_max_right _ _).trans ((le_max_right _ _).trans hN)),
    h4 Sf hC hK hT (((le_max_right _ _).trans (le_max_left _ _)).trans hN),
    h5 Sf ((le_max_right _ _).trans hN')⟩

/-- **Raw bulk charts, uniform constant** (the field `raw` of `BulkTail`). -/
theorem bulk_raw (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (hB : BulkTail hI Sf) :
    ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A, 0 < A ∧ ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
      BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q) raw :=
  hB.raw

/-- **B3: uniform scale-atlas clauses for the bulk charts** (from `bulk_raw` and
`good_of_rawChart`). -/
theorem bulk_good (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (hB : BulkTail hI Sf) :
    ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
      BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        GoodScaleChart (Sf.datum hI k) c₀ C₀ α₀ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (bulkPsi (Is (k + Sf.N₀)) c₀ B q) := by
  obtain ⟨cB, hcB, h⟩ := bulk_raw hI hF Sf Yc hY hB
  refine ⟨min cB (1 / 2), lt_min hcB (by norm_num), fun c₀ hc₀ => ?_⟩
  obtain ⟨A, hA, hr⟩ := h c₀ ⟨hc₀.1, hc₀.2.trans (min_le_left _ _)⟩
  obtain ⟨C₀, hC₀, hg⟩ := good_of_rawChart c₀ A α₀ alpha0_le_one hc₀.1
    (lt_of_le_of_lt (hc₀.2.trans (min_le_right _ _)) (by norm_num)) hA
  refine ⟨C₀, hC₀, fun k B hB q hq => ?_⟩
  obtain ⟨raw, hraw⟩ := hr k B hB q hq
  exact hg _ _ _ _ hraw

/-- **The cover clause for the bulk charts** (bulk alternative of `CoverClause3`; the field `cover` of
`BulkTail`. The hypothesis `hB` is needed: as a statement for ALL members it may be false, since for early members
`φ_add` need not be positive; the content is the tail lemma B4 `bulk_cover_tail`). -/
theorem bulk_cover_clause (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (hB : BulkTail hI Sf) :
    ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
      BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        CoverClause3 hI Sf k c₀ A₀ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q) :=
  hB.cover

/-- **The kernel clause for the bulk charts** (alternative (b) of `KernelClause`; the field `kernel` of
`BulkTail`. The content is the tail lemma B5 `bulk_kernel_tail`, where the cut-off term
vanishes because `4R ≤ r_c` for late members). -/
theorem bulk_kernel_clause (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (hB : BulkTail hI Sf) :
    ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A₁ : ℝ, ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
      BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        KernelClause hI Sf k c₀ A₁ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q) :=
  hB.kernel

/-- **B6.** Finitely many valid bulk pieces cover the centres with `r ≥ 3r_c/2`.
Proof plan: lift `x` to `p` over the box `volBox` (`bulkMap_onto`, `VolumeBase.vb_box_cover`-type lattice reduction,
`bulkMap_invariant`); the set of such `p` with `rmin ≥ 3r_c/2` is compact (box × compact fibres; `rmin` continuous). For
each such `p₀` the map `(X₀, ψ) ↦ rotB ψ (hFlow X₀ p₀)` has invertible differential at `(0, 0)` (horizontal lifts and the
generator span `T_{p₀}`, `bt_cofr_iso`), so its image over `‖X₀‖ < δ` is a neighbourhood of the fibre through `p₀`
(inverse function theorem; Tau Ceti `IsLocalDiffeomorphAt` from invertible `mfderiv`, plus `rot` periodicity);
choose `δ` with `8(δ + 2c₀s₂) ≤ rmin(p₀)/3` and `[s₁, s₂] ∋ ρ` on the neighbourhood with `s₁ < s₂ ≤ 2s₁` (continuity
of `ρ`; `ρ ≤ r`, `r_c ≤ 2rmin/3`); extract a finite subcover.
(The quantifier is `∃ cP > 0, ∀ c₀ ∈ (0, cP]`, not `∀ c₀ ∈ (0, 1/64]`: at `c₀ = 1/64`, `s₂ = 2ρ`,
`r = 3r_c/2` the margin `r_c + 32c₀ρ ≤ r` fails (`7r_c/4 > 3r_c/2`); `cP = 1/192` works with any `[s₁, s₂] ∋ ρ`.) -/
theorem bulk_pieces_cover (hI : FamilyScales Is) (Sf : SolFamily Is) :
    ∃ cP > 0, ∀ c₀ ∈ Set.Ioc (0 : ℝ) cP, ∀ k : ℕ,
    ∃ (m : ℕ) (B : Fin m → BulkPiece (Is (k + Sf.N₀))), (∀ j, BulkPieceOK (Is (k + Sf.N₀)) c₀ (B j)) ∧
      ∀ x : (Sf.datum hI k).M, 3 * Scales.rc (Is (k + Sf.N₀)).P / 2 ≤ (Sf.datum hI k).r x →
        ∃ j, ∃ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ (B j), bulkPsi (Is (k + Sf.N₀)) c₀ (B j) q 0 = x :=
  abx_pieces_cover hI Sf


end Approx
end EinsteinSmallDiameter
