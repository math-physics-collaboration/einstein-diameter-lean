import EinsteinSmallDiameter.Approx.AtlasRawGeneric
import EinsteinSmallDiameter.Approx.Phi1RefReadingBase
import EinsteinSmallDiameter.Approx.AtlasEndAux2
import EinsteinSmallDiameter.Approx.AtlasEndRawAux17
import EinsteinSmallDiameter.Approx.AtlasEndCoverAux3
import EinsteinSmallDiameter.Approx.AtlasMemberAux5
import EinsteinSmallDiameter.Approx.AtlasFamilyLeavesBulk

/-!
# Lemmas of the atlas chart families: core end

Per family type (bulk `B*`, core end `CE*`, core compact `CC*`): smoothness
of the raw family on valid pieces, compactness of the parameter set, the scale-atlas clauses (`GoodScaleChart`), the
clauses of `CoverAtlas3` and `KernelAtlas`, and the existence of finitely many valid pieces covering the regime
(`r ≥ 3r_c/2`, `3R/2 ≤ r ≤ 3r_c/2`, `r ≤ 3R/2`). Then transitions (A5) and models (A1′)–(A8) for every atlas all of
whose charts are family charts (`IsFamChart`): the lemmas `famAtlas_transitions`, `famAtlas_models`
(the blow-up models lemma). Monotonicity in the constants: `GoodScaleChart.mono`,
`CoverClause3.mono`, `KernelClause.mono`.

Constants: `c₀` is common to all families (each lemma gives a threshold, the parent takes the minimum); `C₀`, `A₀`, `A₁`
may depend on `c₀` (and on the bound `Cy` of the core compact pieces), never on the member `k` or the piece.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-! ### Core end family -/

/-- **CE1.** The core end family of a valid piece is smooth (the family is defined through `endChartU`): on the squashed range the `x`-argument `xc + sqBall δx q₃₆ + ghκ s̃·ghX3(wProj ṽ)` stays in `xBall`
(`‖sqBall r v‖ ≤ 3r/2`, `AtlasCptAux1.acpt_sqBall_norm_le`; `sqIcc s₁ s₂ ≤ 9s₂/8`, `acpt_sqIcc_bounds` with `s₁ < s₂ ≤ 2s₁`),
where `ghHopf` is smooth (`PointRefChartsAux1.u1_contDiffAt_hopf`, `|x| ± x³ ≥ |x|/2 > 0`), `endMap` is smooth
(`endMap_contMDiffAt'`, `sqNorm (ghZ x ψ) = |x| > R₁`, `u1_hopfN_spec`/`u1_hopfS_spec`, `u1_sqNorm_phase`), the point lies in
the core cover (`g_s|x| ≤ 7r_c/4 < 2r_c ≤ r₁`, so `toCoreCover` is the inclusion, as in `AtlasCptAux1.coreCptPsi_smooth'`),
`nMul`, `lamScale`, `tProj` polynomial/linear, `coreMap_smooth`. -/
theorem coreEndPsi_smooth (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (hB : CoreEndPieceOK I c₀ B) :
    ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₇ ∞ (fun qv : E8 × E7 ↦ coreEndPsi I c₀ B qv.1 qv.2) :=
  coreEndPsi_smooth' I c₀ B hB

/-- **CE2.** Compactness of the parameter set (as B2, continuity from CE1). -/
theorem coreEndKp_compact (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (hB : CoreEndPieceOK I c₀ B) :
    IsCompact (coreEndKp I c₀ B) :=
  coreEndKp_compact' I c₀ B hB

/-- **CE3a (the end reading, shared with the shell block).** `RefPhi` (`C³` bound, positivity, metric lower
bound of `s⁻³` times the reading of `φ_prod`, extended to `ℝ³ × Y`, on the UNIT ball) for the unwrapped end chart `endChartU` at
every atlas end centre (`AEndPt`: `5R/4 ≤ g_s|x₀| ≤ 7r_c/4`, `s ≤ g_s|x₀|`, Dirac margin `|x₀| ± x₀³ ≥ |x₀|/2`).
This is `Phi1RefReading.phiProdX_refPhi_end` with the centre condition `GHPt … (2r_c)` (`2R₁ < |x₀|`,
`0 ≤ ±x₀³`) replaced by `AEndPt`: on the unit ball `|x − x₀| ≤ ghκ s ≤ |x₀|/8`, so `|x| ≥ (7/8)(5/4)R₁' > R₁' > R₁`
(`R = R₁'g_s`, `R₁' > R₁` fixed by `hI`, `hY`), `|x| ± x³ ≥ |x₀|/4` and `g_s|x| ≤ (9/8)(7/4)r_c < 2r_c`; the proof of `phiProdX_refPhi_end` uses the
lower radius only through `|x| ≥ c|x₀|`, `|x| − R₁ ≥ c'` (constants from the fixed package) — both follow from one
generalisation with a lower radius parameter. Numerics of the chart
metric over the whole band give eigenvalues in `[0.0088, 0.0276]`. -/
theorem atlasEnd_refPhi (hI : FamilyScales Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (N : ℕ) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      AEndPt (Is N) north x₀ s →
      RefPhi (phiProdX (Is N).P (Is N).AH) (endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s) s A₀ :=
  atlasEnd_refPhi' hI Yc hY

/-- **CE3b (members `k ≥ K₀`).** Raw charts of the core end family, one constant for late members.
Proof plan: `raw = coreMap F ∘ toCoreCover ∘ endChartU(ñ₀, north, x̃₀, ψ̃₀, s̃)` (squashes identity on the parameter set;
`s̃ = q 7 = ρ(x) = g_s|x̃₀|`, `coreMap_radius`, `r_Y(endMap z) = sqNorm z = |x|`), so `AEndPt` holds at `x̃₀ ∈ xBall`. On
`B(0, 2c₀) ⊆ B(0, 1/8)` (`c₀ ≤ 1/16`) the reading of `φ_prod` is controlled by `atlasEnd_refPhi`. For `φ_app`: apply
`ApproxSolution.close3` to the rescaled chart `v ↦ endChartU(… s̃)(v/8)` at scale `s̃/8` (same bounds: `endChartU(s)(v/8)` has
reading `8⁻³·pullAlt`-rescaled, and `s̃/8 ≤ g_s|x|` on its unit ball, as `close3` requires; `g_s|x| ≤ 2r_c` there): the
difference `φ_app − φ_prod` is `≤ K(A₀)·err` in `C³`, small for `k ≥ K₀`; positivity and metric survive. `rho`:
`ρ = g_s|x|`, `|x|/|x̃₀| ∈ [1 − 1/25, 1 + 1/25]` on `B(0, 2c₀)`. -/
theorem coreEnd_raw_late (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cE > 0, ∀ c₀ ∈ Set.Ioc 0 cE, ∃ A K₀, 0 < A ∧ ∀ k, K₀ ≤ k → ∀ B : CoreEndPiece (Is (k + Sf.N₀)),
      CoreEndPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreEndPsi (Is (k + Sf.N₀)) c₀ B q) raw :=
  coreEnd_raw_late' hI hF Sf Yc hY

/-- **CE3c (one member).** For a single member, raw core end charts of all valid pieces with one
constant: compactness (centres `x̃₀` in the compact `{5R/4 ≤ g_s|x| ≤ 7r_c/4, Dirac margin}`, `ψ̃₀ ∈ [0, 2π]`, the `N`-point
modulo the lattice of `coreGroup`, which acts by isometries: `coreMap_invariant`), continuity of the readings in all
parameters, positivity of `φ_app`. -/
theorem coreEnd_raw_member (hI : FamilyScales Is) (Sf : SolFamily Is) :
    ∃ cE > 0, ∀ c₀ ∈ Set.Ioc 0 cE, ∀ k, ∃ A, 0 < A ∧ ∀ B : CoreEndPiece (Is (k + Sf.N₀)),
      CoreEndPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreEndPsi (Is (k + Sf.N₀)) c₀ B q) raw :=
  coreEnd_raw_member' hI Sf

/-- **Raw core end charts, uniform constant** (from CE3b, CE3c). -/
theorem coreEnd_raw (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cE > 0, ∀ c₀ ∈ Set.Ioc 0 cE, ∃ A, 0 < A ∧ ∀ k (B : CoreEndPiece (Is (k + Sf.N₀))),
      CoreEndPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreEndPsi (Is (k + Sf.N₀)) c₀ B q) raw := by
  obtain ⟨c1, hc1, hl⟩ := coreEnd_raw_late hI hF Sf Yc hY
  obtain ⟨c2, hc2, hm⟩ := coreEnd_raw_member hI Sf
  refine ⟨min c1 c2, lt_min hc1 hc2, fun c₀ hc₀ => ?_⟩
  obtain ⟨A, K₀, hA, hlA⟩ := hl c₀ ⟨hc₀.1, hc₀.2.trans (min_le_left _ _)⟩
  have hmc := hm c₀ ⟨hc₀.1, hc₀.2.trans (min_le_right _ _)⟩
  exact uniform_of_late_member (P := fun k A => ∀ B : CoreEndPiece (Is (k + Sf.N₀)),
      CoreEndPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreEndPsi (Is (k + Sf.N₀)) c₀ B q) raw)
    (fun k A A' h0 hAA' h B hB q hq => (h B hB q hq).imp fun _ hr => hr.mono h0 hAA')
    ⟨A, K₀, hA, hlA⟩ hmc

/-- **CE3: uniform scale-atlas clauses for the core end charts** (from `coreEnd_raw` and
`good_of_rawChart`). -/
theorem coreEnd_good (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cE > 0, ∀ c₀ ∈ Set.Ioc 0 cE, ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ k (B : CoreEndPiece (Is (k + Sf.N₀))),
      CoreEndPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ B,
        GoodScaleChart (Sf.datum hI k) c₀ C₀ α₀ (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreEndPsi (Is (k + Sf.N₀)) c₀ B q) := by
  obtain ⟨cE, hcE, h⟩ := coreEnd_raw hI hF Sf Yc hY
  refine ⟨min cE (1 / 2), lt_min hcE (by norm_num), fun c₀ hc₀ => ?_⟩
  obtain ⟨A, hA, hr⟩ := h c₀ ⟨hc₀.1, hc₀.2.trans (min_le_left _ _)⟩
  obtain ⟨C₀, hC₀, hg⟩ := good_of_rawChart c₀ A α₀ alpha0_le_one hc₀.1
    (lt_of_le_of_lt (hc₀.2.trans (min_le_right _ _)) (by norm_num)) hA
  refine ⟨C₀, hC₀, fun k B hB q hq => ?_⟩
  obtain ⟨raw, hraw⟩ := hr k B hB q hq
  exact hg _ _ _ _ hraw

/-- **CE4.** The cover clause (core alternative of `CoverClause3`): `Φ` = the core-cover-valued map
inside `coreEndPsi` (`Ψx = coreMapD F ∘ Φ`; smooth as in CE1); `CoreRegion` from the region dichotomy of
`CoreEndPieceOK` (`r_Y ∘ Φ = |x|` by `AH.r_endMap`, `sqNorm (ghZ x ψ) = |x|`); `ρ(x) ≤ 2max(g_s, g_sr_Y)` on the ball
(`ρ(x) = g_s|x̃₀|`, `|x| ≥ |x̃₀|/2` on the ball); `C³` bound, positivity and metric of `s⁻³Φ^*φ_prod` on `B(0, c₀)`: restriction
of `atlasEnd_refPhi` (`phiProd q = phiProdX q.1`, `Phi1RefReadingBase.phiProd_eq_X`; the squash is the identity on `B(0, c₀)`). -/
theorem coreEnd_cover_clause (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cE > 0, ∀ c₀ ∈ Set.Ioc 0 cE, ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ k (B : CoreEndPiece (Is (k + Sf.N₀))),
      CoreEndPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ B,
        CoverClause3 hI Sf k c₀ A₀ (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0) (coreEndPsi (Is (k + Sf.N₀)) c₀ B q) := by
  obtain ⟨A₀, hA₀, hRef⟩ := atlasEnd_refPhi hI Yc hY
  exact ⟨1, one_pos, fun c₀ hc₀ => ⟨A₀, hA₀, fun k B hB q hq =>
    coreEnd_cover_clause_of_ref hI Sf hA₀ hRef hc₀.2 k B hB hq⟩⟩

/-- **CE5.** The kernel clause for the core end charts. If `ρ(x) ≤ 5R/4`... alternative (a) is not
available in general (end charts start at `r = 3R/2`), so alternative (b): the chart ball lies in `{r > R}`
(`5R/4 ≤ g_s|x|` on `xBall`, conjunct of `CoreEndPieceOK`), and `Ψx = bulkMap ∘ Φ'` for a smooth lift `Φ' : E7 → BulkCover`: locally
`coreMap F = bulkMap ∘ ℓ` with `ℓ` a local lift of `ν_F` (`coreMap_bulkMap`, `NearPlaneData'`), and the quotient
`BulkCover → Bulk` is a covering (`Π̂` free, properly discontinuous), so the map `ball → Bulk` lifts to `BulkCover`
(simply connected domain: Mathlib `IsCoveringMap` lifting; smooth since locally a local inverse of a local diffeo);
outside the ball cut off by the squash. `C²` bounds of the readings of `θ̃`, `eᵃ`: `lift_theta`, `lift_proj` in the end
chart (`θ̃ = g_sθ_model + A_F`, `|A_F| ≤ Cm̃r`; `eᵃ` = the coframe of the product-frame lemma), and `cutoff(rmin/(2R))` composed
with the explicit `rmin = g_s|x|` (`coreMap_radius`, `bulkMap_radius`). -/
theorem coreEnd_kernel_clause (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (hB : BulkTail hI Sf) :
    ∃ cE > 0, ∀ c₀ ∈ Set.Ioc 0 cE, ∃ A₁ : ℝ, ∀ k (B : CoreEndPiece (Is (k + Sf.N₀))),
      CoreEndPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ B,
        3 * (Is (k + Sf.N₀)).P.R / 2 ≤ (Sf.datum hI k).r (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0) →
        KernelClause hI Sf k c₀ A₁ (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0) (coreEndPsi (Is (k + Sf.N₀)) c₀ B q) :=
  hB.endKernel

/-- **CE6.** Finitely many valid core end pieces cover the centres with `3R/2 ≤ r ≤ 3r_c/2`.
Proof plan: `x = coreMap F (n, y)` (`coreMap_onto`, `r < r₁`), `n ∈ volBox3` (`VolumeBase.vb_box3_cover`,
`coreMap_invariant`), `y = endMap z` with `|z|² = r_Y > R₁` (`AH.endMap_surj`; `3R/2 > g_sR₁` by `ConstructionInput.hR`),
`z = e^{iψ/4}hopf(xh z)` for the north or south section (`|x| ± x³ ≥ |x|` for one sign; `ψ ∈ [0, 2π]` after the
`Q₈`-relation `z ~ iz`, `AH.endMap_eq_iff`); the set of `(n, x)` concerned is compact; small pieces around each
(region dichotomy: `g_s|x₀| < 0.8r_c` ⇒ first region, else second; margins: the `x`-ball has relative radius
`≤ 1/8` for `c₀ ≤ 1/16` and small `δx`, so `|x| ≥ (7/8)(3/2)R₁' ≥ (5/4)R₁'`, `g_s|x| ≤ (9/8)(3/2)r_c ≤ 7r_c/4`, Dirac margin from
`|x₀| ± x₀³ ≥ |x₀|`), `s` interval containing `ρ` with `s₁ < s₂ ≤ 2s₁`; finite subcover. `2r_c ≤ r₁` from `hI.r1_eq`.
(Quantifier `∃ cP > 0, ∀ c₀ ∈ (0, cP]`.) -/
theorem coreEnd_pieces_cover (hI : FamilyScales Is) (Sf : SolFamily Is) :
    ∃ cP > 0, ∀ c₀ ∈ Set.Ioc (0 : ℝ) cP, ∀ k : ℕ, ∃ (m : ℕ) (B : Fin m → CoreEndPiece (Is (k + Sf.N₀))), (∀ j, CoreEndPieceOK (Is (k + Sf.N₀)) c₀ (B j)) ∧
      ∀ x : (Sf.datum hI k).M, 3 * (Is (k + Sf.N₀)).P.R / 2 ≤ (Sf.datum hI k).r x →
        (Sf.datum hI k).r x ≤ 3 * Scales.rc (Is (k + Sf.N₀)).P / 2 →
        ∃ j, ∃ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ (B j), coreEndPsi (Is (k + Sf.N₀)) c₀ (B j) q 0 = x ∧
          3 * (Is (k + Sf.N₀)).P.R / 2 ≤ (Sf.datum hI k).r (coreEndPsi (Is (k + Sf.N₀)) c₀ (B j) q 0) := by
  exact coreEnd_pieces_cover' hI Sf


end Approx
end EinsteinSmallDiameter
