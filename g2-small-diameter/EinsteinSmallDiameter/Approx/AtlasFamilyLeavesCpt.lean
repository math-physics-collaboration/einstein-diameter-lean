import EinsteinSmallDiameter.Approx.AtlasRawGeneric
import EinsteinSmallDiameter.Approx.AtlasCptAux4
import EinsteinSmallDiameter.Approx.AtlasCptAux13
import EinsteinSmallDiameter.Approx.AtlasCptAux24
import EinsteinSmallDiameter.Approx.AtlasCptAux28
import EinsteinSmallDiameter.Approx.AtlasCptAux30

/-!
# Lemmas of the atlas chart families: core compact and monotonicity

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

/-! ### Monotonicity in the constants -/

/-- `GoodScaleChart` is monotone in `C₀` (for `0 < C₀ ≤ C₀'`): `C₀'⁻¹ ≤ C₀⁻¹`
(`inv_anti₀`), `ENNReal.ofReal_le_ofReal`. -/
theorem GoodScaleChart.mono {D : G2Datum} {c₀ C₀ C₀' : ℝ} {α : ℝ≥0} {x : D.M} {Φ : E7 → D.M}
    (h0 : 0 < C₀) (hC : C₀ ≤ C₀') (h : GoodScaleChart D c₀ C₀ α x Φ) : GoodScaleChart D c₀ C₀' α x Φ := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have hi : C₀'⁻¹ ≤ C₀⁻¹ := inv_anti₀ h0 hC
  refine ⟨h1,h2,h3,h4.trans (ENNReal.ofReal_le_ofReal hC), fun p hp v => ?_, h6⟩
  obtain ⟨a,b⟩ := h5 p hp v
  exact ⟨(mul_le_mul_of_nonneg_right hi (by positivity)).trans a, b.trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩

/-- `CoverClause3` is monotone in `A₀` (for `0 < A₀ ≤ A₀'`). -/
theorem CoverClause3.mono (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) {c₀ A₀ A₀' : ℝ}
    (x : (Sf.datum hI k).M) (Ψx : E7 → (Sf.datum hI k).M) (h0 : 0 < A₀) (hA : A₀ ≤ A₀')
    (h : CoverClause3 hI Sf k c₀ A₀ x Ψx) : CoverClause3 hI Sf k c₀ A₀' x Ψx := by
  have hi : A₀'⁻¹ ≤ A₀⁻¹ := inv_anti₀ h0 hA
  have hE : ENNReal.ofReal A₀ ≤ ENNReal.ofReal A₀' := ENNReal.ofReal_le_ofReal hA
  rcases h with ⟨Φ,h1,h2,h3,h4,h5⟩ | ⟨F,Φ,h1,h2,h3,h4,h5,h6⟩
  · exact Or.inl ⟨Φ,h1,h2,h3,h4.trans hE, fun p hp v => (mul_le_mul_of_nonneg_right hi (by positivity)).trans (h5 p hp v)⟩
  · exact Or.inr ⟨F,Φ,h1,h2,h3,h4,h5.trans hE, fun p hp v => (mul_le_mul_of_nonneg_right hi (by positivity)).trans (h6 p hp v)⟩

/-- `KernelClause` is monotone in `A₁`. -/
theorem KernelClause.mono (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) {c₀ A₁ A₁' : ℝ}
    (x : (Sf.datum hI k).M) (Ψx : E7 → (Sf.datum hI k).M) (hA : A₁ ≤ A₁')
    (h : KernelClause hI Sf k c₀ A₁ x Ψx) : KernelClause hI Sf k c₀ A₁' x Ψx := by
  have hE : ENNReal.ofReal A₁ ≤ ENNReal.ofReal A₁' := ENNReal.ofReal_le_ofReal hA
  rcases h with h | ⟨Φ,h1,h2,h3,h4,h5⟩
  · exact Or.inl h
  · exact Or.inr ⟨Φ,h1,h2,h3.trans hE, fun i => (h4 i).trans hE, h5.trans hE⟩


/-! ### Core compact family -/

/-- **CC1: smoothness of the core compact family** (from `AtlasCptAux1.coreCptPsi_smooth'`;
the definition `CoreCptPieceOK` supplies its extra hypotheses `r_c ≤ r₁`, `s₁ < s₂`). -/
theorem coreCptPsi_smooth (I : ConstructionInput) (c₀ Cy : ℝ) (B : CoreCptPiece I)
    (hB : CoreCptPieceOK I c₀ Cy B) :
    ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₇ ∞ (fun qv : E8 × E7 ↦ coreCptPsi I c₀ B qv.1 qv.2) :=
  coreCptPsi_smooth' I c₀ Cy B hB.1 hB.2.1 hB.2.2.1

/-- **CC2: compactness of the parameter set** (from `AtlasCptAux1.coreCptKp_compact'`). -/
theorem coreCptKp_compact (I : ConstructionInput) (c₀ Cy : ℝ) (B : CoreCptPiece I)
    (hB : CoreCptPieceOK I c₀ Cy B) : IsCompact (coreCptKp I c₀ B) :=
  coreCptKp_compact' I c₀ Cy B hB.1 hB.2.1 hB.2.2.1

/-- **CC3a (members `k ≥ K₀`).** Raw charts of the core compact family, one constant for late members
(depending on `c₀`, `Cy`). Proof plan: `raw = coreMap F ∘ toCoreCover ∘ (v ↦ (ñ₀·nScale(s̃ v₀₃), cptChartY(z̃₀ + (s̃/g_s)v₃₇)))`
(squashes identity on the parameter set; `s̃ = q 7 = ρ(x) ∈ [g_s, 2R]` by `s₂ ≤ 2R`). On `B(0, 2c₀)` (inside the ball of
`CoreCptPieceOK0`: `ϱ ≥ 1.5δz + 2.25c₀s₂/g_s`): `s⁻¹raw^*λⁱ = dvⁱ + O(m̃s)` (left invariance, `nMul`), and the `Y`-part of
`s⁻³raw^*φ_prod` is `(g_s/s)²(s/g_s)²·cptWRead`-terms: `C³ ≤ C(Cy)` from the `Cy` clause, metric `≍ eucl` from `½ ≤ g_Y ≤ 2`
(`W` is an orthonormal hyperkähler triple, `AH.W_eq_inner`, `I_quat`), positivity from the `G₂` normal form (as
`Phi1RR2.reading_pullAlt`, `adapted_norm_sq`, `pos_metric_of_lower` in `Phi1RefReadingAux*`). `φ_app`: `ApproxSolution.close3` for
the chart rescaled to scale `g_s` (`v ↦ raw(g_s v/s̃)`, so that `s' = g_s ≤ max(g_s, g_s r_Y)` holds on its unit ball; same
bounds), error `K·err`, small for `k ≥ K₀`. `rho`: `ρ = g_s max(1, r_Y)`, `|r_Y(raw p) − r_Y(x)| < 1/2` on `B(0, 2c₀)` for
`c₀ ≤ c(Yc, R₁')` (`AtlasCptAux2.acpt_dist_le`, `AtlasCptAux3.acpt_eps_cont` on `{r_Y ≤ 2R₁' + 1}` of the fixed package). -/
theorem coreCpt_raw_late (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cC > 0, ∀ c₀ ∈ Set.Ioc 0 cC, ∀ Cy : ℝ, ∃ A K₀, 0 < A ∧ ∀ k, K₀ ≤ k → ∀ B : CoreCptPiece (Is (k + Sf.N₀)),
      CoreCptPieceOK (Is (k + Sf.N₀)) c₀ Cy B → ∀ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreCptPsi (Is (k + Sf.N₀)) c₀ B q) raw :=
  AtlasCpt28.coreCpt_raw_late' hI hF Sf Yc hY

/-- **CC3b (one member).** For a single member, raw core compact charts of all valid pieces with one
constant: the bounds of CC3a without smallness of `err` — `φ_app` positive and smooth, the readings continuous in the
parameters, which range over a compact set (`N`-point modulo the `coreGroup` lattice, `z̃₀` in the closed ball of the piece;
the bounds of CC3a's `φ_prod` part are uniform in the piece, and the `φ_app − φ_prod` part is bounded by `K·err_k`; for the
metric lower bound use positivity of `φ_app` and compactness of `M_k`, as in B3b). -/
theorem coreCpt_raw_member (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cC > 0, ∀ c₀ ∈ Set.Ioc 0 cC, ∀ Cy : ℝ, ∀ k, ∃ A, 0 < A ∧ ∀ B : CoreCptPiece (Is (k + Sf.N₀)),
      CoreCptPieceOK (Is (k + Sf.N₀)) c₀ Cy B → ∀ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreCptPsi (Is (k + Sf.N₀)) c₀ B q) raw :=
  AtlasCpt30.coreCpt_raw_member' hI Sf Yc hY

/-- **Raw core compact charts, uniform constant** (from CC3a, CC3b). -/
theorem coreCpt_raw (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cC > 0, ∀ c₀ ∈ Set.Ioc 0 cC, ∀ Cy : ℝ, ∃ A, 0 < A ∧ ∀ k (B : CoreCptPiece (Is (k + Sf.N₀))),
      CoreCptPieceOK (Is (k + Sf.N₀)) c₀ Cy B → ∀ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreCptPsi (Is (k + Sf.N₀)) c₀ B q) raw := by
  obtain ⟨c1, hc1, hl⟩ := coreCpt_raw_late hI hF Sf Yc hY
  obtain ⟨c2, hc2, hm⟩ := coreCpt_raw_member hI Sf Yc hY
  refine ⟨min c1 c2, lt_min hc1 hc2, fun c₀ hc₀ Cy => ?_⟩
  obtain ⟨A, K₀, hA, hlA⟩ := hl c₀ ⟨hc₀.1, hc₀.2.trans (min_le_left _ _)⟩ Cy
  have hmc := hm c₀ ⟨hc₀.1, hc₀.2.trans (min_le_right _ _)⟩ Cy
  exact uniform_of_late_member (P := fun k A => ∀ B : CoreCptPiece (Is (k + Sf.N₀)),
      CoreCptPieceOK (Is (k + Sf.N₀)) c₀ Cy B → ∀ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreCptPsi (Is (k + Sf.N₀)) c₀ B q) raw)
    (fun k A A' h0 hAA' h B hB q hq => (h B hB q hq).imp fun _ hr => hr.mono h0 hAA')
    ⟨A, K₀, hA, hlA⟩ hmc

/-- **CC3: uniform scale-atlas clauses for the core compact charts** (from `coreCpt_raw` and
`good_of_rawChart`). -/
theorem coreCpt_good (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cC > 0, ∀ c₀ ∈ Set.Ioc 0 cC, ∀ Cy : ℝ, ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ k (B : CoreCptPiece (Is (k + Sf.N₀))),
      CoreCptPieceOK (Is (k + Sf.N₀)) c₀ Cy B → ∀ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ B,
        GoodScaleChart (Sf.datum hI k) c₀ C₀ α₀ (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreCptPsi (Is (k + Sf.N₀)) c₀ B q) := by
  obtain ⟨cC, hcC, h⟩ := coreCpt_raw hI hF Sf Yc hY
  refine ⟨min cC (1 / 2), lt_min hcC (by norm_num), fun c₀ hc₀ Cy => ?_⟩
  obtain ⟨A, hA, hr⟩ := h c₀ ⟨hc₀.1, hc₀.2.trans (min_le_left _ _)⟩ Cy
  obtain ⟨C₀, hC₀, hg⟩ := good_of_rawChart c₀ A α₀ alpha0_le_one hc₀.1
    (lt_of_le_of_lt (hc₀.2.trans (min_le_right _ _)) (by norm_num)) hA
  refine ⟨C₀, hC₀, fun k B hB q hq => ?_⟩
  obtain ⟨raw, hraw⟩ := hr k B hB q hq
  exact hg _ _ _ _ hraw

/-- **CC4.** The cover clause (core alternative, first region of `CoreRegion`, from `CoreCptPieceOK0`);
`C³` bound and positivity of `s⁻³Φ^*φ_prod` from `Cy` and the metric bounds (the `φ_prod` part of CC3a);
`ρ(x) ≤ 2max(g_s, g_s r_Y)` on the ball as the `rho` clause of CC3a. (The hypotheses `Yc`, `hY` are needed: the
variation of the only continuous `r_Y` over a chart ball is controlled by compactness of the FIXED package, as in
`AtlasCptAux4`.) -/
theorem coreCpt_cover_clause (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cC > 0, ∀ c₀ ∈ Set.Ioc 0 cC, ∀ Cy : ℝ, ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ k (B : CoreCptPiece (Is (k + Sf.N₀))),
      CoreCptPieceOK (Is (k + Sf.N₀)) c₀ Cy B → ∀ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ B,
        CoverClause3 hI Sf k c₀ A₀ (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0) (coreCptPsi (Is (k + Sf.N₀)) c₀ B q) :=
  AtlasCpt24.coreCpt_cover_clause' hI Sf Yc hY

/-- **CC5: kernel clause, alternative (a)** (from `AtlasCptAux4.coreCpt_kernel_clause'`, which
needs the fixed package: hypotheses `Yc`, `hY`; `r_Y` is only continuous). -/
theorem coreCpt_kernel_clause (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cC > 0, ∀ c₀ ∈ Set.Ioc 0 cC, ∀ Cy : ℝ, ∀ k (B : CoreCptPiece (Is (k + Sf.N₀))),
      CoreCptPieceOK (Is (k + Sf.N₀)) c₀ Cy B → ∀ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ B,
        (Sf.datum hI k).r (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0) ≤ 3 * (Is (k + Sf.N₀)).P.R / 2 →
        KernelClause hI Sf k c₀ 0 (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0) (coreCptPsi (Is (k + Sf.N₀)) c₀ B q) := by
  obtain ⟨cC, hcC, h⟩ := coreCpt_kernel_clause' hI Sf Yc hY
  exact ⟨cC, hcC, fun c₀ hc₀ Cy k B hB q hq hr => h c₀ hc₀ Cy k B hB.1 q hq hr⟩

/-- **CC6.** One bound `Cy` and, for every member, finitely many valid core compact pieces covering
the centres with `r ≤ 3R/2`. Proof plan: the compact `{r_Y ≤ 2R₁'}` of the FIXED package (`hY`; `R = R₁'g_s`,
`FamilyScales.R_eq`) is covered by finitely many reference charts with a linear normaliser making the metric Euclidean at
the centre (Gram–Schmidt), on balls small enough for `½ ≤ g ≤ 2`; `Cy` = the max of the `C³` norms of the readings of
`W` on these balls (compactness; the same finitely many charts for every `k`, transported along `hY`); the
`n`-part as in CE6 (`vb_box3_cover`), scale intervals `[s₁, s₂]` (`s₁ < s₂ ≤ min(2s₁, 2R)`) covering `[g_s, 3R/2]`.
(The quantifier is `∃ cP > 0, ∃ Cy, ∀ c₀ ∈ (0, cP]`, not `∃ Cy, ∀ c₀ ∈ (0, 1/64]`: a valid piece
needs an embedded chart of `Y`-radius `≥ 6c₀R₁'` with metric in `[½, 2]`, impossible for `c₀ = 1/64` and large `R₁'` by the cubic
volume growth `CoreY.vol_le`; `cP` depends on the package and on `R₁'`. `Cy` is chosen for the charts of radius belonging to
`cP` and serves every smaller `c₀`.) -/
theorem coreCpt_pieces_cover (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cP > 0, ∃ Cy : ℝ, ∀ c₀ ∈ Set.Ioc (0 : ℝ) cP, ∀ k, ∃ (m : ℕ) (B : Fin m → CoreCptPiece (Is (k + Sf.N₀))),
      (∀ j, CoreCptPieceOK (Is (k + Sf.N₀)) c₀ Cy (B j)) ∧
      ∀ x : (Sf.datum hI k).M, (Sf.datum hI k).r x ≤ 3 * (Is (k + Sf.N₀)).P.R / 2 →
        ∃ j, ∃ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ (B j), coreCptPsi (Is (k + Sf.N₀)) c₀ (B j) q 0 = x :=
  coreCpt_pieces_cover' hI Sf Yc hY


end Approx
end EinsteinSmallDiameter
