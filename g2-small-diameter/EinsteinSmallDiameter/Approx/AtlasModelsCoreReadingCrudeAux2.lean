import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux0
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux1
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW3e
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW4
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW5a
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW2a

/-!
# AtlasModelsCoreReadingCrudeAux2: the concrete lemmas of the crude factorisation

Three statements with plans:
* CR3b `crC_factor` — at every point `p` of `B(0, 1/2)` the crude chart factors as `Φ̂ = crEnd ∘ pw ∘ (L · + c)`;
* CR3a `crC_endRef` — `RefPhi` and regularity of the squashed end charts `crEnd` at the centres `CrEndPt` (lower radius
  `R₁ + 1`);
* CA2 `crC_endApp` — `φ_app`-readings of `coreMap ∘ crEnd` (late members): `C³`, positive, metric bounded below.
All statements take the `GoodChartY` extension (orders `1..3` only) as the explicit hypothesis `hc4`
(it is the conjunct `hc.2.2.2.2.2.2.2`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeA2

open Construction Existence Nil Models Construction.AHEndModel CoreReadingA1 CoreReadingA2

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- **CR3b. The crude factorisation at a point.** For a good atlas (`Cy`, with the order-`1..3`
bound `hc4` of `hHat ∘ r_Y ∘ chartY y`) there is `Cf ≥ 1` such that at every `p ∈ B(0,1/2)` (for every crude datum):
the crude chart is `Φ̂(q′) = crEnd(n₀, north, x₀, ψ₀, s_e)(π′(L q′ + c))` wherever `‖π′(L q′ + c)‖ ≤ 1`, with
`CrEndPt`, `s_e = θ·ρ(Φ p)`, `π′` smooth, `π′(L p + c) = 0`, jets of `π′` of order `1..3` `≤ Cf` where `‖wProj u‖ < 1`,
`L` preserving `wProj` up to the translation `c`, `‖L‖ ≤ Cf(R+1)²` and `‖pullCLM((s_e/s) L)‖ ≤ Cf(R+1)`.

Construction (all explicit; notation `s = coS`, `κ = coK`, `λ = 1/(κR) > 1`, `z = coZ` with `R₁ < |z|²` (`crude_z`),
`h(w) = hHat(r_Y(chartY y w))`, `h_p = h(wProj p) ∈ [R₁+1, R+1]` (`hHat_ge`, `hHat_le`, 5th clause of `GoodChartY`),
`τ = tProj p`, `θ = crTheta`):
* `ρ(Φ p) = g_s λ h_p = s h_p/R` (`coC_rho`, `crude_gs_bound`), `s_e = θ g_s λ h_p`;
* `n₀ = nMul n_x (nScale s (t₀ + τ))`, `north = ghN0 z`, `ψ₀ = ghψ0 z`, `x₀ = (λ h_p/|z|²)·ghX0 z` (`|ghX0 z| = |z|²`:
  `‖x₀‖ = λ h_p`; Dirac margin from the choice of the section, `ghN0_spec`);
* `L = coRA_lin (s/s_e) 1 e`, `e = s (t₀+τ)₁ L_T/(L₂L₃)`, `c = −L(coRA_emb τ)` — the `N`-part is `coRA_factor`
  (`AtlasModelsCoreReadingAux2`, with `a = g_s/s_e`): `nMul n_x (nScale s (t₀ + tProj q′)) = n₀ + chartT n₀ s_e (L q′ + c)`;
* `π′(u) = coRA_emb (tProj u) + (embedding of E4 in the coordinates 0,4,5,6 of) a (h(wProj u) − h_p)·x̂₄`, with
  `a = 8/(θ h_p)` and `x̂₄ ∈ E4` the vector with `x̂₄⁰ = 0`, `ghX3 x̂₄ = ghX0 z/|ghX0 z|`;
* `Y`-part: `yRay z (λh) = endMap(√(λh/|z|²)·z) = endMap(ghZ north ((λh/|z|²) ghX0 z) ψ₀)` (homogeneity
  `ghHopf n (c•x) = √c • ghHopf n x` for `c > 0`, and `ghZ_centre` for `z`), and `ghF … s_e (a(h − h_p)x̂₄)` has
  `x = x₀ + ghκ(s_e) a (h − h_p) x̂ = (λh/|z|²) ghX0 z` because `ghκ(s_e)·a = λ g_s·8/(8 g_s)·…` (`ghκ s = s/(8g_s)`), `ψ = ψ₀`;
  `sqBall 1` is the identity where `‖π′‖ ≤ 1` (`acpt_sqBall_eq`); `toCoreCover` agrees (both points in the cover, `coC_mem`);
  the `ycast` between `Yc.ah` and `(Is (k+N₀)).AH`: `subst`-lemma `ycast (endMap_A z) = endMap_B z` (as `coRA_good_cast`);
* bounds: `s/s_e = R/(θ h_p) ≤ 8R(R₁+2)/(R₁+1) ≤ 16R`; `|e| ≤ s(R+1)/(16 L_T) ≤ (R+1)/512` (`L₂, L₃ ≥ 4L_T`, `s ≤ L_T/32`,
  `‖t₀ + τ‖ ≤ R + 1`); `‖L‖ ≤ max 1 ((s/s_e)(1+|e|)) ≤ 16(R+1)²` (`coRA_lin_norm`); `(s_e/s)L = (shear on t: id + rank one
  `u ↦ −e u³ e¹`) + (s_e/s)·(identity on w)`, `s_e/s = θh_p/R ≤ 1`, so `crA_pullAlt_rankOne` gives `≤ 1 + 3|e| ≤ Cf(R+1)`;
  jets of `π′`: `t`-part linear of norm `1`, `w`-part `a·D^i h ∘ wProj` `≤ 8Cy/(θ(R₁+1))` by `hc4` (orders `1..3`; order 0 is
  NOT needed: `π′(Lp + c) = 0` because `h(wProj p) = h_p`); `Cf := 16 + 8|Cy|/(θ(R₁+1)) + 1`.
* `CrEndPt`: `s_e = θ g_s‖x₀‖`; `‖x₀‖ = λ h_p ≥ R₁ + 1`; `g_s‖x₀‖ = s h_p/R ≤ (5/4)s ≤ (5/4)L_T/32 ≤ r_c`, `2g_s‖x₀‖ < r₁ = L_T/4`
  (`hI.r1_eq`). -/
theorem crC_factor (hI : FamilyScales Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (Cy : ℝ) :
    ∃ Cf : ℝ, 1 ≤ Cf ∧ ∀ (Sf : SolFamily Is) (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      (∀ y, ∀ j, 1 ≤ j → j ≤ 3 → ∀ w ∈ ball (0 : E4) 1,
        ‖iteratedFDeriv ℝ j (fun w => hHat Yc.ah (Yc.ah.r (chartY y w))) w‖ ≤ Cy) →
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → coK hI Sf k F q * R < 1 →
      ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R → ∀ p ∈ ball (0 : E7) (1 / 2),
      ∃ (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ se : ℝ) (L : E7 →L[ℝ] E7) (c : E7) (pw : E7 → E7),
        CrEndPt (Is (k + Sf.N₀)) north x₀ se ∧
        se = crTheta Yc.ah *
          (Sf.datum hI k).ρ (coPsiC hI Sf Yc hY k F q R (t₀ + tProj p) (chartY y (wProj p))) ∧
        ContDiff ℝ ∞ pw ∧ pw (L p + c) = 0 ∧
        (∀ i, 1 ≤ i → i ≤ 3 → ∀ u : E7, ‖wProj u‖ < 1 → ‖iteratedFDeriv ℝ i pw u‖ ≤ Cf) ∧
        (∀ u : E7, wProj (L u + c) = wProj u) ∧
        ‖L‖ ≤ Cf * (R + 1) ^ 2 ∧
        ‖(pullCLM ((se / coS hI Sf k F q) • L) : Alt 3 →L[ℝ] Alt 3)‖ ≤ Cf * (R + 1) ∧
        ∀ q' : E7, ‖pw (L q' + c)‖ ≤ 1 →
          coPhiHatC hI Sf Yc hY k F q R chartY t₀ y q' =
            crEnd (Is (k + Sf.N₀)) q n₀ north x₀ ψ₀ se (pw (L q' + c)) := by
  exact CrudeW3.crC_factor_pf hI Yc hY Cy

/-- **CR3a. End readings at the lower radius `R₁ + 1`.** One constant `A₀`
(depending on `Yc` only) for all members `I` with `I.AH = Yc.ah`, all `d`, `n₀`, `ψ₀` and centres `CrEndPt`: the squashed end
chart `crEnd` is smooth on `ℝ⁷`, its points satisfy the `close3` region conditions (`g_s r_Y ≤ 2r_c`, `s_e ≤ g_s r_Y`), and
`φ_prod` has the `RefPhi` bounds at scale `s_e` on `B(0,1)`.
Plan: template `Phi1RR2.phiProdX_end_mainG` (`AtlasEndRawAux14`, centres `GHPtG`: `5R₁/4 < |x₀|`) — the ONLY change is the
lower radius. On `sqBall 1 (ℝ⁷) ⊆ B(0, 3/2)` the `x`-offset is `≤ (3/2) ghκ(s_e) ≤ (3/16)θ|x₀| ≤ |x₀|/(40(R₁+2))`, so
`|x| ≥ |x₀|(1 − 1/40) ≥ R₁ + 1/2` (and `|x| ≤ 2|x₀|`, Dirac margin `≥ |x|/4`): the end map is a local diffeomorphism there
(`endMap_contMDiffAt'`, `endMap_injDeriv`), `toCoreCover` is the inclusion (`2g_s|x₀| < r₁`), smoothness as `coreEndPsi_smooth'`.
For `RefPhi`: the proof of `phiProdX_end_mainG` uses the lower radius only through `end_metric_lowerG` and `jb_Yend_WG`
(metric lower bound and `C³` bounds of the `W`-readings in the unwrapped chart). Generalise both to centres with
`|x₀| ≥ R₁ + 1` and scales `s ≤ θ g_s|x₀|`: (i) for `|x₀| ≥ 2R₁` the old proofs apply verbatim (the smaller scale only
improves the derivative bounds: each `w`-derivative carries `ghκ(s) ≤ θ|x₀|/8`); (ii) on the compact range
`R₁ + 1/2 ≤ |x| ≤ 4R₁` (`× ψ ∈ [0, 8pm]`, a compact set of `(x, ψ)` where `ghZ` and `endMap` are smooth) the readings of `g_Y`
and `W` in `(x, ψ)`-coordinates have bounded derivatives of order `≤ 3` and a positive lower metric bound by compactness
(continuity of the coefficients; `IsCompact.exists_bound_of_continuousOn`), and the chart dilation `ghκ(s) ≤ θ|x₀|/8 ≤ R₁/2`
is bounded. The `N`-part is unchanged (`end_c_boundG`: `|s L_T/(L₂L₃)| ≤ 1/64` from `s ≤ g_s|x₀| ≤ r_c`). -/
theorem crC_endRef (Yc : CoreY) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (I : ConstructionInput), I.AH = Yc.ah →
      ∀ (d : CoreCover I.P I.AH) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ se : ℝ), CrEndPt I north x₀ se →
        ContMDiff 𝓘₇ 𝓘₇ ∞ (crEnd I d n₀ north x₀ ψ₀ se) ∧
        (∀ v, I.P.gs * I.AH.r (crEnd I d n₀ north x₀ ψ₀ se v).1.2 ≤ 2 * Scales.rc I.P ∧
          se ≤ I.P.gs * I.AH.r (crEnd I d n₀ north x₀ ψ₀ se v).1.2) ∧
        RefPhi (phiProd I.P I.AH) (crEnd I d n₀ north x₀ ψ₀ se) se A₀ := by
  exact CrudeW4.crC_endRef' Yc

/-- **CA2. `φ_app`-readings of the end charts of the factorisation (late members).** There are
`N₁` and `B > 0` such that for every family member past the tail and every centre `CrEndPt`, the chart
`Φe = coreMap F ∘ crEnd(…)` is smooth, and on `B(0,1)` the scaled reading `s_e⁻³ Φe^*φ_app` is `C³` with jets `≤ B`,
positive, with metric `≥ B⁻¹`.
Plan: `crC_endRef` gives `RefPhi (A₀)` for `φ_prod`; `ApproxSolution.close3` (via `CoreReadingA4.coRA_G_close`'s proof with
the region conditions of `crC_endRef` in place of its global `hreg`, see `CrudeA4.crA_G_close`) gives
`‖D^j(s_e⁻³Φe^*φ_app − s_e⁻³crEnd^*φ_prod)‖ ≤ |K(A₀)||err|` on `B(0,1)` (`apa_reading_comp` turns the reading of `φ_app`
through `coreMap ∘ crEnd` into that of `coreMap^*φ_app` through `crEnd`); the tail (`Sf.err_eq`, `TailHyp`: `err → 0`) makes
this `≤ δ₀(A₀)`, and the perturbation lemma for positivity/metric (as in `AtlasEndRawAux17`, `coreEnd_raw_late'`, or
`ShellBoundsLeavesLoc` line ~120) gives positivity and metric `≥ (2A₀)⁻¹`; jets `≤ A₀ + 1` (`jets_of_holder` on the `RefPhi`
`C³` bound). `B := 2A₀ + 1`. Template for the whole lemma: `coreEnd_raw_late'` (`AtlasEndRawAux17`). -/
theorem crC_endApp (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (B : ℝ), 0 < B ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (F : Fam) (d : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (n₀ : E3) (north : Bool) (x₀ : E3)
        (ψ₀ se : ℝ), CrEndPt (Is (k + Sf.N₀)) north x₀ se →
        ContMDiff 𝓘₇ 𝓘₇ ∞ (fun v => Sf.coreMapD hI k F (crEnd (Is (k + Sf.N₀)) d n₀ north x₀ ψ₀ se v)) ∧
        ContDiffOn ℝ 3 (fun v => se⁻¹ ^ 3 • chartReading
          (fun v => Sf.coreMapD hI k F (crEnd (Is (k + Sf.N₀)) d n₀ north x₀ ψ₀ se v))
          (Sf.datum hI k).φ v) (ball 0 1) ∧
        (∀ j ≤ 3, ∀ v ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ j (fun v => se⁻¹ ^ 3 • chartReading
          (fun v => Sf.coreMapD hI k F (crEnd (Is (k + Sf.N₀)) d n₀ north x₀ ψ₀ se v))
          (Sf.datum hI k).φ v) v‖ ≤ B) ∧
        (∀ v ∈ ball (0 : E7) 1, IsPositive (se⁻¹ ^ 3 • chartReading
          (fun v => Sf.coreMapD hI k F (crEnd (Is (k + Sf.N₀)) d n₀ north x₀ ψ₀ se v)) (Sf.datum hI k).φ v) ∧
          ∀ w : E7, B⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (se⁻¹ ^ 3 • chartReading
            (fun v => Sf.coreMapD hI k F (crEnd (Is (k + Sf.N₀)) d n₀ north x₀ ψ₀ se v))
            (Sf.datum hI k).φ v) w‖ ^ 2) := by
  exact CrudeW5.crC_endApp' hI Yc hY C K Kt Cp (crC_endRef Yc)

/-- **CA1d. Smoothness of a pull-back through a nonlinear map.**
`u ↦ pullAlt (Dπ u) (G (π u))` is `C²` for `G ∈ C²`, `π ∈ C³`.
Plan: `pullAlt B ω = (ContinuousAlternatingMap.compContinuousLinearMapCLM B) ω`; the map `(B, ω) ↦ pullAlt B ω` is a
continuous polynomial (multilinear in `(ω, B, B, B)`), hence `C^∞` (`ContinuousMultilinearMap.contDiff` composed with the
diagonal, or `IsBoundedBilinearMap`-style lemmas for `compContinuousLinearMap`); compose with `fderiv π ∈ C²`
(`hπ.fderiv_right`) and `G ∘ π ∈ C²`. Shares its set-up with `crA_pull_jets`. TRUE. -/
theorem crA_pull_contDiff {k : ℕ} {G : E7 → Alt k} {pm : E7 → E7} (hG : ContDiff ℝ 2 G) (hpm : ContDiff ℝ 3 pm) :
    ContDiff ℝ 2 (fun u => pullAlt (fderiv ℝ pm u) (G (pm u))) := by
  exact CrudeW2.pull_contDiff hG hpm

/-- **CR3c. The crude chart is smooth into the core cover.**
Plan: as `CoreBaseAux.coreChart_smooth` (`AtlasModelsCoreBaseAux1`) minus the final `coreMap`: the `N`-part is polynomial
(`nArg_contDiff`), the `Y`-part `ycast ∘ yCollapse z λ ∘ chartY y ∘ wProj` is smooth (`ycast_smooth`, `yCollapse_contMDiff`
with `λ ≥ 1`, `R₁ < |z|²` from `crude_z`; `hc.1`), every point lies in `coreCoverOpens` (`coC_mem`, `r_Y(chartY y w) ≤ R + 1` by
the 5th clause of `GoodChartY`), and `toCoreCover` is the subtype map there (`contMDiff_subtype`-type lemma used inside
`coreChart_smooth`). TRUE. -/
theorem crC_hat_smooth (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    {Cy : ℝ} (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY)
    (k : ℕ) (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hq : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32)
    (R : ℝ) (hR : modelRlo Yc.ah ≤ R) (hκR : coK hI Sf k F q * R < 1)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (y : Yc.ah.Y) (hy : Yc.ah.r y ≤ R) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (coPhiHatC hI Sf Yc hY k F q R chartY t₀ y) := by
  exact CrudeW3.crC_hat_smooth_pf hI Sf Yc hY chartY hc k F q hq R hR hκR t₀ y hy

end CrudeA2
end Approx
end EinsteinSmallDiameter
