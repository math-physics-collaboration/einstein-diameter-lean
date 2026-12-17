import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux3
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux4
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW6a
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW6b

/-!
# M1 crude-core reading `coC_reading`: proof plan, split

`coC_reading` holds with error
`C(Cy)/R² + C R² ε_N log(1/ε_N)`. The crude chart `Φ` is degenerate: its `Y`-part factors
through a ray, so `close3` cannot be applied to `Φ`. One extra bound on the `Y`-atlas is needed (`r_Y ∘ chartY` in `C³`,
see CR3b; an extra conjunct of `GoodChartY`).
Split (`Φ̂ p = toCoreCover(q, (n_x · nScale(s(t₀ + tProj p)), yCollapse z_x λ (chartY y (wProj p))))`, `Φ = coreMap F ∘ Φ̂`):
* CR1 `coC_target_close`: `‖coreReading (coMC R) y − dt¹²³‖_{C^{1,α}(B(0,1/2))} ≤ Cq₀(Cy)/R²`;
* CR2 `coC_prod_exact`: `s⁻³ Φ̂^*φ_prod = dt¹²³` EXACTLY on `B(0,1)` (the `W`-terms pull back to `0` through the
  rank-one `Y`-part; `λ¹²³ = s³dt¹²³` exactly, the `nMul` group term being killed by `dt³`);
* CR3 `coC_corr_small` (split into CR3a–d): `‖s⁻³(Φ^*φ_app − Φ̂^*φ_prod)‖_{C^{1,α}}
  ≤ C R² · err` via `close3` on UNWRAPPED core-end charts at the LOCAL scale `ρ_j ≥ (R₁+1)s/R` and the factorisation
  `Φ̂ = Φ_e ∘ π_j` on balls of radius `c ρ_j/s`, `|D^i π_j| ≤ C (s/ρ_j)` (`s/ρ_j ≤ R/(R₁+1)`), pull-back and covering lemmas;
* `coC_reading'` (assembly): triangle inequality; then `coC_reading := by exact coC_reading' …` in
  `AtlasModelsCoreReading.lean` (plus `import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrude` there).

`coC_reading'` is the assembly from CR1–CR3; CR3 is `CrudeA3.coC_corr_small'` (Aux3) and `co_atlasC` is `CrudeA4.co_atlasC'` (Aux4), both from the lemmas of
Aux1/Aux2 and the `GoodChartY` conjunct (hypothesis `hc4`); route: re-centring at every point (no
covering), RANK-ONE pull-back bound (the naive `‖B‖³` count fails in the crude band), end
charts at the lower radius `R₁ + 1` (`crC_endRef`). `co_atlas'` (Aux5) = `co_atlas` from
`co_atlasH` and `co_atlasC`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **CR1 (target of the crude reading).** With `κ_m = 1/R` (`coreMdl_κ`, `R > 4`), `coreReading − dt¹²³ =
R⁻² Σ dtⁱ ∧ chartY^*Wᵢ`, whose `C^{1,α}` norm on `B(0, 1/2)` is `≤ C·Cy/R²` (`GoodChartY`: `C³` bounds of `chartWRead`, and
`chartWRead` is exactly the coefficient matrix of `chartY^*Wᵢ`; `wProj` is a coordinate projection).
Restated with the orientation `dt¹²³ − coreReading` used by the assembly and with the smoothness of
`coreReading` (`ContDiff ℝ 2`: `chartY y` is `C^∞` (`hc.1`), `mfderiv` of a smooth map is smooth, `W i` smooth forms; the
assembly needs it for the triangle inequality). Plan for the bound: on `B(0,1/2)`, `coreReading − dt¹²³ =
R⁻² Σ dtⁱ ∧ (Wᵢ-reading ∘ wProj)` (`coreMdl_κ`, `κ = 1/R` since `R ≥ 4`); the reading of `Wᵢ` in `chartY y` at `w` is the bilinear
form with matrix `chartWRead … i y w`, whose jets of order `≤ 2` are `≤ Cy` on `B(0,1)` (last clause of `GoodChartY`); the
wedge with the constant `dtⁱ` and the composition with `wProj` (norm `≤ 1`) cost absolute constants;
`coRA_holder_of_C2` (`C^{1,α} ≤ b₀ + b₁ + 2b₂`). `Cq₀ = C_abs·(|Cy| + 1)`. Template: `CoreReadingA5.coRA_prod_reading`'s
treatment of the `W`-terms. TRUE. -/
theorem coC_target_close (Yc : CoreY) :
    ∀ Cy : ℝ, ∃ Cq₀ : ℝ, ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ R : ℝ, 4 ≤ R → ∀ y : Yc.ah.Y,
        ContDiff ℝ 2 (fun p ↦ coreReading (coMC Yc chartY hc R) y p) ∧
        holderENormOn 1 α₀ (ball 0 (1 / 2))
          (fun p ↦ elemForm ![1, 2, 3] - coreReading (coMC Yc chartY hc R) y p) ≤ ENNReal.ofReal (Cq₀ / R ^ 2) := by
  exact CrudeW6.coC_target_close' Yc

/-- **CR2 (the product part is exact).** On `B(0, 1)`, `s⁻³ Φ̂^*φ_prod = dt¹²³`: `φ_prod = λ¹²³ + Σ λⁱ ∧ g_s²Wᵢ`
(`phiProd`); the `Y`-component of `Φ̂` is `w ↦ yRay z (λ hHat(r_Y(chartY y w)))`, a map through `ℝ`, so its pull-back of a
2-form vanishes (`mpullback` of a 2-form along a map whose differential has rank `≤ 1`: alternation); `Φ̂^*λⁱ = s(dtⁱ +
group term in dt³)` (`reading_lam_cpt` with the base point shifted to `n_x · nScale(s t₀)`), and `λ¹²³ = s³ dt¹²³` exactly.
`toCoreCover` is the identity on the image (`g_s r_Y ≤ g_s λ(R + 2) ≤ 1.1 s ≤ L_T/29 < r₁`). -/
theorem coC_prod_exact (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    {Cy : ℝ} (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY)
    (k : ℕ) (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hq : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32)
    (R : ℝ) (hR : modelRlo Yc.ah ≤ R) (hκR : coK hI Sf k F q * R < 1)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (ht₀ : ‖t₀‖ ≤ R) (y : Yc.ah.Y) (hy : Yc.ah.r y ≤ R) :
    ∀ p ∈ ball (0 : E7) 1, (coS hI Sf k F q)⁻¹ ^ 3 •
      chartReading (coPhiHatC hI Sf Yc hY k F q R chartY t₀ y) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p =
        elemForm ![1, 2, 3] := by
  exact CrudeW6.coC_prod_exact' hI Sf Yc hY chartY hc k F q hq R hR hκR t₀ ht₀ y hy

/-- **CR3 (the correction `φ_app − φ_prod` along the crude chart).** Tail form as `coC_reading`:
the difference `s⁻³(Φ^*φ_app − Φ̂^*φ_prod)` is `C²` and its `C^{1,α}(B(0,1/2))` norm is `≤ Cr·coErr`.
Proved as `CrudeA3.coC_corr_small'` (`AtlasModelsCoreReadingCrudeAux3.lean`) from the lemmas of Aux1/Aux2, with the extra
hypothesis `hc4` (order-`1..3` bound of `hHat ∘ r_Y ∘ chartY y`, the `GoodChartY` conjunct).
Route (no covering, re-centring at every point; the pull-back bound must be the
RANK-ONE one, `‖pullCLM((s_e/s)L)‖ ≤ 1 + 3|e|`, since the `nMul` shear `e ≤ (R+1)/512` is NOT bounded in the crude band —
with `‖B‖³` the error would be `R⁷ε log`, which exceeds `ε^{1/4}`). -/
theorem coC_corr_small (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cr : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k → coK hI Sf k F q * R < 1 →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ContDiff ℝ 2
            (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 •
              chartReading (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p)
                ((coMC Yc chartY hc R).chartY y (wProj p))) (Sf.datum hI k).φ p -
              (coS hI Sf k F q)⁻¹ ^ 3 • chartReading (coPhiHatC hI Sf Yc hY k F q R chartY t₀ y)
                (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) ∧
          holderENormOn 1 α₀ (ball 0 (1 / 2))
            (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 •
              chartReading (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p)
                ((coMC Yc chartY hc R).chartY y (wProj p))) (Sf.datum hI k).φ p -
              (coS hI Sf k F q)⁻¹ ^ 3 • chartReading (coPhiHatC hI Sf Yc hY k F q R chartY t₀ y)
                (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) ≤ ENNReal.ofReal (Cr * coErr Sf k) := by
  exact fun Cy => (CrudeA3.coC_corr_small' hI hF Yc hY C K Kt Cp Cy).imp fun _ h => h.imp fun _ h =>
    fun Sf hT chartY hc => h Sf hT chartY hc hc.2.2.2.2.2.2.2

/-- **`coC_reading` from CR1–CR3** (same statement as `coC_reading`). Constants: `Cr := 2Cr₃`, `Cq := 2|Cq₀|`; on
`B(0,1/2)` the reading minus `coreReading` is (CR3 difference) + (`dt¹²³ − coreReading`), using CR2
(`s⁻³Φ̂^*φ_prod = dt¹²³` on `B(0,1)`); `sba_holder_triangle`; `Cq₀/R² ≤ |Cq₀|/R ≤ ε/2` (`2|Cq₀| ≤ Rε`, `R ≥ 1`) and
`Cr₃·coErr ≤ ε/2`. -/
theorem coC_reading' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cr : ℝ) (Cq : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      coK hI Sf k F q * R < 1 →
      ∀ ε : ℝ, Cr * coErr Sf k ≤ ε → Cq ≤ R * ε →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          holderENormOn 1 α₀ (ball 0 (1 / 2))
            (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p) ((coMC Yc chartY hc R).chartY y (wProj p))) (Sf.datum hI k).φ p - coreReading (coMC Yc chartY hc R) y p) ≤
              ENNReal.ofReal ε := by
  intro Cy
  obtain ⟨Cq₀, hCR1⟩ := coC_target_close Yc Cy
  obtain ⟨N₁, Cr, hCR3⟩ := coC_corr_small hI hF Yc hY C K Kt Cp Cy
  refine ⟨N₁, 2 * Cr, 2 * |Cq₀|, ?_⟩
  intro Sf hT chartY hc k F q hρ R hRlo hRX hκR ε hε hCq t₀ ht₀ y hy
  have hR4 : 4 < R := by unfold modelRlo at hRlo; linarith [Yc.ah.two_lt_R₁]
  have hR0 : 0 < R := by linarith
  obtain ⟨hDcd, hDh⟩ := hCR3 Sf hT chartY hc k F q hρ R hRlo hRX hκR t₀ ht₀ y hy
  obtain ⟨hcRcd, hcRh⟩ := hCR1 chartY hc R hR4.le y
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ R * ε := le_trans (by positivity) hCq
    nlinarith
  set D := (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 •
      chartReading (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p)
        ((coMC Yc chartY hc R).chartY y (wProj p))) (Sf.datum hI k).φ p -
      (coS hI Sf k F q)⁻¹ ^ 3 • chartReading (coPhiHatC hI Sf Yc hY k F q R chartY t₀ y)
        (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) with hD
  set f₂ : E7 → Alt 3 := fun p ↦ elemForm ![1, 2, 3] - coreReading (coMC Yc chartY hc R) y p with hf₂
  have he : ∀ p ∈ ball (0 : E7) (1 / 2), f₂ p =
      (((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p) ((coMC Yc chartY hc R).chartY y (wProj p))) (Sf.datum hI k).φ p - coreReading (coMC Yc chartY hc R) y p) - D p := by
    intro p hp
    have h2 := coC_prod_exact hI Sf Yc hY chartY hc k F q hρ R hRlo hκR t₀ ht₀ y hy p
      (ball_subset_ball (by norm_num) hp)
    simp only [hf₂, hD]
    rw [h2]
    abel
  have hf₂cd : ContDiffOn ℝ 1 f₂ (ball 0 (1 / 2)) :=
    ((contDiff_const.sub hcRcd).of_le (by norm_num)).contDiffOn
  have hDcd1 : ContDiffOn ℝ 1 D (ball 0 (1 / 2)) := (hDcd.of_le (by norm_num)).contDiffOn
  have h1cd : ContDiffOn ℝ 1 (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p) ((coMC Yc chartY hc R).chartY y (wProj p))) (Sf.datum hI k).φ p - coreReading (coMC Yc chartY hc R) y p) (ball 0 (1 / 2)) :=
    (hf₂cd.add hDcd1).congr (fun p hp => by rw [he p hp]; abel)
  have htri := ShellBoundsAux.sba_holder_triangle α₀ (isOpen_ball (x := (0 : E7)) (ε := 1 / 2)) h1cd hDcd1 he
  refine htri.trans ?_
  have hq : Cq₀ / R ^ 2 ≤ ε / 2 := by
    have h1 : Cq₀ ≤ |Cq₀| := le_abs_self _
    have h2 : |Cq₀| ≤ R * ε / 2 := by linarith
    have hR2 : R ≤ R ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg Cq₀]
  have hr : Cr * coErr Sf k ≤ ε / 2 := by linarith
  calc holderENormOn 1 α₀ (ball 0 (1 / 2)) f₂ + holderENormOn 1 α₀ (ball 0 (1 / 2)) D
      ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        gcongr
        · exact hcRh.trans (ENNReal.ofReal_le_ofReal hq)
        · exact hDh.trans (ENNReal.ofReal_le_ofReal hr)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

/-- **CA-C ((A8) for the crude chart, the second conjunct of `co_atlas` on its own).**
Proved as `CrudeA4.co_atlasC'` (`AtlasModelsCoreReadingCrudeAux4.lean`) from `crC_factor`, `crC_endApp` and the generic
`crA_transition_of_factor`, with the extra hypothesis `hc4` (the `GoodChartY` conjunct).
Constants: `cX = 1/2`, `μ = min 1 (κ₀/θ)` (`s_e/ρ(Φ p) = θ = crTheta` exactly), `Λ(r) = Cf⁴(2/r)⁶`, `r₂ r = μ/(2Λ(r))`,
`CA r = 30 C θ (μ/2)^{-2} Λ(r)³`. The lower bound `ρ/s ≥ (R₁+1)/R` is not used separately: the factorisation through an end
chart at the local scale contains it. -/
theorem co_atlasC (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∃ cX > 0, ∀ c₀ ∈ Set.Ioc 0 cX, ∀ A : ℝ, 0 < A → ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
        ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
        (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
        ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
          coK hI Sf k F q * R < 1 →
          CoreAtlasCompat (G.atlas k) (coPsiC hI Sf Yc hY k F q R) (coMC Yc chartY hc R) R r₂ CA := by
  exact fun Cy => (CrudeA4.co_atlasC' hI hF Yc hY C K Kt Cp Cy).imp fun _ h Sf hT => (h Sf hT).imp fun _ h =>
    ⟨h.1, fun c₀ hc A hA => (h.2 c₀ hc A hA).imp fun _ h => h.imp fun _ h => ⟨h.1, fun G hG hraw chartY hc =>
    h.2 G hG hraw chartY hc hc.2.2.2.2.2.2.2⟩⟩

end Approx
end EinsteinSmallDiameter
