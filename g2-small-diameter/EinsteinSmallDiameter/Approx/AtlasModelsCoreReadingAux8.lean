import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux7
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAuxW1d

/-!
# AtlasModelsCoreReadingAux8: the `C³` bound of the honest core reading

`coH_reading_c3'` has the statement of the lemma `coH_reading_c3` (`AtlasModelsC3Leaves.lean`, owned by the atlas-compatibility
side); once proved, wire that lemma with `:= by exact CoreReadingA8.coH_reading_c3' …` (the C3 file must then import this file —
check for an import cycle first: `AtlasModelsC3Leaves` imports only `AtlasModelsCoreCtx`, and nothing here imports it).
The rescaled chart `Φ'(u) = Ψ(t₀ + tProj u, chartY y (κ⁻¹ wProj u))` is isotropic at scale `s`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingA8

open Construction Existence Nil Models Construction.AHEndModel Phi1RR2 AtlasCpt15 AtlasCpt23
  CoreReadingA1 CoreReadingA2 CoreReadingA3 CoreReadingA4 CoreReadingA5 CoreReadingA6 CoreReadingA7

variable {Is : ℕ → ConstructionInput}

/-- **CR-8 (copy of the assembly `coH_reading'` with `μw = κ⁻¹`).**
Plan (same objects as `coH_reading'`, `AtlasModelsCoreReadingAux7.lean`):
1. Chart: `Φ' = coreMap F ∘ coRA_chart I q n_x s t₀ (gY ∘ (κ⁻¹ •))`; the factorisation `coRA_factor` with `μw = κ⁻¹` gives
   `coRA_chart … = Φ̂_τ ∘ (L_τ · + c_τ)`, `L_τ = coRA_lin (a s/g_s) κ⁻¹ e_τ` (state the `μw`-version of `coRA_chart_eq`).
2. Representation: `f(u) = pullAlt (B_τ) (Gapp_τ (L_τ u + c_τ))`, `B_τ = (κ/a) • L_τ`, `Gapp_τ = (g_s/a)⁻³ Φ̂_τ^*(coreMap^*φ_app)`
   (`coRA_rescale` without the difference, i.e. `pullAlt_smul'` and `field_simp`). `‖B_τ‖ ≤ max(1/a, 1 + |e|) ≤ 2`,
   `‖L_τ‖ ≤ max(κ⁻¹, (a/κ)(1+|e|)) ≤ 2a/κ` (`coRA_lin_norm`), `|e| ≤ 1` (`coRA_shear_le`).
3. Jets: `Gapp_τ = Gprod_τ + coRA_G …`: `‖D^j Gprod_τ‖ ≤ A` on `B(0,1)` (`RefPhi.2.1` + `jets_of_holder`), `‖D^j coRA_G‖ ≤ |K A||err| ≤ 1`
   for late members (`err → 0`: `coRA_eps_small` with a smaller `ε₀`, or `cpt_xlog_tendsto`). `coRA_iter_transfer` at `τ = tProj u`:
   `κ^j ‖D^j f(u)‖ ≤ 2³ (2a)^j (A + 1)`; the anchor `L_τ u + c_τ` has norm `≤ κ⁻¹ ‖wProj u‖ < 1/2` on the cylinder (prove the
   `wProj`-version of `coRA_lin_anchor`: coordinates `1,2,3` vanish, the others are `κ⁻¹ uᵢ`). `ContDiffOn`: from the representation.
4. Positivity and metric: `Gapp_τ` positive with metric `≥ (2A)⁻¹` on `B(0,1)` (as in `appRaw_generic`: `ApproxSolution.close`, the
   thickening `adm_thicken`/`exists_formInner_add_two_sided`, `read_metric_half`); `pullAlt B_τ` with `‖B_τ⁻¹‖ ≤ 2a`
   (`B_τ⁻¹ = diag(a, M⁻¹)`, `M⁻¹` the shear with `−e`): `formInner_pullAlt` gives metric `≥ (2A)⁻¹ (2a)⁻²`.
Constants: `Cc = max 1 (8 (2a)³ (A + 1)) ⊔ 8 a² A` (`a = coRA_a Cy`, `A` of `coRA_hat_props Cy`). -/
theorem coH_reading_c3' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cc : ℝ), 1 ≤ Cc ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      1 ≤ coK hI Sf k F q * R →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ContDiffOn ℝ 3 (fun u : E7 ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u) (chartY y ((coK hI Sf k F q)⁻¹ • wProj u))) (Sf.datum hI k).φ u) {u | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < coK hI Sf k F q / 2} ∧
          (∀ j ≤ 3, ∀ u ∈ {u : E7 | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < coK hI Sf k F q / 2},
            ‖iteratedFDeriv ℝ j (fun u : E7 ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u) (chartY y ((coK hI Sf k F q)⁻¹ • wProj u))) (Sf.datum hI k).φ u) u‖ * coK hI Sf k F q ^ j ≤ Cc) ∧
          (∀ u ∈ {u : E7 | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < coK hI Sf k F q / 2},
            IsPositive (((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u) (chartY y ((coK hI Sf k F q)⁻¹ • wProj u))) (Sf.datum hI k).φ u) ∧
            ∀ w : E7, Cc⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u) (chartY y ((coK hI Sf k F q)⁻¹ • wProj u))) (Sf.datum hI k).φ u) w‖ ^ 2) := by
  exact CoreReadingW1.coH_reading_c3'' hI hF Yc hY C K Kt Cp

end CoreReadingA8
end Approx
end EinsteinSmallDiameter
