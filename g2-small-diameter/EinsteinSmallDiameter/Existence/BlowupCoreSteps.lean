import EinsteinSmallDiameter.Existence.BlowupCore

/-!
# Decomposition of `core_passing_C1`

`CoreReadConv`: along `φs`, `κ_n → κl`, the base points `y₀ n → yl`, and the rescaled readings of
`η_n` in the core charts `q ↦ Ψ_n(t₀ + tProj q, chartY y (wProj q))` converge in `C¹` on `B(0, 1/4)`,
for each fixed chart `(t₀, y)`, to the readings of a 3-form `ζ` on `ℝ³ × Y` in the charts
`coreChart t₀ y` of `ℝ³ × Y`. `core_passing_C1'` is derived from
`core_readings_limit`, `core_limit_equation`, `core_limit_props`, `core_limit_holder`; these four are
in `BlowupCoreSplit*.lean` (primed names).
`CoreReadConv` is per chart.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- The chart `q ↦ (t₀ + tProj q, chartY y (wProj q))` of `ℝ³ × Y`. -/
noncomputable def coreChart {AH : AtiyahHitchinData} (chartY : AH.Y → E4 → AH.Y)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (y : AH.Y) : E7 → E3 × AH.Y :=
  fun q => (t₀ + tProj q, chartY y (wProj q))

/-- **Convergence of the core readings**: along `φs`, `κ_n → κl`, `y₀ n → yl`, and for EACH core chart
`(t₀, y)` the rescaled readings converge in `C¹` uniformly on `closedBall 0 (1/8)` to the reading of
`ζ` in `coreChart t₀ y`. (Uniformity over all `‖t₀‖ ≤ T`, `r(y) ≤ T`
is not claimed: it does not follow from the hypotheses, since `chartY` is an arbitrary family.) -/
def CoreReadConv {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x)
    (F : ContraForms H i x) (φs : ℕ → ℕ) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 3)
    (κl : ℝ) (yl : H.Yc.ah.Y) : Prop :=
  Tendsto (fun n => (S.m (φs n)).κ) atTop (𝓝 κl) ∧ Tendsto (fun n => S.y₀ (φs n)) atTop (𝓝 yl) ∧
  ∀ (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y), ∀ ε > 0, ∀ᶠ n in atTop,
    ∀ p ∈ closedBall (0 : E7) (1 / 8),
      ‖rescRead (D (i (φs n))) δ (x (φs n))
          (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) (F.η (φs n)) p -
        chartReading (coreChart H.models.chartY t₀ y) ζ p‖ ≤ ε ∧
      ‖fderiv ℝ (rescRead (D (i (φs n))) δ (x (φs n))
          (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) (F.η (φs n))) p -
        fderiv ℝ (chartReading (coreChart H.models.chartY t₀ y) ζ) p‖ ≤ ε

/-- **Lemma (core base points stay bounded).** `r(y₀ n) ≤ 2/t` eventually; along a subsequence
`y₀ n → yl` and `κ_n → κl ∈ [t, 1]`. Proof: `S.charts` at `t₀ = 0`, `y = y₀ n`, `p = 0`
(`chartY_zero`, `Ψ 0 y₀ = x`): `|1 − κ_n max(r(y₀ n), 1)| ≤ ε_n`, so `r(y₀ n) ≤ (1 + ε_n)/t`; the
sublevel set `{r ≤ 2/t}` is compact (`AtiyahHitchinData.r_tendsto`, `r_continuous`);
`IsCompact.tendsto_subseq` for `y₀`, then for `κ ∈ [t,1]`. -/
theorem core_base_point (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) :
    ∃ (φs : ℕ → ℕ) (κl : ℝ) (yl : H.Yc.ah.Y), StrictMono φs ∧ S.t ≤ κl ∧ κl ≤ 1 ∧
      Tendsto (fun n => (S.m (φs n)).κ) atTop (𝓝 κl) ∧
      Tendsto (fun n => S.y₀ (φs n)) atTop (𝓝 yl) := by
  have ht := S.ht
  have hε : Tendsto (fun n => H.models.ε (i n)) atTop (𝓝 0) := H.models.hε.comp hi
  obtain ⟨N, hN⟩ := (hε.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists_forall_of_atTop
  have hbd : ∀ n, N ≤ n → H.Yc.ah.r (S.y₀ n) ≤ 2 / S.t := by
    intro n hn
    have hεn := hN n hn
    obtain ⟨h1, h2, h3⟩ := S.charts n
    have hR0 : (0:ℝ) ≤ H.models.R (i n) := (H.Yc.ah.r_nonneg _).trans h2
    obtain ⟨-, -, h3'⟩ := h3 0 (by simpa using hR0) (S.y₀ n) h2
    have hb := h3' 0 (Metric.mem_ball_self (by norm_num))
    simp only [map_zero, (S.m n).chartY_zero, add_zero] at hb
    rw [h1] at hb
    have hρ := (D (i n)).ρ_pos (x n)
    rw [div_self hρ.ne', abs_le] at hb
    have hκ := S.hκ n
    have hmax : 1 ≤ max (H.Yc.ah.r (S.y₀ n)) 1 := le_max_right _ _
    have hle : (S.m n).κ * max (H.Yc.ah.r (S.y₀ n)) 1 ≤ 2 := by linarith [hb.1]
    have : S.t * max (H.Yc.ah.r (S.y₀ n)) 1 ≤ 2 := by
      calc _ ≤ (S.m n).κ * max (H.Yc.ah.r (S.y₀ n)) 1 :=
            mul_le_mul_of_nonneg_right hκ (by linarith)
        _ ≤ 2 := hle
    rw [le_div_iff₀ ht.1]
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left (H.Yc.ah.r (S.y₀ n)) 1) ht.1.le]
  have hcpt : IsCompact {y : H.Yc.ah.Y | H.Yc.ah.r y ≤ 2 / S.t} := by
    have h1 := (H.Yc.ah.r_tendsto).eventually (Filter.eventually_ge_atTop (2 / S.t + 1))
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 h1
    refine IsCompact.of_isClosed_subset hK (isClosed_le H.Yc.ah.r_continuous continuous_const) ?_
    intro y hy
    by_contra hyK
    have := hKs hyK
    simp only [Set.mem_ofPred_eq] at this hy
    linarith
  have hmem : ∀ n, (S.y₀ (n + N), (S.m (n + N)).κ) ∈
      {y : H.Yc.ah.Y | H.Yc.ah.r y ≤ 2 / S.t} ×ˢ Icc S.t 1 := fun n =>
    ⟨hbd _ (by omega), S.hκ _, (S.m _).κ_le⟩
  obtain ⟨⟨yl, κl⟩, hmem', φ, hφ, hlim⟩ :=
    (hcpt.prod isCompact_Icc).tendsto_subseq hmem
  have h1 : Tendsto (fun n => S.y₀ (φ n + N)) atTop (𝓝 yl) :=
    ((continuous_fst.tendsto _).comp hlim)
  have h2 : Tendsto (fun n => (S.m (φ n + N)).κ) atTop (𝓝 κl) :=
    ((continuous_snd.tendsto _).comp hlim)
  refine ⟨fun n => φ n + N, κl, yl, fun a b hab => by simpa using hφ hab, hmem'.2.1, hmem'.2.2, h2, h1⟩

-- Boundedness of the readings uniformly over `{r ≤ T}` needs a displacement bound on `chartY`:
-- see `core_readings_bounded'` (`BlowupCoreStepsAux1.lean`); the single-chart version is
-- `cs_bounded_one` (`BlowupCoreSplit2.lean`).

-- The lemmas `core_readings_limit`, `core_limit_equation`, `core_limit_props`, `core_limit_holder` and
-- the assembly `core_passing_C1'` are proved (in other files) as
-- `core_readings_limit'` (`BlowupCoreSplit2.lean`), `core_limit_equation'` (`BlowupCoreSplit4.lean`),
-- `core_limit_props'` (`BlowupCoreSplit3.lean`), `core_limit_holder'` (`BlowupCoreSplit2.lean`);
-- `core_passing_C1'` is in `BlowupCorePassing.lean`.

end Existence
end EinsteinSmallDiameter
