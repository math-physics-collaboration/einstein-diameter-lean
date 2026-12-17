import EinsteinSmallDiameter.Approx.DiamPartsAux5

/-!
# Helpers for `diam_core`, part 6: the escape step

`dpe_escape`: one point `x` with `r ≤ L_T/4` of a datum, a hit path property `hhit` of `Y`, a bound `hlen` of the
`g_app`-distance by `μ ×` (the `g_Y`-length of a curve of `Y` lifted to the core cover) give a point `x'` with
`r ≥ L_T/4` at distance `≤ μ · (C_d(2 + L_T/(2g_s)) + 1)` (`coreMap_onto`, `dpd_limit`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem dpe_escape {I : ConstructionInput} {L : L4Inputs I} {K : ℝ → ℝ} (S : ApproxSolution I L K)
    (hgs : I.P.gs < I.P.LT) (hLb : I.P.LT < Scales.Lb I.P) (hτ : Scales.τ₀ I.P ≠ 0)
    (hr1 : I.P.r1 = I.P.LT / 4) (Cd : ℝ) (hCd0 : 0 ≤ Cd)
    (hhit : ∀ (y : I.AH.Y) (ρ : ℝ), I.AH.r y ≤ ρ → ∀ η : ℝ, 0 < η →
      ∃ (γ : ℝ → I.AH.Y) (T : ℝ), 0 ≤ T ∧ T ≤ 1 ∧ γ 0 = y ∧
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 γ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, I.AH.r (γ t) ≤ ρ) ∧ I.AH.r (γ T) = ρ ∧
        pathELength 𝓘₄ γ 0 T ≤ ENNReal.ofReal (Cd * (2 + 2 * ρ) + η))
    (μ : ℝ≥0∞)
    (hlen : ∀ (F : Fam) (n : E3) (γ : ℝ → I.AH.Y) (T : ℝ) (hT : 0 ≤ T)
      (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 γ (Icc 0 T))
      (hr : ∀ t ∈ Icc 0 T, I.P.gs * I.AH.r (γ t) < I.P.r1) (ℓ' : ℝ≥0∞), 0 < ℓ' →
      pathELength 𝓘₄ γ 0 T ≤ ℓ' →
      riemannianEDist 𝓘₇
        (TauCeti.WithMetric.toWithMetric (Assembly.formMetricOf S.φ S.smooth S.positive)
          (L.coreMap F ⟨(n, γ 0), hr 0 ⟨le_rfl, hT⟩⟩))
        (TauCeti.WithMetric.toWithMetric (Assembly.formMetricOf S.φ S.smooth S.positive)
          (L.coreMap F ⟨(n, γ T), hr T ⟨hT, le_rfl⟩⟩)) ≤ μ * ℓ')
    (x : I.sevenManifold.M) (hx : I.rM x ≤ I.P.LT / 4) :
    ∃ x' : I.sevenManifold.M, I.P.LT / 4 ≤ I.rM x' ∧
      riemannianEDist 𝓘₇ (TauCeti.WithMetric.toWithMetric (Assembly.formMetricOf S.φ S.smooth S.positive) x)
        (TauCeti.WithMetric.toWithMetric (Assembly.formMetricOf S.φ S.smooth S.positive) x') ≤
        μ * ENNReal.ofReal (Cd * (2 + I.P.LT / (2 * I.P.gs)) + 1) := by
  set D := S.datum hgs hLb hτ with hD
  by_cases hxe : I.rM x = I.P.LT / 4
  · refine ⟨x, hxe.ge, ?_⟩
    simp [riemannianEDist_self]
  have hxlt : I.rM x < I.P.LT / 4 := lt_of_le_of_ne hx hxe
  obtain ⟨F, q, hq⟩ := L.coreMap_onto x (hr1 ▸ hxlt)
  have hrx : I.rM x = I.P.gs * I.AH.r q.1.2 := by rw [← hq]; exact L.coreMap_radius F q
  have hgs0 := I.P.gs_pos
  have key := dpd_limit D x (I.P.LT / 4) (μ * ENNReal.ofReal (Cd * (2 + I.P.LT / (2 * I.P.gs)) + 1)) (fun n ↦ ?_)
  · exact key
  -- the point for a given `n`
  set δ' : ℝ := 1 / ((n : ℝ) + 1) with hδ'
  have hδ'pos : 0 < δ' := by positivity
  set ρ : ℝ := (I.P.LT / 4 - δ') / I.P.gs with hρ
  have hgρ : I.P.gs * ρ = I.P.LT / 4 - δ' := by rw [hρ]; field_simp
  by_cases hy : I.AH.r q.1.2 ≤ ρ
  · obtain ⟨γ, T, hT0, hT1, hγ0, hγs, hγr, hγT, hγl⟩ := hhit q.1.2 ρ hy 1 one_pos
    have hlt : ∀ t ∈ Icc 0 T, I.P.gs * I.AH.r (γ t) < I.P.r1 := by
      intro t ht
      calc I.P.gs * I.AH.r (γ t) ≤ I.P.gs * ρ := mul_le_mul_of_nonneg_left (hγr t ht) hgs0.le
        _ = I.P.LT / 4 - δ' := hgρ
        _ < I.P.r1 := by rw [hr1]; linarith
    have hρle : 2 * ρ ≤ I.P.LT / (2 * I.P.gs) := by
      have h1 : ρ ≤ (I.P.LT / 4) / I.P.gs := div_le_div_of_nonneg_right (by linarith) hgs0.le
      calc 2 * ρ ≤ 2 * ((I.P.LT / 4) / I.P.gs) := by linarith
        _ = I.P.LT / (2 * I.P.gs) := by field_simp; ring
    have hle : pathELength 𝓘₄ γ 0 T ≤ ENNReal.ofReal (Cd * (2 + I.P.LT / (2 * I.P.gs)) + 1) :=
      hγl.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    have hpos : 0 < ENNReal.ofReal (Cd * (2 + I.P.LT / (2 * I.P.gs)) + 1) := by
      apply ENNReal.ofReal_pos.2
      have : 0 ≤ Cd * (2 + I.P.LT / (2 * I.P.gs)) := by
        apply mul_nonneg hCd0; have := I.P.LT_pos; positivity
      linarith
    have hl := hlen F q.1.1 γ T hT0 hγs hlt _ hpos hle
    have hx0 : L.coreMap F ⟨(q.1.1, γ 0), hlt 0 ⟨le_rfl, hT0⟩⟩ = x := by
      rw [← hq]
      congr 1
      exact Subtype.ext (Prod.ext rfl hγ0)
    rw [hx0] at hl
    refine ⟨L.coreMap F ⟨(q.1.1, γ T), hlt T ⟨hT0, le_rfl⟩⟩, ?_, hl⟩
    show I.P.LT / 4 - 1 / ((n : ℝ) + 1) ≤ I.rM (L.coreMap F ⟨(q.1.1, γ T), hlt T ⟨hT0, le_rfl⟩⟩)
    rw [L.coreMap_radius F]
    show I.P.LT / 4 - δ' ≤ I.P.gs * I.AH.r (γ T)
    rw [hγT, hgρ]
  · push Not at hy
    refine ⟨x, ?_, ?_⟩
    · show I.P.LT / 4 - 1 / ((n : ℝ) + 1) ≤ I.rM x
      rw [hrx]
      show I.P.LT / 4 - δ' ≤ _
      rw [← hgρ]
      exact (mul_lt_mul_of_pos_left hy hgs0).le
    · simp [riemannianEDist_self]

end Approx
end EinsteinSmallDiameter
