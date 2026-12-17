import EinsteinSmallDiameter.Approx.Verify
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Decomposition of `fam_torsion` (the torsion theorem for the approximate solution)

`HTorsion` for an arbitrary scale atlas `G` is split by the region of the chart centre `x` (all thresholds in
terms of the datum: `L_T = 8r_c`):
* `torsion_chart_bulk` — `r(x) ≥ L_T/2 = 4r_c` (the chart image lies in `{r ≥ 2r_c}`, where `φ_app = φ_add`);
* `torsion_chart_shell` — `L_T/32 ≤ r(x) ≤ L_T/2`;
* `torsion_chart_core` — `r(x) ≤ L_T/32 = r_c/4` (the chart image lies in `{r ≤ r_c}`, `φ_app = φ_C + aλ¹²³`);
* `torsion_rate` — `ε log(1/ε) → 0` and `ε log(1/ε)·(L_b/g_s)^{1/3} → 0`.
`fam_torsion'` (same statement as `fam_torsion`) follows from them.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

/-- The chart quantity of the torsion assumption at the centre `x`: `‖ρ(x)⁻⁴ Φ_x^*T₁‖_{C^{1,α}(B_{c₀})}`. -/
noncomputable def torsionChart (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α) (x : D.M) :
    ℝ≥0∞ :=
  holderENormOn 1 α (Metric.ball 0 c₀) (fun p ↦ (D.ρ x)⁻¹ ^ 4 • chartReading (A.chart x) D.T₁ p)

/-- Helper for `torsion_rate`: `t log t → 0` as `t → 0⁺`. -/
theorem tr_aux_tlog : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.rpow_one, mul_comm]

/-- Helper for `torsion_rate`: the two explicit expressions in `t = L_T/L₂`. -/
theorem tr_aux_pair (t : ℝ) (ht : 0 < t) (c : ℝ) (hc : 0 < c) :
    c * t ^ 2 * Real.log (1 / (c * t ^ 2)) = -(c * Real.log c) * t ^ 2 - 2 * c * t * (t * Real.log t) ∧
    c * t ^ 2 * Real.log (1 / (c * t ^ 2)) * (1 / (c * t ^ 3)) ^ (1 / 3 : ℝ) =
      c / c ^ (1 / 3 : ℝ) * (-(Real.log c) * t - 2 * (t * Real.log t)) := by
  have hl : Real.log (1 / (c * t ^ 2)) = -(Real.log c + 2 * Real.log t) := by
    rw [one_div, Real.log_inv, Real.log_mul hc.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hr : (1 / (c * t ^ 3)) ^ (1 / 3 : ℝ) = 1 / (c ^ (1 / 3 : ℝ) * t) := by
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, Real.mul_rpow hc.le (by positivity)]
    congr 2
    rw [show (t ^ 3 : ℝ) = t ^ (3 : ℝ) by norm_cast, ← Real.rpow_mul ht.le]; norm_num
  have hc3 : 0 < c ^ (1 / 3 : ℝ) := by positivity
  refine ⟨by rw [hl]; ring, ?_⟩
  rw [hl, hr]
  field_simp
  ring

/-- `ε log(1/ε) → 0` and `ε log(1/ε)·(L_b/g_s)^{1/3} → 0` along the family
(`ε = 3/(2π(k+N₀+N₁))`, `L_b/g_s = (5(k+N₀+N₁)/3)^{1/2}L_T/g_s ≍ ε^{−3/2}`, so the product is
`≍ ε^{1/2}log(1/ε)`; `FamilyScales`, `Real.tendsto_log_mul_rpow_nhds_zero`-type limits). -/
theorem torsion_rate (hI : FamilyScales Is) (Sf : SolFamily Is) :
    Tendsto (fun k ↦ (Sf.datum hI k).gs / (Sf.datum hI k).LT *
      Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ (Sf.datum hI k).gs / (Sf.datum hI k).LT *
      Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs) *
        ((Sf.datum hI k).Lb / (Sf.datum hI k).gs) ^ |δ₀|) atTop (𝓝 0) := by
  obtain ⟨N₁, h⟩ := famV_rel hI
  have ht := famV_tendsto hI Sf.N₀
  set t : ℕ → ℝ := fun k => (Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2 with ht_def
  have hpi := Real.pi_pos
  set c : ℝ := 5 / (2 * Real.pi) with hc_def
  have hc : 0 < c := by positivity
  have htpos : ∀ k, 0 < t k := fun k => (h (k + Sf.N₀)).2.1
  have ht' : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall htpos⟩
  have hδ : |δ₀| = (1/3 : ℝ) := by
    unfold δ₀; rw [abs_of_neg (by norm_num)]; norm_num
  have key : ∀ k, (Sf.datum hI k).gs / (Sf.datum hI k).LT = c * t k ^ 2 ∧
      (Sf.datum hI k).Lb / (Sf.datum hI k).gs = 1 / (c * t k ^ 3) := by
    intro k
    obtain ⟨-, ht0, -, hg, hLb, -⟩ := h (k + Sf.N₀)
    have hT := (Is (k + Sf.N₀)).P.LT_pos
    have h2 := (Is (k + Sf.N₀)).P.L2_pos
    have hLb' : Scales.Lb (Is (k + Sf.N₀)).P = (Is (k + Sf.N₀)).P.L2 := by
      have : (Is (k + Sf.N₀)).P.LT / Scales.Lb (Is (k + Sf.N₀)).P = (Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2 := hLb
      have hb : 0 < Scales.Lb (Is (k + Sf.N₀)).P := by
        have := famV_LT_lt hI (k + Sf.N₀); linarith
      field_simp at this
      linarith
    have e1 : (Sf.datum hI k).gs / (Sf.datum hI k).LT = c * t k ^ 2 := hg
    refine ⟨e1, ?_⟩
    have e2 : (Sf.datum hI k).Lb = (Is (k + Sf.N₀)).P.L2 := hLb'
    have e3 : (Sf.datum hI k).gs = c * t k ^ 2 * (Sf.datum hI k).LT := by
      have hT' : (Sf.datum hI k).LT ≠ 0 := hT.ne'
      rw [← e1]; field_simp
    have e4 : (Sf.datum hI k).LT = t k * (Is (k + Sf.N₀)).P.L2 := by
      simp only [ht_def]; field_simp; rfl
    rw [e2, e3]
    have hL : (Sf.datum hI k).LT = t k * (Is (k + Sf.N₀)).P.L2 := e4
    have := htpos k
    rw [hL]
    field_simp
  have hlog : ∀ k, (Sf.datum hI k).LT / (Sf.datum hI k).gs = 1 / (c * t k ^ 2) := by
    intro k
    have hT : 0 < (Sf.datum hI k).LT := (Sf.datum hI k).gs_pos.trans (Sf.datum hI k).gs_lt
    have := (key k).1
    rw [← this]; field_simp
  have hA : Tendsto (fun k => t k * Real.log (t k)) atTop (𝓝 0) := tr_aux_tlog.comp ht'
  have hP1 : Tendsto (fun k => -(c * Real.log c) * t k ^ 2 - 2 * c * t k * (t k * Real.log (t k)))
      atTop (𝓝 0) := by
    have := ((ht.pow 2).const_mul (-(c * Real.log c))).sub ((ht.const_mul (2 * c)).mul hA)
    rwa [show (-(c * Real.log c)) * (0:ℝ) ^ 2 - 2 * c * 0 * 0 = 0 by ring] at this
  have hP2 : Tendsto (fun k => c / c ^ (1/3 : ℝ) * (-(Real.log c) * t k - 2 * (t k * Real.log (t k))))
      atTop (𝓝 0) := by
    have := (((ht.const_mul (-(Real.log c)))).sub (hA.const_mul 2)).const_mul (c / c ^ (1/3 : ℝ))
    rwa [show c / c ^ (1/3 : ℝ) * (-(Real.log c) * 0 - 2 * 0) = 0 by ring] at this
  refine ⟨hP1.congr (fun k => ?_), hP2.congr (fun k => ?_)⟩
  · rw [(key k).1, hlog k]; exact (tr_aux_pair (t k) (htpos k) c hc).1.symm
  · rw [(key k).1, hlog k, (key k).2, hδ]; exact (tr_aux_pair (t k) (htpos k) c hc).2.symm

/-- `ε log(1/ε) ≥ 0` for a datum (`0 < g_s < L_T`). -/
theorem epsLog_nonneg (D : G2Datum) : 0 ≤ D.gs / D.LT * Real.log (D.LT / D.gs) := by
  have h1 : 0 < D.gs := D.gs_pos
  have h2 : D.gs < D.LT := D.gs_lt
  have h3 : 0 < D.LT := h1.trans h2
  have h4 : 1 < D.LT / D.gs := by rw [one_lt_div h1]; exact h2
  exact mul_nonneg (div_nonneg h1.le h3.le) (Real.log_nonneg h4.le)

end Approx
end EinsteinSmallDiameter
