import EinsteinSmallDiameter.Approx.Verify
import EinsteinSmallDiameter.Approx.ReducedPartsAux
import EinsteinSmallDiameter.Approx.KernelParts

/-!
# Decomposition of `fam_reduced` (the matrix `𝖬`, the reduced-operator assumption, the approximate-kernel lemma)

`e_a := ∗_φPκ_a − τ₀Σ_b𝖬_{ab}κ_b`. Split:
* `reduced_pointwise` — an invertible `𝖬` (independent of the member) and the pointwise bound
  `|e_a(x)| ≤ C·rb(x)`, `rb = |τ₀|(ε log(1/ε) + g_s/ρ) + g_s⁻¹·1_{ρ ≤ 4R}`;
* `reduced_integral` — `∫ rb·w_δ dμ ≤ ε₃|τ₀|` with `ε₃ → 0`;
* `fam_reduced'` — same statement as `fam_reduced`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

/-- The pointwise bound function `rb(x) = |τ₀|(ε log(1/ε) + g_s/ρ(x)) + g_s⁻¹·1_{ρ(x) ≤ 4R}`. -/
noncomputable def redBound (D : G2Datum) (R : ℝ) (x : D.M) : ℝ :=
  |D.τ₀| * (D.gs / D.LT * Real.log (D.LT / D.gs) + D.gs / D.ρ x) +
    (if D.ρ x ≤ 4 * R then D.gs⁻¹ else 0)

theorem redBound_nonneg (D : G2Datum) (R : ℝ) (x : D.M) : 0 ≤ redBound D R x := by
  have h1 : 0 < D.gs := D.gs_pos
  have h2 : D.gs < D.LT := D.gs_lt
  have hρ : 0 < D.ρ x := by
    unfold G2Datum.ρ
    exact lt_min (lt_of_lt_of_le h1 (le_max_right _ _)) (h1.trans (h2.trans D.LT_lt))
  have hl : 0 ≤ Real.log (D.LT / D.gs) := Real.log_nonneg (by rw [le_div_iff₀ h1]; linarith)
  unfold redBound
  have : 0 ≤ (if D.ρ x ≤ 4 * R then D.gs⁻¹ else 0) := by split_ifs <;> positivity
  have : 0 ≤ D.gs / D.LT * Real.log (D.LT / D.gs) + D.gs / D.ρ x := by
    have := mul_nonneg (div_nonneg h1.le (h1.trans h2).le) hl
    positivity
  positivity

/-- **`reduced_integral` from the volume bound**. If `μ{ρ ≤ σL_b} ≤ Cσ²` for `σ ∈ (0,1]` (the conclusion
of `kernel_volume`, the volume lemma), then `∫ rb·w_δ dμ ≤ ε₃|τ₀|` with `ε₃ → 0` (`δ = −1/3`). Only this coarse bound
is needed (layer cake, `Existence.lintegral_rpow_le_of_meas_le` for `δ = −1/3, −4/3`; the indicator term is
`≲ g_s^{-1}(g_s/L_b)^{-1/3}(R/L_b)²`), with `ε₃ = ε log(1/ε)(1+C/5) + c t³(1+2C) + K t`, `t = L_T/L_b`, `c = 5/(2π)`,
`K = 16CR₁²c^{2/3}`. No dependence on the Atiyah–Hitchin package beyond `hvol`. -/
theorem reduced_integral_of_vol (hI : FamilyScales Is) (Sf : SolFamily Is)
    (hvol : ∃ C : ℝ, ∀ k, ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      Models.normVol (Sf.datum hI k) {z | (Sf.datum hI k).ρ z.ofWithMetric ≤ σ * (Sf.datum hI k).Lb} ≤
        ENNReal.ofReal (C * σ ^ 2)) :
    ∃ ε₃ : ℕ → ℝ, Tendsto ε₃ atTop (𝓝 0) ∧ ∀ k,
      ∫⁻ z, ENNReal.ofReal (redBound (Sf.datum hI k) (Is (k + Sf.N₀)).P.R z.ofWithMetric *
          (Sf.datum hI k).w δ₀ z.ofWithMetric) ∂Models.normVol (Sf.datum hI k) ≤
        ENNReal.ofReal (ε₃ k * |(Sf.datum hI k).τ₀|) := by
  obtain ⟨C₁, hC₁⟩ := hvol
  obtain ⟨R₁, hR₁, hR⟩ := hI.R_eq
  obtain ⟨N₁, hrel⟩ := famV_rel hI
  set c : ℝ := 5 / (2 * Real.pi) with hc
  have hc0 : 0 < c := by rw [hc]; have := Real.pi_pos; positivity
  have hP : ∀ k, (Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT =
      c * ((Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2) ^ 2 := fun k => (hrel _).2.2.2.1
  set t : ℕ → ℝ := fun k => (Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2 with ht
  have ht0 : Tendsto t atTop (𝓝 0) := famV_tendsto hI Sf.N₀
  set A : ℕ → ℝ := fun k => (Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT *
    Real.log ((Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.gs) with hA
  have hAt : Tendsto A atTop (𝓝 0) := by
    have hx : Tendsto (fun k => c * t k ^ 2) atTop (𝓝 0) := by
      simpa using (ht0.pow 2).const_mul c
    have hxl := (Real.continuous_mul_log.tendsto 0).comp hx
    simp only [zero_mul, Real.log_zero] at hxl
    have hneg := hxl.neg
    rw [neg_zero] at hneg
    refine hneg.congr (fun k => ?_)
    have hg := (Is (k + Sf.N₀)).P.gs_pos
    have hT := (Is (k + Sf.N₀)).P.LT_pos
    have e : c * t k ^ 2 = (Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT := (hP k).symm
    show -((c * t k ^ 2) * Real.log (c * t k ^ 2)) = A k
    simp only [hA]
    rw [e, show (Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.gs =
      ((Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT)⁻¹ from (inv_div _ _).symm, Real.log_inv]
    ring
  refine ⟨fun k => A k * (1 + C₁ / 5) + c * t k ^ 3 * (1 + 2 * C₁) +
    (16 * C₁ * R₁ ^ 2 * c ^ (2 / 3 : ℝ)) * t k, ?_, fun k => ?_⟩
  · have := ((hAt.mul_const (1 + C₁ / 5)).add (((ht0.pow 3).const_mul c).mul_const (1 + 2 * C₁))).add
      (ht0.const_mul (16 * C₁ * R₁ ^ 2 * c ^ (2 / 3 : ℝ)))
    simpa using this
  · set D := Sf.datum hI k with hD
    have : IsProbabilityMeasure (Models.normVol D) := Existence.normVol_isProbability D
    have hg : 0 < D.gs := D.gs_pos
    have hLb : 0 < D.Lb := hg.trans (D.gs_lt.trans D.LT_lt)
    have hRk : (Is (k + Sf.N₀)).P.R = R₁ * D.gs := hR _
    have hA0 : 0 ≤ D.gs / D.LT * Real.log (D.LT / D.gs) := by
      have h1 : 0 ≤ Real.log (D.LT / D.gs) := Real.log_nonneg (by
        rw [le_div_iff₀ hg]; linarith [D.gs_lt])
      exact mul_nonneg (div_nonneg hg.le (hg.trans D.gs_lt).le) h1
    have key := ReducedPartsAux.red_abs (Models.normVol D) (Existence.rho_measurable D)
      (L := D.Lb) (C₁ := C₁) (g := D.gs) (R := (Is (k + Sf.N₀)).P.R) (τ := |D.τ₀|)
      (A := D.gs / D.LT * Real.log (D.LT / D.gs)) hLb hg (by rw [hRk]; positivity)
      (abs_nonneg _) hA0 (fun z => D.ρ_pos _) (fun z => D.ρ_le_Lb _) (fun z => D.gs_le_ρ _)
      (fun s hs => hC₁ k s hs)
    refine (le_of_eq ?_).trans (key.trans (ENNReal.ofReal_le_ofReal ?_))
    · rfl
    · have hτ0 : 0 < |D.τ₀| := abs_pos.2 D.τ₀_ne
      have hrk := hrel (k + Sf.N₀)
      have e1 : |D.τ₀| * D.Lb = t k := hrk.2.2.2.2.2
      have e2 : D.gs / D.Lb = c * t k ^ 3 := by
        have h1 : D.gs / D.LT = c * t k ^ 2 := hrk.2.2.2.1
        have h2 : D.LT / D.Lb = t k := hrk.2.2.2.2.1
        calc D.gs / D.Lb = (D.gs / D.LT) * (D.LT / D.Lb) := by
              have := (hg.trans D.gs_lt).ne'
              field_simp
          _ = _ := by rw [h1, h2]; ring
      have := ReducedPartsAux.red_scalar (c := c) (C₁ := C₁) (R₁ := R₁)
        (A := D.gs / D.LT * Real.log (D.LT / D.gs)) hg hLb hrk.2.1 hc0 hτ0 e1 e2
      rw [hRk]
      exact this

/-- **Pointwise bound** `rb' = rb + g_s/ρ² + (g_s/L_T)/ρ`: the bound for `e_a` on `{r ≥ 2r_c}` is
`C(g_s/ϱ² + ε/ϱ + m̃ g_s/r + m̃ ε ln(1/ε))` (the approximate-kernel lemma, proof of (d)); `redBound` omits the first two terms (the monopole
field `|F − F₀| ~ g_s/r²` of the curvature lemma is not suppressed by `m̃`), so a pointwise bound by `redBound` is false for large `k`. -/
noncomputable def redBound' (D : G2Datum) (R : ℝ) (x : D.M) : ℝ :=
  redBound D R x + D.gs / D.ρ x ^ 2 + D.gs / D.LT / D.ρ x

theorem redBound'_nonneg (D : G2Datum) (R : ℝ) (x : D.M) : 0 ≤ redBound' D R x := by
  have h1 : 0 < D.gs := D.gs_pos
  have h2 : 0 < D.LT := h1.trans D.gs_lt
  have h3 : 0 < D.ρ x := D.ρ_pos x
  unfold redBound'
  have := redBound_nonneg D R x
  positivity

/-- `reduced_integral` for the bound `rb'`, from the volume bound. -/
theorem reduced_integral_of_vol' (hI : FamilyScales Is) (Sf : SolFamily Is)
    (hvol : ∃ C : ℝ, ∀ k, ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      Models.normVol (Sf.datum hI k) {z | (Sf.datum hI k).ρ z.ofWithMetric ≤ σ * (Sf.datum hI k).Lb} ≤
        ENNReal.ofReal (C * σ ^ 2)) :
    ∃ ε₃ : ℕ → ℝ, Tendsto ε₃ atTop (𝓝 0) ∧ ∀ k,
      ∫⁻ z, ENNReal.ofReal (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R z.ofWithMetric *
          (Sf.datum hI k).w δ₀ z.ofWithMetric) ∂Models.normVol (Sf.datum hI k) ≤
        ENNReal.ofReal (ε₃ k * |(Sf.datum hI k).τ₀|) := by
  obtain ⟨ε₁, hε₁, hint₁⟩ := reduced_integral_of_vol hI Sf hvol
  obtain ⟨C₁, hC₁⟩ := hvol
  obtain ⟨N₁, hrel⟩ := famV_rel hI
  set c : ℝ := 5 / (2 * Real.pi) with hc
  have hc0 : 0 < c := by rw [hc]; have := Real.pi_pos; positivity
  set t : ℕ → ℝ := fun k => (Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2 with ht
  have ht0 : Tendsto t atTop (𝓝 0) := famV_tendsto hI Sf.N₀
  have hts : Tendsto (fun k => t k ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.comp ht0
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at this
    exact this
  refine ⟨fun k => |ε₁ k| + (c ^ (1 / 2 : ℝ) * t k ^ (1 / 2 : ℝ) * (1 + 11 * C₁) +
      c * t k * (1 + 2 * C₁)), ?_, fun k => ?_⟩
  · have h2 := ((hts.const_mul (c ^ (1 / 2 : ℝ))).mul_const (1 + 11 * C₁)).add
      ((ht0.const_mul c).mul_const (1 + 2 * C₁))
    simpa using hε₁.abs.add h2
  · set D := Sf.datum hI k with hD
    have : IsProbabilityMeasure (Models.normVol D) := Existence.normVol_isProbability D
    have hg : 0 < D.gs := D.gs_pos
    have hLb : 0 < D.Lb := hg.trans (D.gs_lt.trans D.LT_lt)
    have hLT : 0 < D.LT := hg.trans D.gs_lt
    have hmeasρ := Existence.rho_measurable D
    have key2 := ReducedPartsAux.red_abs2 (Models.normVol D) hmeasρ
      (L := D.Lb) (C₁ := C₁) (g := D.gs) (e := D.gs / D.LT) hLb hg (by positivity)
      (fun z => D.ρ_pos _) (fun z => D.ρ_le_Lb _) (fun z => D.gs_le_ρ _)
      (fun s hs => hC₁ k s hs)
    have hτ0 : 0 < |D.τ₀| := abs_pos.2 D.τ₀_ne
    have hrk := hrel (k + Sf.N₀)
    have e1 : |D.τ₀| * D.Lb = t k := hrk.2.2.2.2.2
    have e3 : D.gs / D.LT = c * t k ^ 2 := hrk.2.2.2.1
    have e2 : D.gs / D.Lb = c * t k ^ 3 := by
      have h2 : D.LT / D.Lb = t k := hrk.2.2.2.2.1
      calc D.gs / D.Lb = (D.gs / D.LT) * (D.LT / D.Lb) := by
            have := hLT.ne'
            field_simp
        _ = _ := by rw [e3, h2]; ring
    have hs := ReducedPartsAux.red_scalar2 (C₁ := C₁) hg hLb hrk.2.1 hc0 e1 e2 e3
    have hmeas2 : Measurable fun z : TauCeti.WithMetric (Assembly.formMetric D) =>
        ENNReal.ofReal ((D.gs / D.ρ z.ofWithMetric ^ 2 + D.gs / D.LT / D.ρ z.ofWithMetric) *
          (D.ρ z.ofWithMetric / D.Lb) ^ (-1 / 3 : ℝ)) :=
      (((measurable_const.div (hmeasρ.pow_const 2)).add (measurable_const.div hmeasρ)).mul
        ((hmeasρ.div_const _).pow_const _)).ennreal_ofReal
    calc _ ≤ ∫⁻ z, (ENNReal.ofReal (redBound D (Is (k + Sf.N₀)).P.R z.ofWithMetric *
          D.w δ₀ z.ofWithMetric) +
        ENNReal.ofReal ((D.gs / D.ρ z.ofWithMetric ^ 2 + D.gs / D.LT / D.ρ z.ofWithMetric) *
          (D.ρ z.ofWithMetric / D.Lb) ^ (-1 / 3 : ℝ))) ∂Models.normVol D := by
          refine lintegral_mono fun z => ?_
          refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
          congr 1
          unfold redBound' G2Datum.w δ₀
          ring
      _ = _ := lintegral_add_right _ hmeas2
      _ ≤ ENNReal.ofReal (|ε₁ k| * |D.τ₀|) + ENNReal.ofReal
          ((c ^ (1 / 2 : ℝ) * t k ^ (1 / 2 : ℝ) * (1 + 11 * C₁) + c * t k * (1 + 2 * C₁)) * |D.τ₀|) :=
          add_le_add ((hint₁ k).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))) (key2.trans (ENNReal.ofReal_le_ofReal hs))
      _ ≤ _ := by
          have ha : 0 ≤ |ε₁ k| * |D.τ₀| := by positivity
          have hb : 0 ≤ (c ^ (1 / 2 : ℝ) * t k ^ (1 / 2 : ℝ) * (1 + 11 * C₁) + c * t k * (1 + 2 * C₁)) *
              |D.τ₀| := by
            have : 0 ≤ t k := hrk.2.1.le
            have : 0 ≤ C₁ := by
              have h := hC₁ k 1 ⟨one_pos, le_rfl⟩
              have hu : {z : TauCeti.WithMetric (Assembly.formMetric D) |
                  D.ρ z.ofWithMetric ≤ 1 * D.Lb} = Set.univ := by
                ext z; simp [D.ρ_le_Lb]
              rw [hu, measure_univ, ENNReal.one_le_ofReal] at h
              linarith
            positivity
          rw [← ENNReal.ofReal_add ha hb]
          exact le_of_eq (by congr 1; ring)

end Approx
end EinsteinSmallDiameter
