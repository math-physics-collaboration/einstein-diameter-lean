import EinsteinSmallDiameter.Existence.BlowupReadingsK
import EinsteinSmallDiameter.Existence.BlowupFlatAuxD2

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

/-!
# Degree-`k` versions of `bfA_*` (helpers of `pair_limit_props`)

`bfD_reading_formNorm_K`, `bfD_sup_bound_K`, `bfD_limit_K`, `bfD_bound_K` are `bfA_reading_formNorm`,
`bfA_sup_bound`, `bfA_limit`, `bfA_bound` for `k`-forms with `FlatReadConvK`.
-/

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- Degree-`k` version of `bfA_reading_formNorm`. -/
theorem bfD_reading_formNorm_K (D : G2Datum) (Ψ : E7 → D.M) (p : E7) {s W : ℝ} (hs : 0 < s)
    {k : ℕ} (η : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hpos : IsPositive (s⁻¹ ^ 3 • chartReading Ψ D.φ p)) :
    formNorm (s⁻¹ ^ 3 • chartReading Ψ D.φ p) ((W * s⁻¹ ^ k) • chartReading Ψ η p) =
      |W| * formNorm (D.φ (Ψ p)) (η (Ψ p)) := by
  have hpos' : IsPositive (s⁻¹ ^ 3 • pullAlt (mfderiv 𝓘₇ 𝓘₇ Ψ p) (D.φ (Ψ p))) := hpos
  obtain ⟨e, he⟩ := bfA_equiv_of_pos _ _ _ hpos'
  have hc : ∀ {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k),
      chartReading Ψ u p = pullAlt (e : E7 →L[ℝ] E7) (u (Ψ p)) := by
    intro k u; rw [he]; rfl
  rw [hc, hc]
  have hz : IsPositive (pullAlt (e : E7 →L[ℝ] E7) (D.φ (Ψ p))) :=
    isPositive_pullAlt (D.positive (Ψ p)) e
  rw [bfA_formNorm_smul_right, bfA_formNorm_scale hz (inv_pos.2 hs)]
  have key : formNorm (pullAlt (e : E7 →L[ℝ] E7) (D.φ (Ψ p) : Alt 3))
      (pullAlt (e : E7 →L[ℝ] E7) (η (Ψ p) : Alt k)) = formNorm (D.φ (Ψ p)) (η (Ψ p)) :=
    bfA_formNorm_natural (D.positive (Ψ p)) e _
  erw [key]
  rw [inv_inv, abs_mul, abs_of_pos (by positivity : 0 < s⁻¹ ^ k)]
  have h1 : s⁻¹ ^ k * s ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs.ne', one_pow]
  linear_combination (|W| * formNorm (D.φ (Ψ p)) (η (Ψ p))) * h1

/-- Degree-`k` version of `bfA_sup_bound`. -/
theorem bfD_sup_bound_K {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hc₀ : 0 < c₀) (δ : ℝ) {k : ℕ} (η : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (h : A.weightedNorm 1 δ 0 η ≤ 1) (z : D.M) :
    formNorm (D.φ z) (η z) ≤ C₀ ^ ((k : ℝ) / 2) * D.w δ z := by
  have hC := A.C₀_pos hc₀ z
  have h1 := A.formNorm_le_chartReading hc₀ η z
  set f : E7 → Alt k := fun p => (D.ρ z)⁻¹ ^ k • chartReading (A.chart z) η p with hf
  have h2 := bfA_ofReal_norm_le_holder (α := α) hc₀ f
  have hw : 0 < D.w δ z := bfA_w_pos D δ z
  have h3 : ENNReal.ofReal ((D.w δ z)⁻¹ * D.ρ z ^ (0 : ℝ)) *
      holderENormOn 1 α (ball 0 c₀) f ≤ 1 :=
    le_trans (le_iSup (fun x => ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (0 : ℝ)) *
      holderENormOn 1 α (ball 0 c₀) (fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) η p)) z) h
  rw [Real.rpow_zero, mul_one] at h3
  have h4 : ENNReal.ofReal ((D.w δ z)⁻¹ * ‖f 0‖) ≤ 1 := by
    rw [ENNReal.ofReal_mul (inv_pos.2 hw).le]
    exact le_trans (mul_le_mul' le_rfl h2) h3
  have h5 : (D.w δ z)⁻¹ * ‖f 0‖ ≤ 1 := ENNReal.ofReal_le_one.1 h4
  have h6 : ‖f 0‖ ≤ D.w δ z := by
    rw [inv_mul_le_iff₀ hw] at h5; linarith
  calc formNorm (D.φ z) (η z) ≤ C₀ ^ ((k : ℝ) / 2) * ‖f 0‖ := h1
    _ ≤ C₀ ^ ((k : ℝ) / 2) * D.w δ z :=
      mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hC.le _)

/-- Degree-`k` version of `bfA_limit`. -/
theorem bfD_limit_K (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x)
    {k : ℕ} (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) {φs : ℕ → ℕ} (hφs : StrictMono φs) {L : Set E7}
    {u : E7 → Alt k} (hconv : FlatReadConvK S η φs L u)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) {p : E7} (hp : 0 < infDist p L) :
    Tendsto (fun n => ((D (i (φs n))).w δ (x (φs n)))⁻¹ *
      formNorm ((D (i (φs n))).φ (S.Ψ (φs n) p p)) (η (φs n) (S.Ψ (φs n) p p))) atTop
      (𝓝 (formNorm stdPhi (u p))) := by
  have hc := bfA_center H S hφs hdist hp
  have hpL : p ∈ Lᶜ := by
    intro hpm
    rw [Metric.infDist_zero_of_mem hpm] at hp
    exact lt_irrefl _ hp
  set g1 : ℕ → Alt 3 := fun n => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
    chartReading (S.Ψ (φs n) p) (D (i (φs n))).φ p with hg1def
  set g2 : ℕ → Alt k := fun n => rescReadK (D (i (φs n))) δ (x (φs n)) k (S.Ψ (φs n) p)
    (η (φs n)) p with hg2def
  have he := (S.he.comp hφs.tendsto_atTop).abs
  have hg1 : Tendsto g1 atTop (𝓝 stdPhi) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (by simpa using he)
    filter_upwards [hc] with n hn using hn.2.2.1
  have hg2 : Tendsto g2 atTop (𝓝 (u p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hc, hconv {p} isCompact_singleton (by simpa using hpL) (ε / 2)
      (half_pos hε)] with n hn hn2
    have := (hn2 p hn.1 p ⟨mem_ball_self (half_pos hn.2.1), Set.mem_singleton p⟩).1
    rw [dist_eq_norm]; linarith
  obtain ⟨δ', hδ', hposB⟩ := Assembly.exists_frame_bound
  have hpos : ∀ᶠ n in atTop, IsPositive (g1 n) := by
    filter_upwards [hg1.eventually (Metric.closedBall_mem_nhds stdPhi hδ')] with n hn
    have h1 : g1 n = stdPhi + (g1 n - stdPhi) := by abel
    rw [h1]
    refine (hposB _ ?_).1
    simpa [Metric.mem_closedBall, dist_eq_norm] using hn
  have hcont := (bfA_continuousOn_formNorm (k := k)) (stdPhi, u p, u p)
    Assembly.isPositive_stdPhi
  have hT : Tendsto (fun n => (g1 n, g2 n, g2 n)) atTop
      (𝓝[{q : Alt 3 × Alt k × Alt k | IsPositive q.1}] (stdPhi, u p, u p)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hg1.prodMk_nhds (hg2.prodMk_nhds hg2), hpos⟩
  have hlim := hcont.tendsto.comp hT
  refine hlim.congr' ?_
  filter_upwards [hc, hpos] with n hn hpn
  simp only [Function.comp]
  have hs := (D (i (φs n))).ρ_pos (x (φs n))
  have hW : 0 < ((D (i (φs n))).w δ (x (φs n)))⁻¹ := inv_pos.2 (bfA_w_pos _ _ _)
  have := bfD_reading_formNorm_K (D (i (φs n))) (S.Ψ (φs n) p) p
    (W := ((D (i (φs n))).w δ (x (φs n)))⁻¹) hs (k := k) (η (φs n)) hpn
  rw [abs_of_pos hW] at this
  exact this

/-- Degree-`k` version of `bfA_bound`. -/
theorem bfD_bound_K (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x)
    {k : ℕ} (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) {φs : ℕ → ℕ} (hφs : StrictMono φs) {L : Set E7}
    {u : E7 → Alt k} (hconv : FlatReadConvK S η φs L u)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) {p : E7} (hp : 0 < infDist p L) {θ : ℝ} (hθ : 0 < θ)
    (hb : ∀ n, (H.G.atlas (i (φs n))).weightedNorm 1 δ 0 (η (φs n)) ≤ 1)
    (hr : ∀ᶠ n in atTop, θ ≤ (D (i (φs n))).ρ (S.Ψ (φs n) p p) /
      (D (i (φs n))).ρ (x (φs n))) :
    formNorm stdPhi (u p) ≤ H.G.C₀ ^ ((k : ℝ) / 2) * θ ^ δ := by
  refine le_of_tendsto (bfD_limit_K H S η hφs hconv hdist hp) ?_
  filter_upwards [hr] with n hn
  have h1 := bfD_sup_bound_K (H.G.atlas (i (φs n))) H.G.c₀_pos δ (η (φs n)) (hb n)
    (S.Ψ (φs n) p p)
  have hC := ((H.G.atlas (i (φs n))).C₀_pos H.G.c₀_pos (x (φs n))).le
  have hW := inv_pos.2 (bfA_w_pos (D (i (φs n))) δ (x (φs n)))
  calc ((D (i (φs n))).w δ (x (φs n)))⁻¹ *
        formNorm ((D (i (φs n))).φ (S.Ψ (φs n) p p)) (η (φs n) (S.Ψ (φs n) p p))
      ≤ ((D (i (φs n))).w δ (x (φs n)))⁻¹ * (H.G.C₀ ^ ((k : ℝ) / 2) *
          (D (i (φs n))).w δ (S.Ψ (φs n) p p)) := mul_le_mul_of_nonneg_left h1 hW.le
    _ = H.G.C₀ ^ ((k : ℝ) / 2) * (((D (i (φs n))).w δ (x (φs n)))⁻¹ *
          (D (i (φs n))).w δ (S.Ψ (φs n) p p)) := by ring
    _ = H.G.C₀ ^ ((k : ℝ) / 2) * ((D (i (φs n))).ρ (S.Ψ (φs n) p p) /
          (D (i (φs n))).ρ (x (φs n))) ^ δ := by rw [bfA_w_ratio]
    _ ≤ H.G.C₀ ^ ((k : ℝ) / 2) * θ ^ δ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hθ hn H.hδ0.le)
          (Real.rpow_nonneg hC _)

/-- **Weight bound of a limit of degree-`k` readings** (the second half of `flat_limit_props`, for
any degree): `|u(p)| ≤ K (C₀^{k/2}) dist(p,L)^δ` when `‖η n‖_{C^{1,α}_δ} ≤ 1`. -/
theorem bfD_weight_bound (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : FlatSeq H i x) {k : ℕ} (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k)
    {φs : ℕ → ℕ} (hφs : StrictMono φs) {L : Set E7} {u : E7 → Alt k}
    (hb : ∀ n, (H.G.atlas (i (φs n))).weightedNorm 1 δ 0 (η (φs n)) ≤ 1)
    (hconv : FlatReadConvK S η φs L u)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) {p : E7} (hd : 0 < infDist p L) :
    formNorm stdPhi (u p) ≤ H.G.C₀ ^ ((k : ℝ) / 2) * (max 1 (S.Dm ^ (-δ)) / 2 ^ δ) *
      infDist p L ^ δ := by
  have he := S.he.comp hφs.tendsto_atTop
  have hC0 : 0 < H.G.C₀ := (H.G.atlas (i 0)).C₀_pos H.G.c₀_pos (x 0)
  set K0 := H.G.C₀ ^ ((k : ℝ) / 2) with hK0
  have hK0nn : 0 ≤ K0 := Real.rpow_nonneg hC0.le _
  set M : ℝ := max 1 (S.Dm ^ (-δ)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have h2δ : 0 < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos two_pos _
  have hdp := bfA_tendsto_at hdist p
  have hdδ : 0 < infDist p L ^ δ := Real.rpow_pos_of_pos hd _
  have hd34 : ∀ᶠ n in atTop, 3 * infDist p L / 4 < infDist p (S.m (φs n)).L :=
    hdp.eventually (lt_mem_nhds (by linarith))
  have hcen := bfA_center H S hφs hdist hd
  rcases S.capType with hcap | hcap
  · -- capped
    have hdle : infDist p L ≤ S.Dm := by
      refine le_of_tendsto' hdp (fun n => ?_)
      obtain ⟨dc, hdc⟩ := Option.isSome_iff_exists.1 (hcap (φs n))
      exact ((S.good (φs n)).2.1 dc (by simp [hdc])).2.1 p
    have hm : 0 < min (infDist p L) 1 := lt_min hd one_pos
    have hbd := bfD_bound_K H S η hφs hconv hdist hd (θ := min (infDist p L) 1 / 2)
      (by positivity) hb (by
        filter_upwards [hcen, hd34, he.eventually (gt_mem_nhds
          (by positivity : (0 : ℝ) < min (infDist p L) 1 / 4))] with n hn h34 hen
        obtain ⟨dc, hdc⟩ := Option.isSome_iff_exists.1 (hcap (φs n))
        have hdc1 : 1 ≤ dc := (S.m (φs n)).cap_ge dc (by simp [hdc])
        have hdI : (S.m (φs n)).dInf p =
            min (infDist p (S.m (φs n)).L) dc := by simp [FlatModel.dInf, hdc]
        have hlow : 3 / 4 * min (infDist p L) 1 ≤ (S.m (φs n)).dInf p := by
          rw [hdI]
          refine le_min ?_ ?_
          · nlinarith [min_le_left (infDist p L) 1]
          · nlinarith [min_le_right (infDist p L) 1]
        have hen' : S.e (φs n) < min (infDist p L) 1 / 4 := hen
        have := (abs_le.1 hn.2.2.2).1
        linarith)
    have hrpow : (min (infDist p L) 1 / 2) ^ δ =
        min (infDist p L) 1 ^ δ / 2 ^ δ := Real.div_rpow hm.le two_pos.le δ
    have hmδ : min (infDist p L) 1 ^ δ ≤ M * infDist p L ^ δ := by
      rcases le_total (infDist p L) 1 with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h, Real.one_rpow]
        rcases eq_or_lt_of_le h with h' | h'
        · rw [← h', Real.one_rpow]; nlinarith
        · have hDm : 0 < S.Dm := lt_of_lt_of_le hd hdle
          have h3 : S.Dm ^ δ ≤ infDist p L ^ δ :=
            Real.rpow_le_rpow_of_nonpos hd hdle H.hδ0.le
          have h4 : 1 ≤ S.Dm ^ (-δ) * infDist p L ^ δ := by
            rw [Real.rpow_neg hDm.le]
            have hpos : 0 < S.Dm ^ δ := Real.rpow_pos_of_pos hDm _
            rw [inv_mul_eq_div, le_div_iff₀ hpos]
            linarith
          have h5 : S.Dm ^ (-δ) * infDist p L ^ δ ≤ M * infDist p L ^ δ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hdδ.le
          linarith
    calc formNorm stdPhi (u p) ≤ K0 * (min (infDist p L) 1 / 2) ^ δ := hbd
      _ = K0 * (min (infDist p L) 1 ^ δ / 2 ^ δ) := by rw [hrpow]
      _ ≤ K0 * (M * infDist p L ^ δ / 2 ^ δ) := by
          gcongr
      _ = K0 * (M / 2 ^ δ) * infDist p L ^ δ := by ring
  · -- uncapped
    have hbd := bfD_bound_K H S η hφs hconv hdist hd (θ := infDist p L / 2)
      (by positivity) hb (by
        filter_upwards [hcen, hd34, he.eventually (gt_mem_nhds
          (by positivity : (0 : ℝ) < infDist p L / 4))] with n hn h34 hen
        have hdI : (S.m (φs n)).dInf p = infDist p (S.m (φs n)).L := by
          simp [FlatModel.dInf, hcap (φs n)]
        have hen' : S.e (φs n) < infDist p L / 4 := hen
        have := (abs_le.1 hn.2.2.2).1
        rw [hdI] at this
        linarith)
    have hrpow : (infDist p L / 2) ^ δ = infDist p L ^ δ / 2 ^ δ :=
      Real.div_rpow hd.le two_pos.le δ
    calc formNorm stdPhi (u p) ≤ K0 * (infDist p L / 2) ^ δ := hbd
      _ = K0 * (1 / 2 ^ δ) * infDist p L ^ δ := by rw [hrpow]; ring
      _ ≤ K0 * (M / 2 ^ δ) * infDist p L ^ δ := by
          gcongr

end Existence
end EinsteinSmallDiameter
