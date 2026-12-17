import EinsteinSmallDiameter.Existence.BlowupCoreSplit3
import EinsteinSmallDiameter.Existence.BlowupPairSteps

/-!
# Helpers of `BlowupPairCore.lean` (2): decay and non-vanishing of the core limit pair

Degree-`k` versions of `bcs3b_formNorm_limit`, `bcs3d_nat`, `bcs3d_limit_decay` (decay), and the
point sequence of `bcs3d_limit_nonzero` (`cpcA_*`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction ContinuousAlternatingMap
local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- Degree-`k` version of `bcs3b_formNorm_limit`. -/
theorem cpcA_formNorm_limit {Dn : ℕ → G2Datum} (δ : ℝ) (xn : ∀ n, (Dn n).M)
    (Φ : ∀ n, E7 → (Dn n).M) (pn : ℕ → E7) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (Dn n).M ℝ k)
    {P : Alt 3} {v : Alt k} (hP : IsPositive P)
    (h1 : Tendsto (fun n => ((Dn n).ρ (xn n))⁻¹ ^ 3 • chartReading (Φ n) (Dn n).φ (pn n)) atTop
      (𝓝 P))
    (h2 : Tendsto (fun n => rescReadK (Dn n) δ (xn n) k (Φ n) (η n) (pn n)) atTop (𝓝 v)) :
    Tendsto (fun n => ((Dn n).w δ (xn n))⁻¹ * formNorm ((Dn n).φ (Φ n (pn n))) (η n (Φ n (pn n))))
      atTop (𝓝 (formNorm P v)) := by
  set g1 : ℕ → Alt 3 := fun n => ((Dn n).ρ (xn n))⁻¹ ^ 3 •
    chartReading (Φ n) (Dn n).φ (pn n) with hg1def
  set g2 : ℕ → Alt k := fun n => rescReadK (Dn n) δ (xn n) k (Φ n) (η n) (pn n) with hg2def
  have hpos : ∀ᶠ n in atTop, IsPositive (g1 n) :=
    h1.eventually (isOpen_setOf_isPositive.mem_nhds hP)
  have hcont := (bfA_continuousOn_formNorm (k := k)) (P, v, v) hP
  have hT : Tendsto (fun n => (g1 n, g2 n, g2 n)) atTop
      (𝓝[{q : Alt 3 × Alt k × Alt k | IsPositive q.1}] (P, v, v)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨h1.prodMk_nhds (h2.prodMk_nhds h2), hpos⟩
  have hlim := hcont.tendsto.comp hT
  refine hlim.congr' ?_
  filter_upwards [hpos] with n hpn
  simp only [Function.comp]
  have hs := (Dn n).ρ_pos (xn n)
  have hW : 0 < ((Dn n).w δ (xn n))⁻¹ := inv_pos.2 (bfA_w_pos _ _ _)
  have := bfD_reading_formNorm_K (Dn n) (Φ n) (pn n)
    (W := ((Dn n).w δ (xn n))⁻¹) hs (k := k) (η n) hpn
  rw [abs_of_pos hW] at this
  exact this

/-- Degree-`k` version of `bcs3d_nat`. -/
theorem cpcA_nat (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x)
    {κ : ℝ} (hκ : κ ≠ 0) (q : E3 × H.Yc.ah.Y) {k : ℕ}
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ k} :
    formNorm (chartReading (coreChart H.models.chartY q.1 q.2) (phiNκ H.Yc κ) 0)
        (chartReading (coreChart H.models.chartY q.1 q.2) ζ 0) = formNorm (phiNκ H.Yc κ q) (ζ q) := by
  obtain ⟨hc0, hinv⟩ := bcs1_coreChart_zero S q.1 q.2
  obtain ⟨e, he⟩ := hinv
  let e' : E7 ≃L[ℝ] E7 := e
  have he' : (e' : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ (coreChart H.models.chartY q.1 q.2) 0 := he
  have hc0' : coreChart H.models.chartY q.1 q.2 0 = q := hc0
  have h1 : chartReading (coreChart H.models.chartY q.1 q.2) (phiNκ H.Yc κ) 0 =
      pullAlt (e' : E7 →L[ℝ] E7) (phiNκ H.Yc κ q) := by
    show _ = _; unfold chartReading; rw [he', hc0']; rfl
  have h2 : ∀ {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ k),
      chartReading (coreChart H.models.chartY q.1 q.2) om 0 = pullAlt (e' : E7 →L[ℝ] E7) (om q) := by
    intro k om; unfold chartReading; rw [he', hc0']; rfl
  rw [h2 ζ, h1]
  exact bfA_formNorm_natural (bcs3a_positive H.Yc hκ q) e' _

/-- Decay of the core limit in degree `k` (`bcs3d_limit_decay`). -/
theorem cpcA_limit_decay (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (hηb : ∀ n,
      (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} (hκl : S.t ≤ κl) {yl : H.Yc.ah.Y}
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ k}
    (hconv : CoreReadConvK S η φs ζ κl yl) (q : E3 × H.Yc.ah.Y) :
    formNorm (phiNκ H.Yc κl q) (ζ q) ≤
      H.G.C₀ ^ ((k : ℝ) / 2) * (κl * max (H.Yc.ah.r q.2) 1) ^ δ := by
  obtain ⟨hκ, -, hconv'⟩ := hconv
  have hκpos : 0 < κl := lt_of_lt_of_le S.ht.1 hκl
  obtain ⟨hc0, hinv⟩ := bcs1_coreChart_zero S q.1 q.2
  obtain ⟨hy0, -⟩ := bcs1_chartY_inv S q.2
  set c := coreChart H.models.chartY q.1 q.2 with hc
  set Φ : ∀ n, E7 → (D (i (φs n))).M := fun n p =>
    S.Ψ (φs n) (q.1 + tProj p) (H.models.chartY q.2 (wProj p)) with hΦ
  have hbg := bcs3c_bg_conv H hi S hφs hκ q.1 q.2
  have hP : IsPositive (chartReading c (phiNκ H.Yc κl) 0) := bcs3a_reading_pos H.Yc hκpos.ne' hinv
  have h1 : Tendsto (fun n => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
      chartReading (Φ n) (D (i (φs n))).φ 0) atTop (𝓝 (chartReading c (phiNκ H.Yc κl) 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hbg (ε / 2) (half_pos hε)] with n hn
    have := (hn 0 (mem_ball_self (by norm_num))).1
    rw [dist_eq_norm]; linarith
  have h2 : Tendsto (fun n => rescReadK (D (i (φs n))) δ (x (φs n)) k (Φ n) (η (φs n)) 0) atTop
      (𝓝 (chartReading c ζ 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hconv' q.1 q.2 (ε / 2) (half_pos hε)] with n hn
    have := (hn 0 (by simp)).1
    rw [dist_eq_norm]; linarith
  have hlim := cpcA_formNorm_limit δ (fun n => x (φs n)) Φ (fun _ => 0) (fun n => η (φs n)) hP h1 h2
  rw [cpcA_nat H S hκpos.ne' q] at hlim
  have hθ : 0 < κl * max (H.Yc.ah.r q.2) 1 :=
    mul_pos hκpos (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hratio : Tendsto (fun n => (D (i (φs n))).ρ (Φ n 0) / (D (i (φs n))).ρ (x (φs n))) atTop
      (𝓝 (κl * max (H.Yc.ah.r q.2) 1)) := by
    have hd : Tendsto (fun n => (D (i (φs n))).ρ (Φ n 0) / (D (i (φs n))).ρ (x (φs n)) -
        (S.m (φs n)).κ * max (H.Yc.ah.r q.2) 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (H.models.hε.comp (hi.comp hφs.tendsto_atTop))
      filter_upwards [hφs.tendsto_atTop.eventually (bcs1_eventually_inside H hi S q.1 q.2)] with n hn
      obtain ⟨ht₀, hy, -⟩ := hn
      have hY : (S.m (φs n)).chartY = H.models.chartY := S.hY (φs n)
      obtain ⟨-, -, h3⟩ := S.charts (φs n)
      obtain ⟨-, -, hρ⟩ := h3 q.1 ht₀ q.2 hy
      have := hρ 0 (mem_ball_self (by norm_num))
      rw [hY] at this
      have e0 : H.models.chartY q.2 (wProj 0) = q.2 := by rw [_root_.map_zero]; exact hy0
      have e1 : max (H.Yc.ah.r (H.models.chartY q.2 (wProj 0))) 1 = max (H.Yc.ah.r q.2) 1 := by
        rw [e0]
      rw [e1] at this
      rw [Real.norm_eq_abs]
      exact this
    have h3 : Tendsto (fun n => (S.m (φs n)).κ * max (H.Yc.ah.r q.2) 1) atTop
        (𝓝 (κl * max (H.Yc.ah.r q.2) 1)) := hκ.mul_const _
    have := hd.add h3
    simpa using this
  refine le_of_tendsto_of_tendsto hlim
    (tendsto_const_nhds.mul ((Real.continuousAt_rpow_const _ _ (Or.inl hθ.ne')).tendsto.comp hratio))
    (Eventually.of_forall fun n => ?_)
  have h1 := bfD_sup_bound_K (H.G.atlas (i (φs n))) H.G.c₀_pos δ (η (φs n)) (hηb (φs n))
    (Φ n 0)
  have hC := ((H.G.atlas (i (φs n))).C₀_pos H.G.c₀_pos (x (φs n))).le
  have hW := inv_pos.2 (bfA_w_pos (D (i (φs n))) δ (x (φs n)))
  calc ((D (i (φs n))).w δ (x (φs n)))⁻¹ *
        formNorm ((D (i (φs n))).φ (Φ n 0)) (η (φs n) (Φ n 0))
      ≤ ((D (i (φs n))).w δ (x (φs n)))⁻¹ * (H.G.C₀ ^ ((k : ℝ) / 2) *
          (D (i (φs n))).w δ (Φ n 0)) := mul_le_mul_of_nonneg_left h1 hW.le
    _ = H.G.C₀ ^ ((k : ℝ) / 2) * (((D (i (φs n))).w δ (x (φs n)))⁻¹ *
          (D (i (φs n))).w δ (Φ n 0)) := by ring
    _ = H.G.C₀ ^ ((k : ℝ) / 2) * ((D (i (φs n))).ρ (Φ n 0) /
          (D (i (φs n))).ρ (x (φs n))) ^ δ := by rw [bfA_w_ratio]

/-- The moving points `p_n → 0` of the fixed chart `c_{(0,yl)}` with `c(p_n) = (0, y₀ n)`, hence
`Ψ_n(c(p_n)) = x_n` (the point sequence of `bcs3d_limit_nonzero`, independent of the form). -/
theorem cpcA_seq (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x)
    {φs : ℕ → ℕ} {yl : H.Yc.ah.Y} (hy0 : Tendsto (fun n => S.y₀ (φs n)) atTop (𝓝 yl)) :
    ∃ pn : ℕ → E7, Tendsto pn atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      S.Ψ (φs n) (0 + tProj (pn n)) (H.models.chartY yl (wProj (pn n))) = x (φs n) := by
  obtain ⟨r₀, hr₀, hopen⟩ := bcs1_centred_open S ((0 : E3), yl)
  have hP : ∀ r > 0, ∀ᶠ n in atTop, ∃ p ∈ ball (0 : E7) r,
      coreChart H.models.chartY 0 yl p = (0, S.y₀ (φs n)) := by
    intro r hr
    have hV := hopen (min r r₀) ⟨lt_min hr hr₀, min_le_right _ _⟩
    have ht : Tendsto (fun n => ((0 : E3), S.y₀ (φs n))) atTop (𝓝 ((0 : E3), yl)) :=
      tendsto_const_nhds.prodMk_nhds hy0
    filter_upwards [ht.eventually hV] with n hn
    obtain ⟨p, hp, hcp, -⟩ := hn
    exact ⟨p, ball_subset_ball (min_le_left _ _) hp, hcp⟩
  obtain ⟨pn, hpn0, hpnP⟩ := bcs3e_seq hP
  refine ⟨pn, hpn0, ?_⟩
  filter_upwards [hpnP] with n hn
  have h1 : (0 : E3) + tProj (pn n) = 0 := congrArg Prod.fst hn
  have h2 : H.models.chartY yl (wProj (pn n)) = S.y₀ (φs n) := congrArg Prod.snd hn
  rw [h1, h2]
  exact (S.charts (φs n)).1

/-- Limit of the weighted pointwise norm along the moving points of `cpcA_seq`, degree `k`:
tends to `|c^*ζ(0)|_{c^*phiNκ(0)}`. -/
theorem cpcA_limit_at (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} (hκl : S.t ≤ κl) {yl : H.Yc.ah.Y}
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ k} (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ)
    (hconv : CoreReadConvK S η φs ζ κl yl) {pn : ℕ → E7} (hpn0 : Tendsto pn atTop (𝓝 0)) :
    Tendsto (fun n => ((D (i (φs n))).w δ (x (φs n)))⁻¹ *
      formNorm ((D (i (φs n))).φ (S.Ψ (φs n) (0 + tProj (pn n)) (H.models.chartY yl (wProj (pn n)))))
        (η (φs n) (S.Ψ (φs n) (0 + tProj (pn n)) (H.models.chartY yl (wProj (pn n)))))) atTop
      (𝓝 (formNorm (chartReading (coreChart H.models.chartY 0 yl) (phiNκ H.Yc κl) 0)
        (chartReading (coreChart H.models.chartY 0 yl) ζ 0))) := by
  obtain ⟨hκ, hy0, hconv'⟩ := hconv
  have hκpos : 0 < κl := lt_of_lt_of_le S.ht.1 hκl
  obtain ⟨hc0, hinv⟩ := bcs1_coreChart_zero S 0 yl
  have hcs := bcs1_coreChart_smooth S 0 yl
  set c := coreChart H.models.chartY 0 yl with hc
  set Φ : ∀ n, E7 → (D (i (φs n))).M := fun n p =>
    S.Ψ (φs n) (0 + tProj p) (H.models.chartY yl (wProj p)) with hΦ
  have hGc : Continuous (chartReading c (phiNκ H.Yc κl)) :=
    (contDiff_chartReading c hcs _ ((bcs3a_smooth H.Yc κl).of_le (by simp))).continuous
  have hZc : Continuous (chartReading c ζ) := (contDiff_chartReading c hcs _ hζ).continuous
  have hbg := bcs3c_bg_conv H hi S hφs hκ 0 yl
  have hP0 : IsPositive (chartReading c (phiNκ H.Yc κl) 0) :=
    bcs3a_reading_pos H.Yc hκpos.ne' hinv
  have hGt : Tendsto (fun n => chartReading c (phiNκ H.Yc κl) (pn n)) atTop
      (𝓝 (chartReading c (phiNκ H.Yc κl) 0)) := (hGc.tendsto 0).comp hpn0
  have hZt : Tendsto (fun n => chartReading c ζ (pn n)) atTop (𝓝 (chartReading c ζ 0)) :=
    (hZc.tendsto 0).comp hpn0
  have hball : ∀ᶠ n in atTop, pn n ∈ ball (0 : E7) (1 / 4) :=
    hpn0.eventually (ball_mem_nhds (0 : E7) (by norm_num : (0 : ℝ) < 1 / 4))
  have hcl : ∀ᶠ n in atTop, pn n ∈ closedBall (0 : E7) (1 / 8) :=
    hpn0.eventually (closedBall_mem_nhds (0 : E7) (by norm_num : (0 : ℝ) < 1 / 8))
  have h1 : Tendsto (fun n => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
      chartReading (Φ n) (D (i (φs n))).φ (pn n)) atTop (𝓝 (chartReading c (phiNκ H.Yc κl) 0)) := by
    have hd : Tendsto (fun n => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
        chartReading (Φ n) (D (i (φs n))).φ (pn n) - chartReading c (phiNκ H.Yc κl) (pn n)) atTop
        (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hbg (ε / 2) (half_pos hε), hball] with n hn hb
      have := (hn _ hb).1
      rw [dist_zero_right, norm_norm]
      linarith
    simpa using hd.add hGt
  have h2 : Tendsto (fun n => rescReadK (D (i (φs n))) δ (x (φs n)) k (Φ n) (η (φs n)) (pn n))
      atTop (𝓝 (chartReading c ζ 0)) := by
    have hd : Tendsto (fun n => rescReadK (D (i (φs n))) δ (x (φs n)) k (Φ n) (η (φs n)) (pn n) -
        chartReading c ζ (pn n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hconv' 0 yl (ε / 2) (half_pos hε), hcl] with n hn hb
      have := (hn _ hb).1
      rw [dist_zero_right, norm_norm]
      linarith
    simpa using hd.add hZt
  exact cpcA_formNorm_limit δ (fun n => x (φs n)) Φ pn (fun n => η (φs n)) hP0 h1 h2

/-- `formNorm P 0 = 0` in every degree. -/
theorem cpcA_formNorm_zero {k : ℕ} (P : Alt 3) : formNorm P (0 : Alt k) = 0 := by
  unfold formNorm
  have : pullAlt (((frame P).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (0 : Alt k) = 0 := by
    ext v; rfl
  rw [this, norm_zero]

end Existence
end EinsteinSmallDiameter
