import EinsteinSmallDiameter.Approx.ChartNormCore
import EinsteinSmallDiameter.Approx.AtlasParts
import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.Approx.AtlasPartsAux3
import EinsteinSmallDiameter.Approx.AtlasPartsAux4
import EinsteinSmallDiameter.Approx.BulkTorsionTheta

/-!
# `ChartNormMain`: the chart norm of the bulk torsion (`bt_chart_norm`)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology InnerProductSpace
open Filter Metric

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Construction Existence Nil Curv BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- for large `N` the potentials are close to `1` on `r ≥ L_T/64` -/
theorem cn_cvec_near (hI : FamilyScales Is) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ y : H,
      (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ‖cvec (Is N).P y - 1‖ < δ := by
  obtain ⟨Ce, hCe0, he⟩ := cn_cF_dbound hI
  obtain ⟨Ne', hεs⟩ := bt_eps_small hI (δ / (Ce + 1)) (by positivity)
  refine ⟨Ne', fun N hN y hy ↦ ?_⟩
  obtain ⟨hε0, hε3, hεδ⟩ := hεs N hN
  rw [pi_norm_lt_iff hδ]
  intro F
  have h1 := he N F y [] (by simp) hy
  simp only [efdIter, List.length_nil, pow_zero, mul_one] at h1
  have hlog : 0 ≤ Real.log (1 / Scales.ε (Is N).P) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε0]; linarith
  have hprod : 0 ≤ Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) := mul_nonneg hε0.le hlog
  have h3 : Ce * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) < δ := by
    have h4 : Ce * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) ≤ Ce * (δ / (Ce + 1)) :=
      mul_le_mul_of_nonneg_left hεδ hCe0
    have h5 : Ce * (δ / (Ce + 1)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    exact h4.trans_lt h5
  simpa [cvec] using h1.trans_lt h3

theorem cn_index_large (N₀ : ℝ) (Nf : ℕ) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → N₀ ≤ ((k + Nf : ℕ) : ℝ) := by
  refine ⟨⌈N₀⌉₊, fun k hk ↦ ?_⟩
  have h1 := Nat.le_ceil N₀
  have h2 : (⌈N₀⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  linarith [(Nat.cast_nonneg Nf : (0 : ℝ) ≤ Nf)]

theorem cn_mt_Lb (P : Params) : Scales.mt P * Scales.Lb P ≤ 1 / 2 := by
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  have hLT := P.LT_pos
  have hLb : Scales.Lb P ^ 2 = P.L2 * P.L3 := by
    unfold Scales.Lb; exact Real.sq_sqrt (by positivity)
  have hLbpos : 0 < Scales.Lb P := by unfold Scales.Lb; exact Real.sqrt_pos.2 (by positivity)
  have hge := lb_ge_LT P
  have e : Scales.mt P * Scales.Lb P = P.LT / (2 * Scales.Lb P) := by
    unfold Scales.mt
    have hLb' : P.L2 * P.L3 = Scales.Lb P ^ 2 := hLb.symm
    rw [show 2 * P.L2 * P.L3 = 2 * (P.L2 * P.L3) by ring, hLb']
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  linarith

theorem cn_eps_le_log {e : ℝ} (h0 : 0 < e) (h3 : e ≤ 1 / 3) : e ≤ e * Real.log (1 / e) := by
  have h1 : 1 < Real.log (1 / e) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have := Real.exp_one_lt_d9
    have h4 : 3 ≤ 1 / e := by rw [le_div_iff₀ h0]; linarith
    linarith
  nlinarith

theorem cn_inv_bound {ρ ϱ : ℝ} (hρ : 0 < ρ) (h : ρ / 2 ≤ ϱ) : ϱ⁻¹ ≤ 2 / ρ ∧ ϱ⁻¹ ^ 2 ≤ 4 / ρ ^ 2 := by
  have h0 : 0 < ρ / 2 := by positivity
  have h1 : ϱ⁻¹ ≤ (ρ / 2)⁻¹ := inv_anti₀ h0 h
  have e : (ρ / 2)⁻¹ = 2 / ρ := by field_simp
  rw [e] at h1
  refine ⟨h1, ?_⟩
  calc ϱ⁻¹ ^ 2 ≤ (2 / ρ) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (h0.le.trans h)) h1 2
    _ = 4 / ρ ^ 2 := by field_simp; norm_num

/-- the bulk chart `Φ` is a local diffeomorphism on the chart ball (copy of `ShellBoundsAux2.sba_inv`) -/
theorem cn_inv (hI : FamilyScales Is) (Sf : SolFamily Is)
    (G : HGeometry (Sf.datum hI) α₀) (k : ℕ) (x : (Sf.datum hI k).M)
    (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D) (hΦ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ)
    (hch : (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ) :
    ∀ p ∈ Metric.ball (0 : E7) G.c₀, (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p).IsInvertible := by
  have hf0 : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (Sf.bulkMapD hI k) := bulkMap_smooth _
  have hld : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (Sf.bulkMapD hI k) := bulkMap_localDiffeo _
  intro p hp
  have h1 := (G.atlas k).isInvertible x p hp
  have h2 := hld.isInvertible_mfderiv (by simp) (Φ p)
  have h3 : (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (Sf.bulkMapD hI k) (Φ p) : E7 →L[ℝ] E7).comp
      (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p) = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) ((G.atlas k).chart x) p := by
    rw [hch]
    exact (mfderiv_comp p ((hf0.mdifferentiable (by simp)) _) ((hΦ.mdifferentiable (by simp)) _)).symm
  exact apa_inv_of_comp h3 h2 h1


set_option maxHeartbeats 1600000 in
theorem cn_chart_norm_main (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (G : HGeometry (Sf.datum hI) α₀) (A₀ : ℝ) :
    ∃ (K : ℝ) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k → ∀ (x : (Sf.datum hI k).M)
      (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D), ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, (Is (k + Sf.N₀)).P.LT / 64 ≤
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p))) →
      holderENormOn 3 0 (Metric.ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) ≤
          ENNReal.ofReal A₀ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) v‖ ^ 2) →
      ∀ (t : H → Alt 4) (B : ℝ), 0 ≤ B →
      ContDiffOn ℝ ∞ (t ∘ toE6.symm)
        {z | 0 < rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (toE6.symm z) ∧
          IsPositive (stdForm (cvec (Is (k + Sf.N₀)).P (toE6.symm z)))} →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, ∀ l : List (Fin 6), l.length ≤ 2 →
        ‖efdIter (Is (k + Sf.N₀)).P l t (bulkProj (Is (k + Sf.N₀)).D (Φ p))‖ ≤
          B * (varrho (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D (Φ p)))⁻¹ ^ l.length) →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, IsFrameForm (Is (k + Sf.N₀)) t (Φ p)) →
      holderENormOn 1 α₀ (Metric.ball 0 G.c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is (k + Sf.N₀)).P) (phiAdd (Is (k + Sf.N₀)))) p) ≤
        ENNReal.ofReal (K * B) := by
  obtain ⟨δ₁, K₁, hδ₁, -, -, hK₁⟩ := bt_aStd_bound
  set δ : ℝ := δ₁ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hpos : ∀ c ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ, IsPositive (stdForm c) := fun c hc =>
    (hK₁ c (by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hc) (by rw [hδdef]; linarith))).1
  obtain ⟨Cc, hCc0, hCc⟩ := cn_c6_jets hI
  obtain ⟨CF, NF, hCF0, hCF⟩ := cn_FF_jets hI hF
  obtain ⟨Cd, hCd0, hCd⟩ := cn_dstd_norm
  obtain ⟨Ne, hε⟩ := bt_eps_small hI (1 / 64) (by norm_num)
  obtain ⟨Nc, hNc⟩ := cn_cvec_near hI hδ
  have hA₁ : 0 < max A₀ 1 := lt_max_of_lt_right one_pos
  obtain ⟨K, hK0, hcore⟩ := cn_core hδ hpos (max A₀ 1) (4 * Cc) (6 * CF) Cd 4 hA₁
    (by positivity) (by positivity) hCd0 (by norm_num)
  obtain ⟨k₀, hk₀⟩ := cn_index_large (max (max NF Ne) Nc) Sf.N₀
  refine ⟨10 * K, k₀, fun k hk x Φ hΦ hch hreg hψ hψlow t B hB ht htB hframe => ?_⟩
  have hN := hk₀ k hk
  have hNF : NF ≤ ((k + Sf.N₀ : ℕ) : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNe : Ne ≤ ((k + Sf.N₀ : ℕ) : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNc' : Nc ≤ ((k + Sf.N₀ : ℕ) : ℝ) := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hεδ⟩ := hε (k + Sf.N₀) hNe
  have hρpos : 0 < (Sf.datum hI k).ρ x := (Sf.datum hI k).ρ_pos x
  set ρ := (Sf.datum hI k).ρ x with hρdef
  set P := (Is (k + Sf.N₀)).P with hPdef
  set U := Metric.ball (0 : E7) G.c₀ with hUdef
  have hU : IsOpen U := Metric.isOpen_ball
  have hc0 : 0 ∈ U := Metric.mem_ball_self G.c₀_pos
  have hE1 : Scales.ε P * Real.log (1 / Scales.ε P) ≤ 1 := hεδ.trans (by norm_num)
  have hε64 : Scales.ε P ≤ 1 / 64 := (cn_eps_le_log hε0 hε3).trans hεδ
  have hgs64 : P.gs ≤ P.LT / 64 := by
    have hLT := P.LT_pos
    unfold Scales.ε at hε64
    rw [div_le_iff₀ hLT] at hε64
    linarith
  have h23 := hI.L2_eq_L3 (k + Sf.N₀)
  have hLT := P.LT_pos
  have hrpos : ∀ q ∈ U, 0 < rmin P.L2 P.L3 P.LT (bulkProj (Is (k + Sf.N₀)).D (Φ q)) := fun q hq =>
    lt_of_lt_of_le (show 0 < P.LT / 64 by positivity) (hreg q hq)
  have hcomp : ∀ q ∈ U, ρ / 2 ≤ varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)) ∧
      varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)) ≤ 2 * ρ := by
    intro q hq
    have hcmp := (G.atlas k).rho_compare x q hq
    have hch2 : (G.atlas k).chart x q = Sf.bulkMapD hI k (Φ q) := congrFun hch q
    rw [hch2] at hcmp
    have hrad : (Sf.datum hI k).r (Sf.bulkMapD hI k (Φ q)) =
        rmin P.L2 P.L3 P.LT (bulkProj (Is (k + Sf.N₀)).D (Φ q)) := bulkMap_radius (Is (k + Sf.N₀)) (Φ q)
    have hvar : (Sf.datum hI k).ρ (Sf.bulkMapD hI k (Φ q)) = varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)) := by
      show min (max ((Sf.datum hI k).r (Sf.bulkMapD hI k (Φ q))) (Sf.datum hI k).gs) (Sf.datum hI k).Lb = _
      rw [hrad]
      have hgsd : (Sf.datum hI k).gs = P.gs := rfl
      have hmax : max (rmin P.L2 P.L3 P.LT (bulkProj (Is (k + Sf.N₀)).D (Φ q))) (Sf.datum hI k).gs =
          rmin P.L2 P.L3 P.LT (bulkProj (Is (k + Sf.N₀)).D (Φ q)) :=
        max_eq_left (by rw [hgsd]; exact hgs64.trans (hreg q hq))
      rw [hmax]; rfl
    rw [hvar] at hcmp
    exact hcmp
  have hϱnn : ∀ q ∈ U, 0 ≤ (varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)))⁻¹ := fun q hq =>
    inv_nonneg.2 (le_trans (by positivity : (0 : ℝ) ≤ ρ / 2) (hcomp q hq).1)
  have hmt := cn_mt_Lb P
  have hm0 := cn_mt_pos P
  have hρm : ρ * Scales.mt P ≤ 1 := by
    have h0 := hcomp 0 hc0
    have hvl : varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ 0)) ≤ Scales.Lb P := min_le_right _ _
    have : ρ ≤ 2 * Scales.Lb P := by linarith [h0.1]
    nlinarith [mul_le_mul_of_nonneg_right this hm0.le]
  have hmρ : Scales.mt P ≤ 1 / ρ := by rw [le_div_iff₀ hρpos]; linarith
  set E : ℝ := Scales.ε P * Real.log (1 / Scales.ε P) with hEdef
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  -- E6-level bounds
  have hDc1 : ∀ q ∈ U, ∀ i : Fin 6, ‖DIter P [i] (c6 P) (toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ q)))‖ ≤ 4 * Cc / ρ := by
    intro q hq i
    have h1 := (hCc (k + Sf.N₀) _ (hreg q hq)).1 i
    obtain ⟨hi1, hi2⟩ := cn_inv_bound hρpos (hcomp q hq).1
    have hϱ0 := hϱnn q hq
    calc _ ≤ Cc * E * (varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)))⁻¹ := h1
      _ ≤ Cc * 1 * (2 / ρ) := by gcongr
      _ ≤ 4 * Cc / ρ := by
        rw [mul_one, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hρpos.le
        nlinarith
  have hDc2 : ∀ q ∈ U, ∀ i j : Fin 6, ‖DIter P [j] (DIter P [i] (c6 P)) (toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ q)))‖ ≤
      4 * Cc / ρ ^ 2 := by
    intro q hq i j
    have h1 := (hCc (k + Sf.N₀) _ (hreg q hq)).2 i j
    obtain ⟨hi1, hi2⟩ := cn_inv_bound hρpos (hcomp q hq).1
    have hϱ0 := hϱnn q hq
    calc _ ≤ Cc * E * (varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)))⁻¹ ^ 2 := h1
      _ ≤ Cc * 1 * (4 / ρ ^ 2) := by gcongr
      _ = 4 * Cc / ρ ^ 2 := by ring
  have hF0 : ∀ q ∈ U, ‖FF (Is (k + Sf.N₀)) (toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ q)))‖ ≤ 6 * CF / ρ := by
    intro q hq
    have h1 := (hCF (k + Sf.N₀) hNF _ (hreg q hq)).1
    obtain ⟨hi1, hi2⟩ := cn_inv_bound hρpos (hcomp q hq).1
    have hϱ0 := hϱnn q hq
    have h2 : E * (varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)))⁻¹ ≤ 2 / ρ := by
      calc _ ≤ 1 * (2 / ρ) := by gcongr
        _ = 2 / ρ := one_mul _
    calc _ ≤ CF * (Scales.mt P + E * (varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)))⁻¹) := h1
      _ ≤ CF * (1 / ρ + 2 / ρ) := by gcongr
      _ ≤ 6 * CF / ρ := by
        rw [← add_div, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hρpos.le
        nlinarith
  have hF1 : ∀ q ∈ U, ∀ i : Fin 6, ‖DIter P [i] (FF (Is (k + Sf.N₀))) (toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ q)))‖ ≤ 6 * CF / ρ ^ 2 := by
    intro q hq i
    have h1 := (hCF (k + Sf.N₀) hNF _ (hreg q hq)).2 i
    obtain ⟨hi1, hi2⟩ := cn_inv_bound hρpos (hcomp q hq).1
    have hϱ0 := hϱnn q hq
    have h2 : Scales.mt P * E * (varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)))⁻¹ ≤ 2 / ρ ^ 2 := by
      calc _ ≤ (1 / ρ) * 1 * (2 / ρ) := by gcongr
        _ = 2 / ρ ^ 2 := by field_simp
    have h3 : E * (varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)))⁻¹ ^ 2 ≤ 4 / ρ ^ 2 := by
      calc _ ≤ 1 * (4 / ρ ^ 2) := by gcongr
        _ = 4 / ρ ^ 2 := one_mul _
    calc _ ≤ CF * (Scales.mt P * E * (varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)))⁻¹ +
          E * (varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)))⁻¹ ^ 2) := h1
      _ ≤ CF * (2 / ρ ^ 2 + 4 / ρ ^ 2) := by gcongr
      _ = 6 * CF / ρ ^ 2 := by ring
  have hdd : ∀ i : Fin 6, ρ * ‖dstd (Scales.mt P) i‖ ≤ Cd := by
    intro i
    have h := hCd (Scales.mt P) i
    rw [abs_of_pos hm0] at h
    calc ρ * ‖dstd (Scales.mt P) i‖ ≤ ρ * (Cd * Scales.mt P) := by gcongr
      _ = Cd * (ρ * Scales.mt P) := by ring
      _ ≤ Cd * 1 := by gcongr
      _ = Cd := mul_one _
  -- the function `t ∘ toE6.symm` and the chart region
  have hgoodS : ∀ q ∈ U, toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ q)) ∈ goodSet P δ₁ := by
    intro q hq
    refine ⟨by rw [Equiv.symm_apply_apply]; exact hrpos q hq, ?_⟩
    rw [Equiv.symm_apply_apply, Metric.mem_ball, dist_eq_norm]
    exact (hNc (k + Sf.N₀) hNc' _ (hreg q hq)).trans (by rw [hδdef]; linarith)
  have hsub : goodSet P δ₁ ⊆ {z | 0 < rmin P.L2 P.L3 P.LT (toE6.symm z) ∧
      IsPositive (stdForm (cvec P (toE6.symm z)))} := by
    intro z hz
    refine ⟨hz.1, (hK₁ _ ?_).1⟩
    exact hz.2
  have hcdt : ∀ q ∈ U, ContDiffAt ℝ ∞ (t ∘ toE6.symm) (toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ q))) := by
    intro q hq
    exact ht.contDiffAt (Filter.mem_of_superset ((isOpen_goodSet P h23 δ₁).mem_nhds (hgoodS q hq)) hsub)
  have hcδ : ∀ q ∈ U, cvec P (bulkProj (Is (k + Sf.N₀)).D (Φ q)) ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ := by
    intro q hq
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hNc (k + Sf.N₀) hNc' _ (hreg q hq)).le
  have htB0 : ∀ q ∈ U, ‖t (bulkProj (Is (k + Sf.N₀)).D (Φ q))‖ ≤ B := by
    intro q hq
    have := htB q hq [] (by simp)
    simpa [efdIter] using this
  have htD1 : ∀ q ∈ U, ∀ i : Fin 6, ‖DIter P [i] (t ∘ toE6.symm) (toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ q)))‖ ≤
      4 * B / ρ := by
    intro q hq i
    have h1 := htB q hq [i] (by simp)
    rw [efdIter_eq_DIter'] at h1
    obtain ⟨hi1, hi2⟩ := cn_inv_bound hρpos (hcomp q hq).1
    have hϱ0 := hϱnn q hq
    refine h1.trans ?_
    simp only [List.length_singleton, pow_one]
    calc B * (varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)))⁻¹ ≤ B * (2 / ρ) := by gcongr
      _ ≤ 4 * B / ρ := by
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hρpos.le
        nlinarith
  have htD2 : ∀ q ∈ U, ∀ i j : Fin 6, ‖DIter P [j] (DIter P [i] (t ∘ toE6.symm)) (toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ q)))‖ ≤
      4 * B / ρ ^ 2 := by
    intro q hq i j
    have h1 := htB q hq [j, i] (by simp)
    rw [efdIter_eq_DIter'] at h1
    obtain ⟨hi1, hi2⟩ := cn_inv_bound hρpos (hcomp q hq).1
    have hϱ0 := hϱnn q hq
    refine h1.trans ?_
    simp only [List.length_cons, List.length_nil]
    calc B * (varrho P (bulkProj (Is (k + Sf.N₀)).D (Φ q)))⁻¹ ^ 2 ≤ B * (4 / ρ ^ 2) := by gcongr
      _ = 4 * B / ρ ^ 2 := by ring
  have hinv := cn_inv hI Sf G k x Φ hΦ hch
  -- positivity of A₀
  have hA₀ : 0 < A₀ := by
    obtain ⟨Bq, hBq⟩ := cn_Lam_equiv (Is (k + Sf.N₀)) Φ hρpos 0 (hinv 0 hc0)
    have hposψ : IsPositive (ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) 0) := by
      rw [← cn_psi_eq (Is (k + Sf.N₀)) Φ hρpos 0, ← hBq]
      exact cn_pos_pull (hpos _ (by
        have := hcδ 0 hc0
        simpa [c6] using this)) Bq
    have hne := apa_pos_ne_zero hposψ
    have h0 := AtlasPartsAux4.apa4_it_le 3 0 (fun p ↦ ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p)
      (j := 0) (by norm_num) hc0
    have h0' := h0.trans hψ
    rw [enorm_iteratedFDeriv_zero'] at h0'
    by_contra hneg
    push_neg at hneg
    rw [ENNReal.ofReal_of_nonpos hneg, le_zero_iff, enorm_eq_zero] at h0'
    exact hne h0'
  have hψj : ∀ q ∈ U, ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (fun p ↦ ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) q‖ ≤ max A₀ 1 := by
    intro q hq j hj
    have h := (AtlasPartsAux4.apa4_it_le 3 0 (fun p ↦ ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) hj hq).trans hψ
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hA₀.le] at h
    exact h.trans (le_max_left _ _)
  have hψlow' : ∀ q ∈ U, ∀ v : E7, (max A₀ 1)⁻¹ * ‖v‖ ^ 2 ≤
      ‖frame (ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) q) v‖ ^ 2 := by
    intro q hq v
    refine le_trans ?_ (hψlow q hq v)
    have : (max A₀ 1)⁻¹ ≤ A₀⁻¹ := inv_anti₀ hA₀ (le_max_left _ _)
    gcongr
  have hres := hcore (hF (k + Sf.N₀)) h23 hΦ hρpos hU hinv hrpos hcδ hDc1 hDc2 hF0 hF1 hdd hψj hψlow' t hB hcdt htB0
    htD1 htD2 hframe
  set Rf : E7 → Alt 4 := fun p ↦ ρ⁻¹ ^ 4 •
    chartReading Φ (torsionOf (Scales.τ₀ P) (phiAdd (Is (k + Sf.N₀)))) p with hRf
  have hjets : ∀ i ≤ 2, ∀ q ∈ U, ‖iteratedFDeriv ℝ i Rf q‖ ≤ K * B := fun i hi q hq => hres q hq i hi
  have h2 := ShellReduceAux7.holder_of_jets (s := U) (f := Rf) (j := 2) (mul_nonneg hK0 hB) hjets
  have hY : ContDiff ℝ ∞ (fun p => toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ p))) :=
    (contMDiff_toE6.comp ((bt_bulkProj_smooth (Is (k + Sf.N₀)).D).comp hΦ)).contDiff
  have ht6U : ContDiffOn ℝ ∞ (fun p => (t ∘ toE6.symm) (toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ p)))) U :=
    fun q hq => ((hcdt q hq).comp q hY.contDiffAt).contDiffWithinAt
  have hRc : ContDiffOn ℝ 2 Rf U := by
    have h1 : ContDiffOn ℝ ∞ (fun p => pullAlt (Lam (Is (k + Sf.N₀)) Φ ρ p)
        ((t ∘ toE6.symm) (toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ p))))) U :=
      (Existence.csn_contDiff_pullAlt_joint 4).comp_contDiffOn
        ((Lam_smooth (Is (k + Sf.N₀)) Φ hΦ ρ).contDiffOn.prodMk ht6U)
    exact (h1.of_le (by norm_cast)).congr (fun p hp => cn_R_eq (Is (k + Sf.N₀)) Φ hρpos t p (hframe p hp))
  have hα : α₀ ≤ 1 := by unfold α₀; norm_num
  have hc1 : G.c₀ ≤ 1 := G.c₀_lt_one.le
  have h3 := Existence.AtlasPartsAux.apa_c2_c1 hα (c := (0 : E7)) (r := G.c₀) hc1 hRc
  refine h3.trans ?_
  calc 2 * holderENormOn 2 0 (Metric.ball 0 G.c₀) Rf ≤ 2 * ENNReal.ofReal (((2 : ℕ) + 3) * (K * B)) := by
        gcongr
    _ = ENNReal.ofReal (10 * K * B) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        push_cast
        ring

end ChartNorm
end Approx
end EinsteinSmallDiameter
