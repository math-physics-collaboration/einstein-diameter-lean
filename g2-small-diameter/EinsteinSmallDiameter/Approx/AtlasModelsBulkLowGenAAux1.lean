import EinsteinSmallDiameter.Approx.AtlasModelsDefsBulkLow
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux4
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighSmoothAux2
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCoverAux2
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighGoodAux2

/-!
# Helpers for `AtlasModelsBulkLowGenA.lean`, part 1: margins under `HiGen`, the generalised
core weight estimate and the weight/base/nonempty lemmas (copies of `AtlasModelsBulkHighWeightAux3/4` with `RegBulkHigh`
replaced by `HiGen τ X`, `X` the model size: `L_T ≤ τ s`, `τ ≤ 1/8`, `2τX ≤ 1`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem lg_tau_pos (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {τ X : ℝ} (hg : HiGen hI Sf k p₀ τ X) : 0 < τ := by
  have hs0 := whn_s_pos hI Sf k p₀
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  by_contra h
  push_neg at h
  have := hg.1
  nlinarith

theorem lg_s_ge (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {τ X : ℝ} (hg : HiGen hI Sf k p₀ τ X) : 8 * (Is (k + Sf.N₀)).P.LT ≤ hiS hI Sf k p₀ := by
  have hs0 := whn_s_pos hI Sf k p₀
  have h1 := hg.1
  have h2 := hg.2.1
  nlinarith

/-- `s` exceeds `g_s`. -/
theorem lg_gs_lt (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {τ X : ℝ} (hg : HiGen hI Sf k p₀ τ X) : (Is (k + Sf.N₀)).P.gs < hiS hI Sf k p₀ := by
  have := lg_s_ge hI Sf k p₀ hg
  have h1 := fam_gs_lt hI (k + Sf.N₀)
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  linarith

/-- The margin: `4 X R_P < s`. -/
theorem lg_margin (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {τ X : ℝ} (hg : HiGen hI Sf k p₀ τ X) (hX0 : 0 < X) :
    4 * X * (Is (k + Sf.N₀)).P.R < hiS hI Sf k p₀ := by
  have hs0 := whn_s_pos hI Sf k p₀
  have hτ := lg_tau_pos hI Sf k p₀ hg
  have h16 := (Is (k + Sf.N₀)).P.R_lt_LT
  have h1 := hg.1
  have h3 := hg.2.2
  have hXL : X * (Is (k + Sf.N₀)).P.LT ≤ hiS hI Sf k p₀ / 2 := by
    calc X * (Is (k + Sf.N₀)).P.LT ≤ X * (τ * hiS hI Sf k p₀) := by gcongr
      _ = (τ * X) * hiS hI Sf k p₀ := by ring
      _ ≤ (1 / 2) * hiS hI Sf k p₀ := by gcongr; linarith
      _ = _ := by ring
  nlinarith

theorem lg_err_member (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {τ X : ℝ} (hg : HiGen hI Sf k p₀ τ X) :
    ((Is (k + Sf.N₀)).P.LT + (Is (k + Sf.N₀)).P.gs) / hiS hI Sf k p₀ ≤ 2 * τ := by
  have hs0 := whn_s_pos hI Sf k p₀
  have h1 := hg.1
  have h2 := fam_gs_lt hI (k + Sf.N₀)
  rw [div_le_iff₀ hs0]
  nlinarith

/-- `s ≤ r(x)`: the cap by `g_s` is inactive. -/
theorem lg_s_le_rmin (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {τ X : ℝ} (hg : HiGen hI Sf k p₀ τ X) :
    hiS hI Sf k p₀ ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p₀) := by
  have hg' := lg_gs_lt hI Sf k p₀ hg
  have e : hiS hI Sf k p₀ = min (max (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p₀)) (Is (k + Sf.N₀)).P.gs) (Scales.Lb (Is (k + Sf.N₀)).P) := whn_rho_bulk hI Sf k p₀
  have hmin : hiS hI Sf k p₀ ≤ max (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p₀)) (Is (k + Sf.N₀)).P.gs := by rw [e]; exact min_le_left _ _
  rcases le_total (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p₀)) (Is (k + Sf.N₀)).P.gs with h | h
  · rw [max_eq_right h] at hmin; linarith
  · rw [max_eq_left h] at hmin; exact hmin

/-- **Core weight estimate under `HiGen`.** For `v` with `dist(v, L) ≥ 1/X` and `|p − v| ≤ dist(v, L)/2`:
`|ρ(Ψ_v p)/s − min(dist(p, L), L_b/s)| ≤ 2τ`. -/
theorem lg_core (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {τ X : ℝ} (hg : HiGen hI Sf k p₀ τ X) (hX0 : 0 < X)
    (v p : E7)
    (hv : 1 / X ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)))
    (hpv : ‖p - v‖ ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) / 2) :
    |(Sf.datum hI k).ρ (Sf.bulkMapD hI k (bulkChartUp (Is (k + Sf.N₀))
          (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v) (hiS hI Sf k p₀) (p - v))) / hiS hI Sf k p₀ -
        min (infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)))
          (Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀)| ≤ 2 * τ := by
  set s := hiS hI Sf k p₀ with hsdef
  set L := whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) s with hL
  have hs0 : 0 < s := whn_s_pos hI Sf k p₀
  have hmarg := lg_margin hI Sf k p₀ hg hX0
  set δ := infDist v L with hδ
  have hδ0 : 0 < δ := lt_of_lt_of_le (one_div_pos.2 hX0) hv
  -- the margin
  set c := s * δ / 2 with hc
  have hcR : (Is (k + Sf.N₀)).P.R < c := by
    have h1 : s / (2 * X) ≤ s * δ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ X * δ := by
        have := (div_le_iff₀ hX0).1 (by simpa [div_eq_mul_inv, mul_comm] using hv : 1 / X ≤ δ)
        linarith
      nlinarith
    have h2 : (Is (k + Sf.N₀)).P.R < s / (2 * X) := by
      rw [lt_div_iff₀ (by positivity)]
      have := (Is (k + Sf.N₀)).P.R_lt_LT
      have hT := (Is (k + Sf.N₀)).P.LT_pos
      nlinarith
    linarith
  have hmar : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ s * infDist (v + t • (p - v)) L := by
    intro t ht
    have h1 : δ ≤ infDist (v + t • (p - v)) L + dist v (v + t • (p - v)) :=
      infDist_le_infDist_add_dist
    have h2 : dist v (v + t • (p - v)) ≤ δ / 2 := by
      rw [dist_eq_norm, show v - (v + t • (p - v)) = -(t • (p - v)) by abel, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖p - v‖ ≤ 1 * ‖p - v‖ := by gcongr; exact ht.2
        _ ≤ δ / 2 := by linarith
    have : δ / 2 ≤ infDist (v + t • (p - v)) L := by linarith
    rw [hc]
    nlinarith
  have hrho := whx_rho (Is (k + Sf.N₀)) p₀ s hs0 v p c hcR hmar
  rw [← whn_rho_bulk hI Sf k (bulkChartUp (Is (k + Sf.N₀)) (mdlCentre (Is (k + Sf.N₀)) p₀ s v) s (p - v))] at hrho
  have hD0 : 0 ≤ infDist p L := infDist_nonneg
  have hm : s * min (infDist p L) (Scales.Lb (Is (k + Sf.N₀)).P / s) = min (s * infDist p L) (Scales.Lb (Is (k + Sf.N₀)).P) := by
    rw [mul_min_of_nonneg _ _ hs0.le]
    congr 1
    field_simp
  have hE := lg_err_member hI Sf k p₀ hg
  rw [← hm] at hrho
  set ρv := (Sf.datum hI k).ρ (Sf.bulkMapD hI k (bulkChartUp (Is (k + Sf.N₀)) (mdlCentre (Is (k + Sf.N₀)) p₀ s v) s (p - v)))
  set mm := min (infDist p L) (Scales.Lb (Is (k + Sf.N₀)).P / s)
  have e : ρv / s - mm = (ρv - s * mm) / s := by field_simp
  rw [e, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
  have := hrho.trans (show (Is (k + Sf.N₀)).P.LT + (Is (k + Sf.N₀)).P.gs ≤ 2 * τ * s by
    have := (div_le_iff₀ hs0).1 hE
    linarith)
  exact this

/-- `dist(0, L) ≥ 1/2` under `HiGen` (`r(x) ≥ s`, `L_T ≤ s/2`). -/
theorem lg_inf0_ge (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {τ X : ℝ} (hg : HiGen hI Sf k p₀ τ X) :
    1 / 2 ≤ infDist (0 : E7) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
  have hs0 := whn_s_pos hI Sf k p₀
  have hrge := lg_s_le_rmin hI Sf k p₀ hg
  have h8 := lg_s_ge hI Sf k p₀ hg
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hb : WhBase (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (bulkProj (Is (k + Sf.N₀)).D p₀)
      (hiS hI Sf k p₀) 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  have := whx_upper (Is (k + Sf.N₀)).P _ _ _ hs0 (0 : E7) hb
  by_contra hcon
  push_neg at hcon
  nlinarith

theorem lo_hiIV_nonempty (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), ∀ τ : ℝ, HiGen hI Sf k p₀ τ 0 →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t → (hiCl hI Sf k p₀ t).Nonempty := by
  refine ⟨0, fun Sf hT k p₀ τ hg t ht hr => ?_⟩
  have h0 := whl_inf0_le hI Sf k p₀ t ht hr
  have hW := whl_hiW_ge t ht
  obtain ⟨z, hz⟩ := whx_cl_nonempty (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t) h0
    (by linarith)
  simp only [whLcl, Set.mem_iUnion] at hz
  obtain ⟨Q, hQ, -⟩ := hz
  exact ⟨Q, hQ⟩

theorem lo_hiV_weight (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cw : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
      ∀ ε : ℝ, Cw * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v),
          |(Sf.datum hI k).ρ ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) - (hiMV hI Sf k p₀).dInf p| ≤ ε := by
  refine ⟨0, 2, fun Sf hT k p₀ R hRlo hRhi τ hg ε hε v hv p hp => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hs0 := whn_s_pos hI Sf k p₀
  have hsLb := whn_s_le_Lb hI Sf k p₀
  obtain ⟨hvn, hvd⟩ := hv
  have hvd' : 1 / R ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := hvd
  have hdpos : 0 < infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) :=
    lt_of_lt_of_le (one_div_pos.2 (by linarith)) hvd'
  have hrad : (hiMV hI Sf k p₀).rad v = min 1 (infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) / 2) := rfl
  have hradpos : 0 < (hiMV hI Sf k p₀).rad v := by rw [hrad]; exact lt_min one_pos (by linarith)
  have hp' : ‖p - v‖ < (hiMV hI Sf k p₀).rad v := by rw [← dist_eq_norm]; exact mem_ball.1 hp
  rw [whl_psi hI Sf k p₀ _ R v ⟨hvn, hvd⟩ p hradpos hp'.le]
  have hpv : ‖p - v‖ ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) / 2 := by
    rw [hrad] at hp'; exact hp'.le.trans (min_le_right _ _)
  have hcore := lg_core hI Sf k p₀ hg (by linarith) v p hvd' hpv
  have hdInf : (hiMV hI Sf k p₀).dInf p = min (infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)))
      (Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀) := by
    show min (infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)))
      (max 1 (Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀)) = _
    rw [max_eq_right ((one_le_div hs0).2 hsLb)]
  have e : (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) = hiS hI Sf k p₀ := rfl
  rw [hdInf, e]
  have := hiErr_nonneg Sf k
  have : 2 * τ ≤ ε := by linarith
  linarith

theorem lo_hiV_base (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
        (0 : E7) ∈ (hiMV hI Sf k p₀).Adm R ∧ (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) 0 0 = (Sf.bulkMapD hI k p₀) := by
  refine ⟨0, fun Sf hT k p₀ R hRlo hRhi τ hg => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have h0 := lg_inf0_ge hI Sf k p₀ hg
  have hmem : (0 : E7) ∈ (hiMV hI Sf k p₀).Adm R := by
    refine ⟨by simp; linarith, ?_⟩
    show 1 / R ≤ infDist (0 : E7) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀))
    have : 1 / R ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hR4.le
    linarith
  exact ⟨hmem, whl_psi_zero hI Sf k p₀ _ R hmem⟩

theorem lo_hiIV_base (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
        (0 : E7) ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)) ∧ (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) 0 0 = (Sf.bulkMapD hI k p₀) := by
  refine ⟨0, fun Sf hT k p₀ t ht hr hne R hRlo hRhi τ hg => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have h0 := lg_inf0_ge hI Sf k p₀ hg
  have hS2 := whl_modelS_ge t ht
  have hm2 : 2 ≤ min R (modelS t) := le_min (by linarith) hS2
  have hne' : (whLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t)).Nonempty := by
    obtain ⟨Q, hQ⟩ := hne
    obtain ⟨z, hz, -⟩ := hQ.2
    refine ⟨z, ?_⟩
    simp only [whLcl, Set.mem_iUnion]
    exact ⟨Q, hQ, hz⟩
  have hmem : (0 : E7) ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)) := by
    refine ⟨by rw [norm_zero]; linarith, ?_⟩
    show 1 / min R (modelS t) ≤ infDist (0 : E7) (whLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t))
    have : 1 / min R (modelS t) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm2
    have h1 := infDist_le_infDist_of_subset (x := (0 : E7)) (whLcl_subset (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t)) hne'
    linarith
  exact ⟨hmem, whl_psi_zero hI Sf k p₀ _ _ hmem⟩

end Approx
end EinsteinSmallDiameter
