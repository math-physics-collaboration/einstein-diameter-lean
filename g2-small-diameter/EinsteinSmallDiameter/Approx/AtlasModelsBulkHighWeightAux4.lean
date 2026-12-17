import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux3

/-!
# Helpers for `AtlasModelsBulkHighWeight.lean`, part 4: the five lemmas
(statements as in `AtlasModelsBulkHighWeight.lean`; the lemma file references them).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem whl_psi (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (m : FlatModel) (R : ℝ) (v : E7) (hv : v ∈ m.Adm R) (p : E7) (hrad : 0 < m.rad v) (hp : ‖p - v‖ ≤ m.rad v) :
    hiPsi hI Sf k p₀ m R v p = Sf.bulkMapD hI k (bulkChartUp (Is (k + Sf.N₀))
      (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v) (hiS hI Sf k p₀) (p - v)) := by
  unfold hiPsi mdlPsi
  rw [if_pos hv, acpt_sqBall_eq hrad hp]
  rfl

theorem whl_psi_zero (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (m : FlatModel) (R : ℝ) (hv : (0 : E7) ∈ m.Adm R) :
    hiPsi hI Sf k p₀ m R 0 0 = Sf.bulkMapD hI k p₀ := by
  unfold hiPsi mdlPsi
  rw [if_pos hv, sub_self, acpt_sqBall_zero]
  have : mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) 0 = p₀ := by
    unfold mdlCentre; rw [if_pos rfl]
  rw [this, abr_chartUp_zero]
  rfl

theorem whl_modelS_ge (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 2 ≤ modelS t := by
  unfold modelS
  have : 1 ≤ t ^ (-(1 / 4 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)
  linarith

theorem whl_hiW_ge (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 8 ≤ hiW t := by
  unfold hiW; linarith [whl_modelS_ge t ht]

theorem whl_s_lt_Lb (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hr : hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t) :
    hiS hI Sf k p₀ * (4 * hiW t + 1) < Scales.Lb (Is (k + Sf.N₀)).P := by
  have hLb : 0 < Scales.Lb (Is (k + Sf.N₀)).P := (Is (k + Sf.N₀)).P.LT_pos.trans (fam_LT_lt hI _)
  have hW := whl_hiW_ge t ht
  unfold hiC1 at hr
  rw [div_lt_iff₀ hLb] at hr
  have h4 : 0 < 4 * hiW t + 1 := by linarith
  have : hiS hI Sf k p₀ < Scales.Lb (Is (k + Sf.N₀)).P / (4 * hiW t + 1) := by
    calc hiS hI Sf k p₀ < 1 / (4 * hiW t + 1) * Scales.Lb (Is (k + Sf.N₀)).P := hr
      _ = _ := by ring
  rwa [lt_div_iff₀ h4] at this

/-- `dist(0, L) ≤ 1` in the coarse regime. -/
theorem whl_inf0_le (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hr : hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t) :
    infDist (0 : E7) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) ≤ 1 := by
  have hs0 := whn_s_pos hI Sf k p₀
  have hlt := whl_s_lt_Lb hI Sf k p₀ t ht hr
  have hW := whl_hiW_ge t ht
  have hslt : hiS hI Sf k p₀ < Scales.Lb (Is (k + Sf.N₀)).P := by nlinarith
  have hrle := whn_rmin_le_s hI Sf k p₀ hslt
  have hb : WhBase (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (bulkProj (Is (k + Sf.N₀)).D p₀)
      (hiS hI Sf k p₀) 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  have := whx_lower (Is (k + Sf.N₀)).P _ _ _ hs0 (0 : E7) hb
  by_contra hcon
  push_neg at hcon
  nlinarith


theorem whl_hiIV_nonempty (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t → (hiCl hI Sf k p₀ t).Nonempty := by
  refine ⟨0, fun Sf hT k p₀ hreg t ht hr => ?_⟩
  have h0 := whl_inf0_le hI Sf k p₀ t ht hr
  have hW := whl_hiW_ge t ht
  obtain ⟨z, hz⟩ := whx_cl_nonempty (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t) h0
    (by linarith)
  simp only [whLcl, Set.mem_iUnion] at hz
  obtain ⟨Q, hQ, -⟩ := hz
  exact ⟨Q, hQ⟩

theorem whl_hiV_weight (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cw : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cw * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v),
          |(Sf.datum hI k).ρ ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) - (hiMV hI Sf k p₀).dInf p| ≤ ε := by
  obtain ⟨N₁, hN⟩ := whn_num_member hI
  refine ⟨N₁, 2, fun Sf hT k p₀ hreg R hRlo hRhi ε hε v hv p hp => ?_⟩
  obtain ⟨hX2, hnum⟩ := hN Sf hT.2.2.2 k
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hs0 := whn_s_pos hI Sf k p₀
  have hsLb := whn_s_le_Lb hI Sf k p₀
  obtain ⟨hvn, hvd⟩ := hv
  have hvd' : 1 / R ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := hvd
  have hdpos : 0 < infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) :=
    lt_of_lt_of_le (one_div_pos.2 (by linarith)) hvd'
  have hd1 : 1 / hiRX Sf k ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) :=
    (one_div_le_one_div_of_le (by linarith) hRhi).trans hvd'
  have hrad : (hiMV hI Sf k p₀).rad v = min 1 (infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) / 2) := rfl
  have hradpos : 0 < (hiMV hI Sf k p₀).rad v := by rw [hrad]; exact lt_min one_pos (by linarith)
  have hp' : ‖p - v‖ < (hiMV hI Sf k p₀).rad v := by rw [← dist_eq_norm]; exact mem_ball.1 hp
  rw [whl_psi hI Sf k p₀ _ R v ⟨hvn, hvd⟩ p hradpos hp'.le]
  have hpv : ‖p - v‖ ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) / 2 := by
    rw [hrad] at hp'; exact hp'.le.trans (min_le_right _ _)
  have hcore := whn_core hI Sf k p₀ hreg hX2 hnum v p hd1 hpv
  have hdInf : (hiMV hI Sf k p₀).dInf p = min (infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)))
      (Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀) := by
    show min (infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)))
      (max 1 (Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀)) = _
    rw [max_eq_right ((one_le_div hs0).2 hsLb)]
  have e : (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) = hiS hI Sf k p₀ := rfl
  rw [hdInf, e]
  have : 2 * hiErr Sf k ≤ ε := by linarith
  linarith


/-- `dist(0, L) ≥ 1/2` in the upper bulk (`r(x) ≥ s`, `L_T ≤ s/2`). -/
theorem whl_inf0_ge (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (hreg : RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀)) :
    1 / 2 ≤ infDist (0 : E7) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
  have hs0 := whn_s_pos hI Sf k p₀
  have hsgt := whn_s_gt hI Sf k p₀ hreg
  have hrge := whn_s_le_rmin hI Sf k p₀ hreg
  have h4 := whn_4LT hI (k + Sf.N₀)
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hLT : 2 * (Is (k + Sf.N₀)).P.LT ≤ Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hb : WhBase (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (bulkProj (Is (k + Sf.N₀)).D p₀)
      (hiS hI Sf k p₀) 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  have := whx_upper (Is (k + Sf.N₀)).P _ _ _ hs0 (0 : E7) hb
  by_contra hcon
  push_neg at hcon
  nlinarith


theorem whl_hiV_base (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        (0 : E7) ∈ (hiMV hI Sf k p₀).Adm R ∧ (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) 0 0 = (Sf.bulkMapD hI k p₀) := by
  obtain ⟨N₁, hN⟩ := whn_num_member hI
  refine ⟨N₁, fun Sf hT k p₀ hreg R hRlo hRhi => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have h0 := whl_inf0_ge hI Sf k p₀ hreg
  have hmem : (0 : E7) ∈ (hiMV hI Sf k p₀).Adm R := by
    refine ⟨by simp; linarith, ?_⟩
    show 1 / R ≤ infDist (0 : E7) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀))
    have : 1 / R ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hR4.le
    linarith
  exact ⟨hmem, whl_psi_zero hI Sf k p₀ _ R hmem⟩

theorem whl_hiIV_base (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        (0 : E7) ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)) ∧ (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) 0 0 = (Sf.bulkMapD hI k p₀) := by
  refine ⟨0, fun Sf hT k p₀ hreg t ht hr hne R hRlo hRhi => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have h0 := whl_inf0_ge hI Sf k p₀ hreg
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


theorem whl_hiIV_weight (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cw : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cw * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v),
          |(Sf.datum hI k).ρ ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) - (hiMIV hI Sf k p₀ t hne).dInf p| ≤ ε := by
  obtain ⟨N₁, hN⟩ := whn_num_member hI
  refine ⟨N₁, 2, fun Sf hT k p₀ hreg t ht hr hne R hRlo hRhi ε hε v hv p hp => ?_⟩
  obtain ⟨hX2, hnum⟩ := hN Sf hT.2.2.2 k
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hs0 := whn_s_pos hI Sf k p₀
  have hS2 := whl_modelS_ge t ht
  have hW : hiW t = 2 * modelS t + 4 := rfl
  have hm2 : 2 ≤ min R (modelS t) := le_min (by linarith) hS2
  have h0 := whl_inf0_le hI Sf k p₀ t ht hr
  have hlt := whl_s_lt_Lb hI Sf k p₀ t ht hr
  obtain ⟨hvn, hvd⟩ := hv
  have hvS : ‖v‖ ≤ modelS t := hvn.trans (min_le_right _ _)
  have hvR : min R (modelS t) ≤ hiRX Sf k := (min_le_left _ _).trans hRhi
  have hvd' : 1 / min R (modelS t) ≤ infDist v (whLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t)) := hvd
  have hEQv := whx_cl_eq (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t) v h0
    (by rw [hW]; linarith)
  have hd1 : 1 / hiRX Sf k ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
    rw [← hEQv]
    exact (one_div_le_one_div_of_le (by linarith) hvR).trans hvd'
  have hdpos : 0 < infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) :=
    lt_of_lt_of_le (one_div_pos.2 (by linarith)) hd1
  have hrad : (hiMIV hI Sf k p₀ t hne).rad v = min 1 (infDist v (whLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t)) / 2) := rfl
  have hradpos : 0 < (hiMIV hI Sf k p₀ t hne).rad v := by rw [hrad, hEQv]; exact lt_min one_pos (by linarith)
  have hp' : ‖p - v‖ < (hiMIV hI Sf k p₀ t hne).rad v := by rw [← dist_eq_norm]; exact mem_ball.1 hp
  rw [whl_psi hI Sf k p₀ _ _ v ⟨hvn, hvd⟩ p hradpos hp'.le]
  have hrad1 : (hiMIV hI Sf k p₀ t hne).rad v ≤ 1 := by rw [hrad]; exact min_le_left _ _
  have hpv : ‖p - v‖ ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) / 2 := by
    rw [hrad, hEQv] at hp'; exact hp'.le.trans (min_le_right _ _)
  have hcore := whn_core hI Sf k p₀ hreg hX2 hnum v p hd1 hpv
  have hpn : ‖p‖ ≤ modelS t + 1 := by
    have : ‖p‖ ≤ ‖v‖ + ‖p - v‖ := by
      have := norm_le_norm_add_norm_sub' p v
      linarith
    linarith
  have hEQp := whx_cl_eq (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t) p h0
    (by rw [hW]; linarith)
  have hdInf : (hiMIV hI Sf k p₀ t hne).dInf p = infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
    show infDist p (whLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t)) = _
    exact hEQp
  have hDp : infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) ≤ ‖p‖ + 1 := by
    have := infDist_le_infDist_add_dist (x := p) (y := (0 : E7)) (s := whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀))
    rw [dist_zero_right] at this
    linarith
  have hmin : min (infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)))
      (Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀) =
      infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
    refine min_eq_left ?_
    rw [le_div_iff₀ hs0]
    have hLb : 0 < Scales.Lb (Is (k + Sf.N₀)).P := (Is (k + Sf.N₀)).P.LT_pos.trans (fam_LT_lt hI _)
    have h1 : infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) ≤ 4 * hiW t + 1 := by
      rw [hW]; linarith
    calc infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) * hiS hI Sf k p₀
        ≤ (4 * hiW t + 1) * hiS hI Sf k p₀ := by gcongr
      _ ≤ Scales.Lb (Is (k + Sf.N₀)).P := by linarith
  have e : (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) = hiS hI Sf k p₀ := rfl
  rw [hdInf, e]
  rw [hmin] at hcore
  have : 2 * hiErr Sf k ≤ ε := by linarith
  linarith

end Approx
end EinsteinSmallDiameter
