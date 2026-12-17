import EinsteinSmallDiameter.Approx.BetaBound14

/-!
# Near-plane companion of `bt_beta_bound`, part C: the frame bound of `F − F₀` near a plane

`bt_beta_near`: for `0 < r_min ≤ L_T/64` (no lower bound by `2R`), `‖F_frame − F₀s‖ ≤ C (g_s/r_min² + m̃)` (order `0`), uniformly in `N ≥ N₀`.
Proof: `F = F₀ + β − Σ_F ⋆^F_⊥ dh_F` (`bt_frameExp_Fval`); `β` by `beta_comp_near`; `⋆⊥dh_F` by `hF_grad_sharp` with `ρ = r_min`
(`ε/r ≤ g_s/r²` since `r ≤ L_T`).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM Assembly.Potentials

theorem frameExp_norm_le (P : Params) (y : H) (om : E6 [⋀^Fin 2]→L[ℝ] ℝ) (K B : ℝ)
    (heK : ∀ a b : Fin 7, ‖e2s a b‖ ≤ K) (hK : 0 ≤ K)
    (hB : ∀ a b : Fin 6, |om ![frameVec P y a, frameVec P y b]| ≤ B) :
    ‖frameExp P y om‖ ≤ 36 * (K * B) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have e : frameExp P y om = ∑ a : Fin 6, ∑ b : Fin 6, clmB2c a b (om ![frameVec P y a, frameVec P y b]) := by
    unfold frameExp
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [clmB2c_apply]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have hrow : ∀ a ∈ (Finset.univ : Finset (Fin 6)),
      ‖∑ b : Fin 6, clmB2c a b (om ![frameVec P y a, frameVec P y b])‖ ≤ 6 * (K * B) := by
    intro a _
    refine (norm_sum_le _ _).trans ?_
    have : ∀ b ∈ (Finset.univ : Finset (Fin 6)), ‖clmB2c a b (om ![frameVec P y a, frameVec P y b])‖ ≤ K * B :=
      fun b _ => (clmB2c_norm a b K heK _).trans (mul_le_mul_of_nonneg_left (hB a b) hK)
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    simp
  refine (Finset.sum_le_card_nsmul _ _ _ hrow).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem abs_sgF_le (F : Fin 4) : |sgF F| ≤ 1 := by
  fin_cases F <;> simp [sgF]

theorem starS_norm_le (F : Fin 4) (u : Fin 6 → ℝ) (K B : ℝ)
    (heK : ∀ a b : Fin 7, ‖e2s a b‖ ≤ K) (hK : 0 ≤ K) (hu : ∀ a, |u a| ≤ B) : ‖starS F u‖ ≤ 3 * (K * B) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hu 0)
  have t : ∀ (c : ℝ) (a b : Fin 7), |c| ≤ B → ‖c • e2s a b‖ ≤ K * B := fun c a b hc => by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (heK a b) hc (abs_nonneg _) hK
  unfold starS
  rw [norm_smul, Real.norm_eq_abs]
  have h3 : ‖u (trI F 0) • e2s (trI F 1).succ (trI F 2).succ + u (trI F 1) • e2s (trI F 2).succ (trI F 0).succ +
      u (trI F 2) • e2s (trI F 0).succ (trI F 1).succ‖ ≤ 3 * (K * B) := by
    refine (norm_add_le _ _).trans ?_
    have := (norm_add_le (u (trI F 0) • e2s (trI F 1).succ (trI F 2).succ) (u (trI F 1) • e2s (trI F 2).succ (trI F 0).succ))
    have a1 := t (u (trI F 0)) (trI F 1).succ (trI F 2).succ (hu (trI F 0))
    have a2 := t (u (trI F 1)) (trI F 2).succ (trI F 0).succ (hu (trI F 1))
    have a3 := t (u (trI F 2)) (trI F 0).succ (trI F 1).succ (hu (trI F 2))
    linarith
  have hsg := abs_sgF_le F
  have hn : 0 ≤ ‖u (trI F 0) • e2s (trI F 1).succ (trI F 2).succ + u (trI F 1) • e2s (trI F 2).succ (trI F 0).succ +
      u (trI F 2) • e2s (trI F 0).succ (trI F 1).succ‖ := norm_nonneg _
  nlinarith


theorem near_pt (Cb Ch : ℝ) (hCb0 : 0 ≤ Cb)
    (hCb : ∀ (I : ConstructionInput), HasPaperCurvature I → I.P.L2 = I.P.L3 →
      I.P.gs = 5 * Scales.mt I.P * I.P.LT ^ 2 / Real.pi →
      ∀ (y : H) (ρ : ℝ), 0 < ρ → (∀ p : PlaneIdx, ρ ≤ rPlane I.P.L2 I.P.L3 I.P.LT p y) →
      ∀ p0 : PlaneIdx, rPlane I.P.L2 I.P.L3 I.P.LT p0 y < I.P.LT / 32 → ∀ a b : Fin 6,
      |betaAt I y ![frameVec I.P y a, frameVec I.P y b]| ≤
        Cb * (I.P.gs / (rPlane I.P.L2 I.P.L3 I.P.LT p0 y) ^ 2 + Scales.mt I.P))
    (I : ConstructionInput) (hFI : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3)
    (hgs : I.P.gs = 5 * Scales.mt I.P * I.P.LT ^ 2 / Real.pi)
    (hH : ∀ (F : Fin 4) (ρ : ℝ) (y : H), 0 < ρ → ρ ≤ Scales.Lb I.P →
      (∀ p : PlaneIdx, p.F = famOf F → ρ ≤ rPlane I.P.L2 I.P.L3 I.P.LT p y) →
      ∀ a : Fin 6, ‖efd I.P a (hFi I.P F) y‖ ≤ Ch * (I.P.gs / ρ + Scales.ε I.P) * ρ⁻¹)
    (p : BulkCover I.D)
    (hr0 : 0 < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p))
    (hr1 : rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) ≤ I.P.LT / 64) :
    ‖frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p)) - F0s (Scales.mt I.P)‖ ≤
      (36 * (∑ a : Fin 7, ∑ b : Fin 7, ‖e2s a b‖) * Cb + 24 * (∑ a : Fin 7, ∑ b : Fin 7, ‖e2s a b‖) * |Ch|) *
        (I.P.gs / (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p)) ^ 2 + Scales.mt I.P) := by
  set K : ℝ := ∑ a : Fin 7, ∑ b : Fin 7, ‖e2s a b‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => norm_nonneg _))
  have heK : ∀ a b : Fin 7, ‖e2s a b‖ ≤ K := fun a b =>
    (Finset.single_le_sum (f := fun b : Fin 7 => ‖e2s a b‖) (fun b _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a : Fin 7 => ∑ b : Fin 7, ‖e2s a b‖)
        (fun a _ => Finset.sum_nonneg (fun b _ => norm_nonneg _)) (Finset.mem_univ a))
  set P := I.P with hP
  set y := bulkProj I.D p with hy
  set r := rmin P.L2 P.L3 P.LT y with hr
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hgs0 := P.gs_pos
  have hLb := lb_ge_LT P
  have hε0 : 0 < Scales.ε P := div_pos hgs0 hLT
  have hq : 0 ≤ P.gs / r ^ 2 := by positivity
  have hrall : ∀ q : PlaneIdx, r ≤ rPlane P.L2 P.L3 P.LT q y := fun q => rmin_le_rPlane _ _ _ q y
  have hex : ∃ q : PlaneIdx, rPlane P.L2 P.L3 P.LT q y < P.LT / 32 := by
    have h : (⨅ q : PlaneIdx, rPlane P.L2 P.L3 P.LT q y) < P.LT / 32 := by
      have : r < P.LT / 32 := by linarith
      exact this
    exact exists_lt_of_ciInf_lt h
  obtain ⟨p0, hp0⟩ := hex
  set r0 := rPlane P.L2 P.L3 P.LT p0 y with hr0def
  have hrr0 : r ≤ r0 := hrall p0
  have hq0 : P.gs / r0 ^ 2 ≤ P.gs / r ^ 2 :=
    div_le_div_of_nonneg_left hgs0.le (by positivity) (pow_le_pow_left₀ hr0.le hrr0 2)
  -- the `β` part
  have hβ : ‖betaStd I y‖ ≤ 36 * (K * (Cb * (P.gs / r ^ 2 + Scales.mt P))) := by
    have hB : ∀ a b : Fin 6, |betaAt I y ![frameVec P y a, frameVec P y b]| ≤ Cb * (P.gs / r ^ 2 + Scales.mt P) := fun a b =>
      (hCb I hFI h23 hgs y r hr0 hrall p0 hp0 a b).trans
        (mul_le_mul_of_nonneg_left (by linarith) hCb0)
    have := frameExp_norm_le P y (betaAt I y) K _ heK hK0 hB
    rw [betaStd_eq]; exact this
  -- the `⋆⊥dh_F` part
  have hεr : Scales.ε P * r ≤ P.gs := by
    have : Scales.ε P * r ≤ Scales.ε P * P.LT := mul_le_mul_of_nonneg_left (by linarith) (by unfold Scales.ε; positivity)
    have e : Scales.ε P * P.LT = P.gs := by unfold Scales.ε; field_simp
    linarith
  have hstar : ∀ F : Fin 4, ‖starS F (fun a => dH (hFi P F) y (frameVec P y a))‖ ≤ 3 * (K * (|Ch| * (2 * (P.gs / r ^ 2)))) := by
    intro F
    refine starS_norm_le F _ K _ heK hK0 (fun a => ?_)
    have h := hH F r y hr0 (by linarith) (fun q _ => hrall q) a
    have h' : |dH (hFi P F) y (frameVec P y a)| ≤ |Ch| * ((P.gs / r + Scales.ε P) * r⁻¹) := by
      have e : dH (hFi P F) y (frameVec P y a) = efd P a (hFi P F) y := rfl
      rw [e, ← Real.norm_eq_abs]
      refine h.trans ?_
      have : Ch * (P.gs / r + Scales.ε P) * r⁻¹ = Ch * ((P.gs / r + Scales.ε P) * r⁻¹) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_abs_self Ch) (by positivity)
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have e1 : (P.gs / r + Scales.ε P) * r⁻¹ = P.gs / r ^ 2 + Scales.ε P * r / r ^ 2 := by field_simp
    rw [e1]
    have : Scales.ε P * r / r ^ 2 ≤ P.gs / r ^ 2 := div_le_div_of_nonneg_right hεr (by positivity)
    linarith
  rw [bt_frameExp_Fval I p]
  have e : F0s (Scales.mt P) + betaStd I y - ∑ F : Fin 4, starS F (fun a => dH (hFi P F) y (frameVec P y a)) -
      F0s (Scales.mt P) = betaStd I y - ∑ F : Fin 4, starS F (fun a => dH (hFi P F) y (frameVec P y a)) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have hsumS : ‖∑ F : Fin 4, starS F (fun a => dH (hFi P F) y (frameVec P y a))‖ ≤
      4 * (3 * (K * (|Ch| * (2 * (P.gs / r ^ 2))))) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ (fun F _ => hstar F)).trans ?_
    simp
  have h1 : 0 ≤ K * Cb := mul_nonneg hK0 hCb0
  have h2 : 0 ≤ K * |Ch| := mul_nonneg hK0 (abs_nonneg _)
  have hqm : 0 ≤ Scales.mt P := hmt.le
  nlinarith [mul_nonneg h1 hq, mul_nonneg h1 hqm, mul_nonneg h2 hq, mul_nonneg h2 hqm]

theorem bt_beta_near {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ p : BulkCover (Is N).D,
      0 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
      rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) ≤ (Is N).P.LT / 64 →
      ‖frameExp (Is N).P (bulkProj (Is N).D p) (Fval (Is N) (bulkProj (Is N).D p)) - F0s (Scales.mt (Is N).P)‖ ≤
        C * ((Is N).P.gs / (rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p)) ^ 2 + Scales.mt (Is N).P) := by
  obtain ⟨Cb, hCb0, hCb⟩ := beta_comp_near
  obtain ⟨Ch, N₀, hH⟩ := hF_grad_sharp hI
  have hK0 : 0 ≤ ∑ a : Fin 7, ∑ b : Fin 7, ‖e2s a b‖ := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => norm_nonneg _))
  refine ⟨36 * (∑ a : Fin 7, ∑ b : Fin 7, ‖e2s a b‖) * Cb + 24 * (∑ a : Fin 7, ∑ b : Fin 7, ‖e2s a b‖) * |Ch|, N₀,
    by positivity, fun N hN p hr0 hr1 => ?_⟩
  exact near_pt Cb Ch hCb0 hCb (Is N) (hF N) (hI.L2_eq_L3 N) (hI.gs_eq N) (hH N hN) p hr0 hr1

end EinsteinSmallDiameter.Approx.BulkTorsion
