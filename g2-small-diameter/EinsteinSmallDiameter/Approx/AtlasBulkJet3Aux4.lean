import EinsteinSmallDiameter.Approx.AtlasBulkJet3Aux3

/-!
# Order 3 for the `z`-primitives `aInt` (derived from the order-2 bound of `Ipr` by one coordinate step)
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.Jet3
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CE Assembly.Potentials
open EinsteinSmallDiameter.Approx.BulkTorsion

/-- `D^{n+1}G` from the coordinate derivatives: `‖D^{n+1}G(Y)‖ ≤ 3B` if `‖D^n(∂_aG)(Y)‖ ≤ B` for the three coordinates. -/
theorem iter_succ_coord (G : E3a → ℝ) (Y : E3a) (hG : ContDiffAt ℝ ∞ G Y) (n : ℕ) (B : ℝ)
    (h : ∀ a : Fin 3, ‖iteratedFDeriv ℝ n (fun Z => fderiv ℝ G Z (ev3 a)) Y‖ ≤ B) :
    ‖iteratedFDeriv ℝ (n + 1) G Y‖ ≤ 3 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 0)
  let Lc : Fin 3 → ℝ →L[ℝ] (E3a →L[ℝ] ℝ) := fun a =>
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj a : E3a →L[ℝ] ℝ)
  have hLc : ∀ a, ‖Lc a‖ ≤ 1 := fun a => by
    show ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj a : E3a →L[ℝ] ℝ)‖ ≤ 1
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have h1 : ‖(EuclideanSpace.proj a : E3a →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun X => ?_)
      simpa using PiLp.norm_apply_le X a
    calc ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖(EuclideanSpace.proj a : E3a →L[ℝ] ℝ)‖ ≤ 1 * 1 :=
          mul_le_mul ContinuousLinearMap.norm_id_le h1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hfd : fderiv ℝ G = fun Z => ∑ a : Fin 3, Lc a (fderiv ℝ G Z (ev3 a)) := by
    funext Z
    ext V
    rw [clm_E3v (fderiv ℝ G Z) V]
    simp [Lc, Fin.sum_univ_three, mul_comm]
  have hga : ∀ a : Fin 3, ContDiffAt ℝ ∞ (fun Z => fderiv ℝ G Z (ev3 a)) Y := fun a =>
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have e1 : ‖iteratedFDeriv ℝ (n + 1) G Y‖ = ‖iteratedFDeriv ℝ n (fderiv ℝ G) Y‖ :=
    (norm_iteratedFDeriv_fderiv).symm
  rw [e1, hfd]
  have hc : ∀ a : Fin 3, ContDiffAt ℝ n (fun Z => Lc a (fderiv ℝ G Z (ev3 a))) Y := fun a =>
    ((Lc a).contDiff.contDiffAt.comp Y (hga a)).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_fun_sum_apply (fun a _ => hc a)]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
      ‖iteratedFDeriv ℝ n (fun Z => Lc a (fderiv ℝ G Z (ev3 a))) Y‖ ≤ B := fun a _ => by
    have := (Lc a).norm_iteratedFDeriv_comp_left (hga a) (n := n) (N := ∞) (by exact_mod_cast le_top)
    refine this.trans ?_
    calc ‖Lc a‖ * ‖iteratedFDeriv ℝ n (fun Z => fderiv ℝ G Z (ev3 a)) Y‖ ≤ 1 * B :=
          mul_le_mul (hLc a) (h a) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
  simp

/-- Order-3 bound of the primitive of a periodic mean-zero function. -/
theorem Ipr_iter_bound3 {g : E3a → ℝ} {T : ℝ} (hg : PerZ g T) (hT : 0 < T) {Y : E3a}
    (hY : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0) (B0 B1 B2 B3 : ℝ)
    (hb0 : ∀ t, ‖iteratedFDeriv ℝ 0 g (mk3 (Y 0) (Y 1) t)‖ ≤ B0)
    (hb1 : ∀ t, ‖iteratedFDeriv ℝ 1 g (mk3 (Y 0) (Y 1) t)‖ ≤ B1)
    (hb2 : ∀ t, ‖iteratedFDeriv ℝ 2 g (mk3 (Y 0) (Y 1) t)‖ ≤ B2)
    (hb3 : ∀ t, ‖iteratedFDeriv ℝ 3 g (mk3 (Y 0) (Y 1) t)‖ ≤ B3) :
    ‖iteratedFDeriv ℝ 0 (Ipr g) Y‖ ≤ T * B0 ∧ ‖iteratedFDeriv ℝ 1 (Ipr g) Y‖ ≤ 3 * (B0 + T * B1) ∧
      ‖iteratedFDeriv ℝ 2 (Ipr g) Y‖ ≤ 9 * (B1 + T * B2) ∧
      ‖iteratedFDeriv ℝ 3 (Ipr g) Y‖ ≤ 27 * (B2 + T * B3) := by
  have h012 := Ipr_iter_bound hg hT hY B0 B1 B2 hb0 hb1 hb2
  refine ⟨h012.1, h012.2.1, h012.2.2, ?_⟩
  have hB2 : 0 ≤ B2 := (norm_nonneg _).trans (hb2 0)
  have hB3 : 0 ≤ B3 := (norm_nonneg _).trans (hb3 0)
  have hcd : ContDiffAt ℝ ∞ (Ipr g) Y := (contDiffOn_Ipr hg).contDiffAt (isOpen_axisFree.mem_nhds hY)
  have := iter_succ_coord (Ipr g) Y hcd 2 (9 * (B2 + T * B3)) (fun a => ?_)
  · linarith
  by_cases ha : a = 2
  · subst ha
    have hev : (fun Z => fderiv ℝ (Ipr g) Z (ev3 2)) =ᶠ[nhds Y] g := by
      filter_upwards [isOpen_axisFree.mem_nhds hY] with Z hZ
      exact fderiv_Ipr_z hg hZ
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev 2).self_of_nhds]
    have := hb2 (Y 2)
    rw [mk3_self] at this
    nlinarith [mul_nonneg hT.le hB3]
  · have hev : (fun Z => fderiv ℝ (Ipr g) Z (ev3 a)) =ᶠ[nhds Y] Ipr (fun Z => fderiv ℝ g Z (ev3 a)) := by
      filter_upwards [isOpen_axisFree.mem_nhds hY] with Z hZ
      exact fderiv_Ipr_xy hg hZ a ha
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev 2).self_of_nhds]
    have hdg := hg.deriv a
    have hk : ∀ k t, ‖iteratedFDeriv ℝ k (fun Z => fderiv ℝ g Z (ev3 a)) (mk3 (Y 0) (Y 1) t)‖ ≤
        ‖iteratedFDeriv ℝ (k + 1) g (mk3 (Y 0) (Y 1) t)‖ := fun k t => by
      have h1 := iter_fderiv_apply_le g ((contDiffAt_of_PerZ hg (axisFree_mk3 hY t)).fderiv_right (m := ∞) (by simp)) (ev3 a) k
      rw [norm_ev3, one_mul] at h1
      exact h1
    have := (Ipr_iter_bound hdg hT hY B1 B2 B3 (fun t => (hk 0 t).trans (hb1 t)) (fun t => (hk 1 t).trans (hb2 t))
      (fun t => (hk 2 t).trans (hb3 t))).2.2
    exact this

theorem aInt_iter_bound3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (Y : E3a), P.LT / 2 ≤ rhoAx Y →
    ∀ i : Fin 3, i ≠ 2 → ∀ j ≤ 3,
    ‖iteratedFDeriv ℝ j (aInt P (ev3 i)) Y‖ ≤
      C * Scales.ε P * (1 / P.LT) ^ j * Real.exp (-Real.pi * rhoAx Y / P.LT) := by
  obtain ⟨C, hC0, hC⟩ := hCh_iter_bound
  refine ⟨81 * C, by positivity, fun P Y hY i hi j hj => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set κ : ℝ := 1 / P.LT with hκ
  have hκ0 : 0 < κ := by positivity
  set E : ℝ := Real.exp (-Real.pi * rhoAx Y / P.LT) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hρY : 0 < rhoAx Y := by linarith
  have hYax : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0 := by
    intro h; unfold rhoAx at hρY; rw [h, Real.sqrt_zero] at hρY; exact lt_irrefl _ hρY
  have hrho : ∀ t, rhoAx (mk3 (Y 0) (Y 1) t) = rhoAx Y := fun t => by simp [rhoAx, mk3]
  set g : E3a → ℝ := fun Z => fderiv ℝ (hCh P) Z (ev3 i) with hg
  have hgP : PerZ g (2 * P.LT) := (PerZ_hCh P).deriv i
  have hfd : ∀ Z : E3a, Z 0 ^ 2 + Z 1 ^ 2 ≠ 0 → ContDiffAt ℝ ∞ (fderiv ℝ (hCh P)) Z := fun Z hZ =>
    (contDiffAt_hCh P hZ).fderiv_right (m := ∞) (by simp)
  have hbk : ∀ k ≤ 3, ∀ t, ‖iteratedFDeriv ℝ k g (mk3 (Y 0) (Y 1) t)‖ ≤ C * Scales.ε P * κ ^ (k + 1) * E := by
    intro k hk t
    have hZax := axisFree_mk3 hYax t
    have h1 := iter_fderiv_apply_le (hCh P) (hfd _ hZax) (ev3 i) k
    rw [norm_ev3, one_mul] at h1
    refine h1.trans ?_
    have := hC P (mk3 (Y 0) (Y 1) t) (by rw [hrho]; exact hY) (k + 1) (by omega)
    rwa [hrho] at this
  have hb := Ipr_iter_bound3 hgP (by positivity : 0 < 2 * P.LT) hYax _ _ _ _ (hbk 0 (by norm_num)) (hbk 1 (by norm_num))
    (hbk 2 (by norm_num)) (hbk 3 le_rfl)
  have hLκ : P.LT * κ = 1 := by rw [hκ]; field_simp
  have hnn : 0 ≤ C * Scales.ε P * E := by positivity
  show ‖iteratedFDeriv ℝ j (Ipr g) Y‖ ≤ _
  interval_cases j
  · refine hb.1.trans ?_
    have : 2 * P.LT * (C * Scales.ε P * κ ^ (0 + 1) * E) = 2 * (C * Scales.ε P * E) := by
      have : P.LT * κ = 1 := hLκ
      calc 2 * P.LT * (C * Scales.ε P * κ ^ (0 + 1) * E) = 2 * (P.LT * κ) * (C * Scales.ε P * E) := by ring
        _ = _ := by rw [hLκ]; ring
    rw [this]; nlinarith
  · refine hb.2.1.trans ?_
    have : 3 * (C * Scales.ε P * κ ^ (0 + 1) * E + 2 * P.LT * (C * Scales.ε P * κ ^ (1 + 1) * E)) =
        9 * (C * Scales.ε P * E) * κ := by
      calc _ = 3 * (C * Scales.ε P * E) * κ * (1 + 2 * (P.LT * κ)) := by ring
        _ = _ := by rw [hLκ]; ring
    rw [this]
    have : 0 ≤ C * Scales.ε P * E * κ := by positivity
    nlinarith
  · refine hb.2.2.1.trans ?_
    have : 9 * (C * Scales.ε P * κ ^ (1 + 1) * E + 2 * P.LT * (C * Scales.ε P * κ ^ (2 + 1) * E)) =
        27 * (C * Scales.ε P * E) * κ ^ 2 := by
      calc _ = 9 * (C * Scales.ε P * E) * κ ^ 2 * (1 + 2 * (P.LT * κ)) := by ring
        _ = _ := by rw [hLκ]; ring
    rw [this]
    have : 0 ≤ C * Scales.ε P * E * κ ^ 2 := by positivity
    nlinarith
  · refine hb.2.2.2.trans ?_
    have : 27 * (C * Scales.ε P * κ ^ (2 + 1) * E + 2 * P.LT * (C * Scales.ε P * κ ^ (3 + 1) * E)) =
        81 * (C * Scales.ε P * E) * κ ^ 3 := by
      calc _ = 27 * (C * Scales.ε P * E) * κ ^ 3 * (1 + 2 * (P.LT * κ)) := by ring
        _ = _ := by rw [hLκ]; ring
    rw [this]
    have : 0 ≤ C * Scales.ε P * E * κ ^ 3 := by positivity
    nlinarith


end EinsteinSmallDiameter.Approx.Jet3
