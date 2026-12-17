import EinsteinSmallDiameter.Approx.AtlasModelsTransHi
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiBounds
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiGroup
import EinsteinSmallDiameter.Approx.AtlasCptAux1
import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.Approx.VolumeBulk

/-!
# K1 (`trh_compat_gen`): helper lemmas

* `k1_norm_of_coord0`: a vector with vanishing coordinates `i ≠ 0` has norm `|coord 0|`.
* `k1_jets`: generic jet bookkeeping: from the jets of `τ − ℓ` (`ℓ` affine-like with derivative `T`) to the jets of `τ − id`.
* `k1_compat_gen`: the statement of `trh_compat_gen`, proved from `mdl_transition` with `h = 1`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

theorem k1_norm_of_coord0 (y : E7) (h : ∀ i : Fin 7, i ≠ 0 → E7.coord i y = 0) :
    ‖y‖ = |E7.coord 0 y| := by
  have h2 := E7.norm_sq_eq y
  rw [Fin.sum_univ_succ] at h2
  have h0 : ∑ i : Fin 6, E7.coord i.succ y * E7.coord i.succ y = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h i.succ (Fin.succ_ne_zero i)]; ring
  rw [h0, add_zero] at h2
  have h3 : ‖y‖ ^ 2 = |E7.coord 0 y| ^ 2 := by rw [h2, sq_abs]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 h3

theorem k1_signIso_false (x : E7) : signIso (fun _ => false) x = x := by
  ext i
  rw [GroupAux.coord_signIso]
  simp [GroupAux.sgn]

theorem k1_jets (U : Set E7) (hUo : IsOpen U) (hUc : Convex ℝ U) (τ ℓ : E7 → E7) (T : E7 →L[ℝ] E7)
    (hℓc : ContDiff ℝ 2 ℓ) (hℓ : ∀ x, HasFDerivAt ℓ T x) (hτ : ContDiffOn ℝ 2 τ U)
    (x₀ : E7) (hx₀ : x₀ ∈ U) (r a C e0 e1 B : ℝ) (hr : ∀ x ∈ U, ‖x - x₀‖ ≤ r) (hC : 0 ≤ C)
    (hb : ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (fun x => τ x - ℓ x) x‖ ≤ C)
    (ha : ‖τ x₀ - ℓ x₀‖ ≤ a) (he0 : ∀ x ∈ U, ‖ℓ x - x‖ ≤ e0) (he1 : ‖T - ContinuousLinearMap.id ℝ E7‖ ≤ e1)
    (hB0 : a + C * r + e0 ≤ B) (hB1 : C + e1 ≤ B) (hB2 : C ≤ B) :
    (∀ x ∈ U, ‖τ x - ℓ x‖ ≤ a + C * r) ∧
    ∀ i ≤ 2, ∀ x ∈ U, ‖iteratedFDeriv ℝ i (fun x => τ x - x) x‖ ≤ B := by
  have hGd : ∀ x ∈ U, ContDiffAt ℝ 2 (fun x => τ x - ℓ x) x := fun x hx =>
    ((hτ.contDiffAt (hUo.mem_nhds hx))).sub hℓc.contDiffAt
  have hAd : ContDiff ℝ 2 (fun x => ℓ x - x) := hℓc.sub contDiff_id
  have hGfd : ∀ x ∈ U, ‖fderiv ℝ (fun x => τ x - ℓ x) x‖ ≤ C := by
    intro x hx
    have h1 := hb x hx 1 le_rfl (by norm_num)
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fun x => τ x - ℓ x)) (x := x),
      norm_iteratedFDeriv_fderiv]
    exact h1
  have hG : ∀ x ∈ U, ‖τ x - ℓ x‖ ≤ a + C * r := by
    intro x hx
    have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun x => τ x - ℓ x)
      (fun y hy => (hGd y hy).differentiableAt (by norm_num)) hGfd hUc hx₀ hx
    have hmul : C * ‖x - x₀‖ ≤ C * r := mul_le_mul_of_nonneg_left (hr x hx) hC
    calc ‖τ x - ℓ x‖ = ‖(τ x - ℓ x) - (τ x₀ - ℓ x₀) + (τ x₀ - ℓ x₀)‖ := by rw [sub_add_cancel]
      _ ≤ ‖(τ x - ℓ x) - (τ x₀ - ℓ x₀)‖ + ‖τ x₀ - ℓ x₀‖ := norm_add_le _ _
      _ ≤ C * ‖x - x₀‖ + a := add_le_add hm ha
      _ ≤ a + C * r := by linarith
  refine ⟨hG, fun i hi x hx => ?_⟩
  have hF : (fun x => τ x - x) = (fun x => τ x - ℓ x) + (fun x => ℓ x - x) := by
    funext y; simp
  have hAfd : fderiv ℝ (fun x => ℓ x - x) = fun _ => T - ContinuousLinearMap.id ℝ E7 := by
    funext y
    exact ((hℓ y).sub (hasFDerivAt_id y)).fderiv
  interval_cases i
  · rw [norm_iteratedFDeriv_zero]
    have e : τ x - x = (τ x - ℓ x) + (ℓ x - x) := by abel
    rw [e]
    calc _ ≤ ‖τ x - ℓ x‖ + ‖ℓ x - x‖ := norm_add_le _ _
      _ ≤ B := by linarith [hG x hx, he0 x hx]
  · rw [hF, iteratedFDeriv_add_apply (i := 1) ((hGd x hx).of_le (by norm_num)) (hAd.contDiffAt.of_le (by norm_num))]
    have h1 : ‖iteratedFDeriv ℝ 1 (fun x => ℓ x - x) x‖ ≤ e1 := by
      rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0), norm_iteratedFDeriv_zero, hAfd]
      exact he1
    calc _ ≤ ‖iteratedFDeriv ℝ 1 (fun x => τ x - ℓ x) x‖ + ‖iteratedFDeriv ℝ 1 (fun x => ℓ x - x) x‖ :=
          norm_add_le _ _
      _ ≤ B := by linarith [hb x hx 1 le_rfl (by norm_num)]
  · rw [hF, iteratedFDeriv_add_apply (i := 2) (hGd x hx) hAd.contDiffAt]
    have h1 : iteratedFDeriv ℝ 2 (fun x => ℓ x - x) x = 0 := by
      have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun x => ℓ x - x) (x := x) (n := 1)
      rw [hAfd, iteratedFDeriv_const_of_ne (by norm_num)] at this
      exact norm_eq_zero.1 (by simpa using this.symm)
    rw [h1, add_zero]
    exact (hb x hx 2 (by norm_num) le_rfl).trans hB2

theorem k1_mt_nonneg (P : Params) : 0 ≤ Scales.mt P := by
  unfold Scales.mt
  have := P.L2_pos; have := P.L3_pos; have := P.LT_pos
  positivity

set_option maxHeartbeats 800000 in
/-- **K1** `trh_compat_gen` (statement identical to the lemma). -/
theorem k1_compat_gen (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (N₁ : ℕ) (Cc : ℝ), ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ (m : FlatModel) (R : ℝ),
        TrhModel (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) m R →
        2 ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cc * hiErr Sf k ≤ ε → ChartCompat (hiPsi hI Sf k p₀ m R) m R ε := by
  obtain ⟨N₁, Ct, hCt, H⟩ := mdl_transition hI hF
  obtain ⟨N₁', htail⟩ := trh_tail hI (Ct + 8)
  refine ⟨max N₁ N₁', 5 * (Ct + 6), ?_⟩
  intro Sf hN k p₀ hreg m R hm hR2 hRX ε hε v hv w hw p hp
  obtain ⟨hsc, -, hmt, -, hgs, hK⟩ := htail Sf ((le_max_right _ _).trans hN) k p₀ hreg R hR2 hRX
  have hN1 : N₁ ≤ Sf.N₀ := (le_max_left _ _).trans hN
  set P := (Is (k + Sf.N₀)).P with hP
  set s := hiS hI Sf k p₀ with hs
  set E := hiErr Sf k with hE
  have hs0 : 0 < s := hsc.pos
  have hgs0 : 0 < P.gs := P.gs_pos
  have hE0 : 0 < E := lt_of_lt_of_le (div_pos hgs0 hs0) hgs
  have hR0 : 0 < R := by linarith
  have hm0 : 0 ≤ Scales.mt P := k1_mt_nonneg P
  have hms : 0 ≤ Scales.mt P * s := mul_nonneg hm0 hs0.le
  have hmsE : Scales.mt P * s * (2 * R + 4) ^ 2 ≤ E := hmt
  have hKE : (Ct + 8) * E ≤ 1 / (16 * R) := hK
  have hrad0 : ∀ u ∈ m.Adm R, 0 < m.rad u ∧ m.rad u ≤ 1 := fun u hu => trh_rad_pos hR0 hu
  have hrad : ∀ u ∈ m.Adm R, 8 * ((Ct + 8) * E) ≤ m.rad u := by
    intro u hu
    have h1 : 1 / (2 * R) ≤ m.rad u := by
      unfold FlatModel.rad
      refine le_min ?_ ?_
      · rw [div_le_one (by positivity)]; linarith
      · have := hu.2
        have e : 1 / (2 * R) = (1 / R) / 2 := by field_simp
        rw [e]; linarith
    have h2 : 1 ≤ m.rad u * (2 * R) := (div_le_iff₀ (by positivity)).1 h1
    have h3 : (Ct + 8) * E * (16 * R) ≤ 1 := (le_div_iff₀ (by positivity)).1 hKE
    have h4 : R * (8 * ((Ct + 8) * E)) ≤ R * m.rad u := by nlinarith
    exact le_of_mul_le_mul_left h4 hR0
  have hCE : Ct * E ≤ (Ct + 8) * E := by nlinarith
  have hE_le : ∀ u ∈ m.Adm R, 64 * E ≤ m.rad u := by
    intro u hu
    have := hrad u hu
    nlinarith
  have hE1 : E ≤ 1 / 64 := by
    have := hE_le v hv; have := (hrad0 v hv).2; linarith
  have hbd : ∀ Y, Y ≤ 2 * (2 * R + 4) ^ 2 → Scales.mt P * s * Y ≤ 2 * E := fun Y hY => by
    calc _ ≤ Scales.mt P * s * (2 * (2 * R + 4) ^ 2) := mul_le_mul_of_nonneg_left hY hms
      _ = 2 * (Scales.mt P * s * (2 * R + 4) ^ 2) := by ring
      _ ≤ 2 * E := by linarith
  have hvR : ‖v‖ ≤ R := hv.1
  have hwR : ‖w‖ ≤ R := hw.1
  have hv0 := hrad0 v hv
  have hw0 := hrad0 w hw
  set rv := m.rad v with hrv
  set rw' := m.rad w with hrw
  set r := min rv rw' / 4 with hr
  have hr0 : 0 < r := div_pos (lt_min hv0.1 hw0.1) (by norm_num)
  have hrv4 : r ≤ rv / 4 := by have := min_le_left rv rw'; rw [hr]; linarith
  have hrw4 : r ≤ rw' / 4 := by have := min_le_right rv rw'; rw [hr]; linarith
  have hr1 : r ≤ 1 := by linarith [hv0.2]
  have hp1 : ‖p - v‖ < rv / 2 := by have := hp.1; rwa [mem_ball_iff_norm] at this
  have hp2 : ‖p - w‖ < rw' / 2 := by have := hp.2; rwa [mem_ball_iff_norm] at this
  have hxv : ∀ x ∈ ball p r, ‖x - v‖ ≤ 3 / 4 * rv := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have := norm_sub_le_norm_sub_add_norm_sub x p v
    linarith
  have hxw : ∀ x ∈ ball p r, ‖x - w‖ ≤ 3 / 4 * rw' := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have := norm_sub_le_norm_sub_add_norm_sub x p w
    linarith
  have hxR : ∀ x ∈ ball p r, ‖x‖ ≤ R + 1 := by
    intro x hx
    have h1 := hxv x hx
    have h2 : ‖x‖ ≤ ‖x - v‖ + ‖v‖ := by
      have := norm_add_le (x - v) v
      simpa using this
    linarith [hv0.2]
  -- the base transition
  have hδ : trhDelta P s 1 (toE6 (bulkProj (Is (k + Sf.N₀)).D p₀)) = 0 := trh_delta_one _ _ _
  have H' := H Sf hN1 k p₀ hreg m R hm hR2 hRX v hv w hw 1 (fun _ => false) (trh_sign_one P)
  rw [hδ] at H'
  have hid : (signIso (fun _ => false)).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E7 := by
    exact ContinuousLinearMap.ext fun x => k1_signIso_false x
  have hLdev : ‖trhAffL P s (fun _ => false) 0 v w - ContinuousLinearMap.id ℝ E7‖ ≤ 2 * E := by
    have := trh_affL_dev P s (fun _ => false) 0 v w
    rw [hid, abs_of_pos hs0, norm_zero] at this
    refine this.trans ?_
    calc _ = Scales.mt P * s * (4 * (‖v‖ + 0 + ‖w‖)) := by ring
      _ ≤ 2 * E := hbd _ (by nlinarith)
  have hLn : ‖trhAffL P s (fun _ => false) 0 v w‖ ≤ 2 := by
    have : ‖trhAffL P s (fun _ => false) 0 v w‖ ≤
        ‖trhAffL P s (fun _ => false) 0 v w - ContinuousLinearMap.id ℝ E7‖ + ‖ContinuousLinearMap.id ℝ E7‖ := by
      have := norm_add_le (trhAffL P s (fun _ => false) 0 v w - ContinuousLinearMap.id ℝ E7)
        (ContinuousLinearMap.id ℝ E7)
      simpa using this
    have h2 : ‖ContinuousLinearMap.id ℝ E7‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  have hAdev : ∀ x ∈ ball p r, ‖trhAff P s (fun _ => false) 0 v w x - x‖ ≤ 2 * E := by
    intro x hx
    have := trh_aff_dev P s (fun _ => false) 0 v w x
    rw [k1_signIso_false, add_zero, abs_of_pos hs0, norm_zero] at this
    refine this.trans ?_
    have hx1 := hxR x hx
    have h1 : ‖v‖ * ‖x‖ ≤ R * (R + 1) := mul_le_mul hvR hx1 (norm_nonneg _) hR0.le
    have h2 : ‖w‖ * ‖x‖ ≤ R * (R + 1) := mul_le_mul hwR hx1 (norm_nonneg _) hR0.le
    calc _ = Scales.mt P * s * (4 * (‖v‖ * ‖x‖ + 0 * ‖x‖ + ‖w‖ * 0 + ‖w‖ * ‖x‖)) := by ring
      _ ≤ 2 * E := hbd _ (by nlinarith)
  have hUv : ball p r ⊆ ball v rv := by
    intro x hx
    rw [mem_ball_iff_norm]
    linarith [hxv x hx, hv0.1]
  have hUw : ∀ x ∈ ball p r, trhAff P s (fun _ => false) 0 v w x ∈ ball w rw' := by
    intro x hx
    rw [mem_ball_iff_norm]
    have h1 := hAdev x hx
    have h2 := hxw x hx
    have h3 := norm_sub_le_norm_sub_add_norm_sub (trhAff P s (fun _ => false) 0 v w x) x w
    have h4 := hE_le w hw
    linarith [hw0.1]
  obtain ⟨τ, hτc, hid', hoff, hcirc, hder⟩ := H' hLn (ball p r) isOpen_ball (convex_ball _ _) hUv hUw p
    (mem_ball_self hr0) (E7.coord 0 p)
  -- order 0 at p
  have hℓ0 : E7.coord 0 (trhAff P s (fun _ => false) 0 v w p) = E7.coord 0 p := by
    rw [trh_aff_coord0]; simp [GroupAux.sgn]
  have hG0 : ‖τ p - trhAff P s (fun _ => false) 0 v w p‖ ≤ 4 * E := by
    rw [k1_norm_of_coord0]
    · have : E7.coord 0 (τ p - trhAff P s (fun _ => false) 0 v w p) = E7.coord 0 (τ p) - E7.coord 0 p := by
        rw [map_sub, hℓ0]
      rw [this]
      refine hcirc.trans ?_
      have : Real.pi * P.gs / s = Real.pi * (P.gs / s) := by ring
      rw [this]
      exact mul_le_mul Real.pi_le_four hgs (div_nonneg hgs0.le hs0.le) (by norm_num)
    · intro i hi
      rw [map_sub, hoff p i hi, sub_self]
  have hjets := k1_jets (ball p r) isOpen_ball (convex_ball _ _) τ (trhAff P s (fun _ => false) 0 v w)
    (trhAffL P s (fun _ => false) 0 v w) (trh_aff_contDiff _ _ _ _ _ _) (trh_aff_hasFDerivAt _ _ _ _ _ _)
    hτc p (mem_ball_self hr0) r (4 * E) (Ct * E) (2 * E) (2 * E) ((Ct + 6) * E)
    (fun x hx => by have := mem_ball_iff_norm.1 hx; linarith) (mul_nonneg hCt hE0.le)
    hder hG0 hAdev hLdev (by nlinarith [mul_nonneg (mul_nonneg hCt hE0.le) (sub_nonneg.2 hr1)]) (by nlinarith) (by nlinarith)
  obtain ⟨hGx, hJ⟩ := hjets
  have hτw : ∀ x ∈ ball p r, ‖τ x - w‖ ≤ rw' := by
    intro x hx
    have h1 := hGx x hx
    have h2 := hAdev x hx
    have h3 := hxw x hx
    have h4 := hE_le w hw
    have h5 := hrad w hw
    have h6 := norm_sub_le_norm_sub_add_norm_sub (τ x) (trhAff P s (fun _ => false) 0 v w x) w
    have h7 := norm_sub_le_norm_sub_add_norm_sub (trhAff P s (fun _ => false) 0 v w x) x w
    have h8 : Ct * E * r ≤ Ct * E := by nlinarith [mul_nonneg hCt hE0.le]
    nlinarith
  refine ⟨τ, ?_, ?_, hτc⟩
  · intro x hx
    have e1 : sqBall (m.rad w) (τ x - w) = τ x - w := acpt_sqBall_eq hw0.1 (hτw x hx)
    have e2 : sqBall (m.rad v) (x - v) = x - v :=
      acpt_sqBall_eq hv0.1 ((hxv x hx).trans (by linarith [hv0.1]))
    have e3 := (congrArg (bulkMap (Is (k + Sf.N₀))) (hid' x hx)).trans (bulkMap_invariant _ 1 _)
    simp only [hiPsi, mdlPsi, if_pos hw, if_pos hv, e1, e2]
    exact e3
  · refine (ShellReduceAux7.holder_of_jets (j := 2) (B := (Ct + 6) * E) (by positivity) (fun i hi x hx => hJ i hi x hx)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((2 : ℕ) : ℝ) + 3 = 5 := by norm_num
    rw [this]
    nlinarith

end Approx
end EinsteinSmallDiameter
