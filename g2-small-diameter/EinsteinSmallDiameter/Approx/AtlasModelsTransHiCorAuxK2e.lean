import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCorAuxK2d

/-!
# K2 (`trh_coinc_gen`): the main theorem `k2_main`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

set_option maxHeartbeats 800000 in
theorem k2_gen (I : ConstructionInput) (p₀ : BulkCover I.D) {s : ℝ} (m : FlatModel) {R : ℝ}
    (hm : TrhModel I.P (bulkProj I.D p₀) s m R) (hsc : TrhScale I s R) (E Ct : ℝ) (hE0 : 0 ≤ E) (hCt : 0 ≤ Ct)
    (hR2 : 2 ≤ R) (hX : Scales.mt I.P * s * (2 * R + 4) ^ 2 ≤ E) (hK : (Ct + 1) * E ≤ 1 / (16 * R))
    (hT : ∀ v ∈ m.Adm R, ∀ w ∈ m.Adm R, ∀ (h : Pihat) (ε : Fin 7 → Bool), TrhSign I.P h ε → ∀ t : ℝ,
      ‖trhAffL I.P s ε (trhDelta I.P s h (toE6 (bulkProj I.D p₀)) + t • E7.e 0) v w‖ ≤ 2 →
      ∀ U : Set E7, IsOpen U → Convex ℝ U → U ⊆ ball v (m.rad v) →
      (∀ x ∈ U, trhAff I.P s ε (trhDelta I.P s h (toE6 (bulkProj I.D p₀)) + t • E7.e 0) v w x ∈ ball w (m.rad w)) →
      ∀ x₀ ∈ U, ∀ a : ℝ, ∃ τ : E7 → E7, ContDiffOn ℝ 2 τ U ∧
        (∀ x ∈ U, bulkChartUp I (mdlCentre I p₀ s w) s (τ x - w) =
          h • bulkChartUp I (mdlCentre I p₀ s v) s (x - v)) ∧
        (∀ x, ∀ i : Fin 7, i ≠ 0 → E7.coord i (τ x) = E7.coord i (trhAff I.P s ε
          (trhDelta I.P s h (toE6 (bulkProj I.D p₀)) + t • E7.e 0) v w x)) ∧
        |E7.coord 0 (τ x₀) - a| ≤ Real.pi * I.P.gs / s ∧
        ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (fun x => τ x - trhAff I.P s ε
          (trhDelta I.P s h (toE6 (bulkProj I.D p₀)) + t • E7.e 0) v w x) x‖ ≤ Ct * E)
    (hcl : ∀ g ∈ inducedMaps I.P (bulkProj I.D p₀) s,
          ∀ p : E7, ‖p‖ ≤ R + 1 → ‖g.toFun p‖ ≤ R + 1 → g ∈ m.allowed)
    (εb : ℝ) (hε : 5 * (Ct + 2) * E ≤ εb)
    (v : E7) (hv : v ∈ m.Adm R) (w : E7) (hw : w ∈ m.Adm R) (p : E7) (hp : p ∈ ball v (m.rad v / 2))
    (q : E7) (hq : q ∈ ball w (m.rad w / 2))
    (hψ : mdlPsi I p₀ s m R v p = mdlPsi I p₀ s m R w q) :
    ∃ g ∈ m.allowed, ∃ τ : E7 → E7, τ p = q ∧
      (∀ p' ∈ ball p (min (m.rad v) (m.rad w) / 4), mdlPsi I p₀ s m R w (τ p') = mdlPsi I p₀ s m R v p') ∧
      holderENormOn 2 0 (ball p (min (m.rad v) (m.rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤
        ENNReal.ofReal εb := by
  have hs : 0 < s := hsc.pos
  have hR0 : 0 < R := by linarith
  obtain ⟨hrv0, hrv1⟩ := trh_rad_pos hR0 hv
  obtain ⟨hrw0, hrw1⟩ := trh_rad_pos hR0 hw
  have hpv : ‖p - v‖ < m.rad v / 2 := by rw [← dist_eq_norm]; exact mem_ball.1 hp
  have hqw : ‖q - w‖ < m.rad w / 2 := by rw [← dist_eq_norm]; exact mem_ball.1 hq
  have hpv0 : p - v ∈ ball (0 : E7) (m.rad v) := by rw [mem_ball_zero_iff]; linarith
  have hqw0 : q - w ∈ ball (0 : E7) (m.rad w) := by rw [mem_ball_zero_iff]; linarith
  have hvR : ‖v‖ ≤ R := hv.1
  have hwR : ‖w‖ ≤ R := hw.1
  have hpR : ‖p‖ ≤ R + 1 / 2 := by
    have : ‖p‖ ≤ ‖v‖ + ‖p - v‖ := by simpa using norm_add_le v (p - v)
    linarith
  have hqR : ‖q‖ ≤ R + 1 / 2 := by
    have : ‖q‖ ≤ ‖w‖ + ‖q - w‖ := by simpa using norm_add_le w (q - w)
    linarith
  -- the coincidence upstairs
  have hψ' : bulkMap I (bulkChartUp I (mdlCentre I p₀ s v) s (p - v)) =
      bulkMap I (bulkChartUp I (mdlCentre I p₀ s w) s (q - w)) := by
    have h := hψ
    simp only [mdlPsi, if_pos hv, if_pos hw] at h
    rw [acpt_sqBall_eq hrv0 (by linarith : ‖p - v‖ ≤ m.rad v),
      acpt_sqBall_eq hrw0 (by linarith : ‖q - w‖ ≤ m.rad w)] at h
    exact h
  obtain ⟨hd, hh⟩ := bulkMap_eq_iff I _ _ hψ'
  obtain ⟨kk, γ, hγ0, hγ1, hTS, hbase⟩ := trh_sign_exists I.P hd
  set ε := sgnV kk with hεdef
  have hoff := k2_base I p₀ m hm hsc hv hw hd ε hTS hpv0 hqw0 hh
  set δ₁ := trhDelta I.P s hd (toE6 (bulkProj I.D p₀)) with hδ₁
  set t : ℝ := E7.coord 0 q - E7.coord 0 (trhAff I.P s ε δ₁ v w p) with htdef
  have hℓp : trhAff I.P s ε (δ₁ + t • E7.e 0) v w p = q := by
    rw [k2_aff_shift]
    ext i
    by_cases hi : i = 0
    · subst hi; simp [htdef]
    · simp [hi, hoff i hi]
  -- size of the offset
  have hδc : E7.coord 0 δ₁ = 0 := trh_delta_coord0 _ _ _ _
  have hD1 : ‖trhAff I.P s ε δ₁ v w p - signIso ε p‖ ≤ 2 * R + 1 := by
    have h1 := k2_norm_le (trhAff I.P s ε δ₁ v w p - signIso ε p) (q - signIso ε p)
      (fun i hi => by simp only [map_sub]; rw [hoff i hi])
      (by simp [trh_aff_coord0, GroupAux.coord_signIso, hδc])
    have h2 : ‖q - signIso ε p‖ ≤ ‖q‖ + ‖p‖ := by
      have := norm_sub_le q (signIso ε p)
      rwa [LinearIsometryEquiv.norm_map] at this
    linarith
  have hmt := k2_mt_nonneg I.P
  have hvp : ‖v‖ ≤ R := hvR
  have hpR1 : ‖p‖ ≤ R + 1 := by linarith
  have hdev := trh_aff_dev I.P s ε δ₁ v w p
  rw [abs_of_pos hs] at hdev
  have hD2 : ‖δ₁‖ ≤ (2 * R + 1) + 4 * (Scales.mt I.P * s) * (R * (R + 1) + ‖δ₁‖ * (R + 1) + R * ‖δ₁‖ + R * (R + 1)) := by
    have e : δ₁ = (trhAff I.P s ε δ₁ v w p - signIso ε p) - (trhAff I.P s ε δ₁ v w p - (signIso ε p + δ₁)) := by abel
    have h1 := norm_sub_le (trhAff I.P s ε δ₁ v w p - signIso ε p) (trhAff I.P s ε δ₁ v w p - (signIso ε p + δ₁))
    rw [← e] at h1
    have hin : ‖v‖ * ‖p‖ + ‖δ₁‖ * ‖p‖ + ‖w‖ * ‖δ₁‖ + ‖w‖ * ‖p‖ ≤
        R * (R + 1) + ‖δ₁‖ * (R + 1) + R * ‖δ₁‖ + R * (R + 1) := by
      gcongr
    have h3 : 4 * Scales.mt I.P * s * (‖v‖ * ‖p‖ + ‖δ₁‖ * ‖p‖ + ‖w‖ * ‖δ₁‖ + ‖w‖ * ‖p‖) ≤
        4 * (Scales.mt I.P * s) * (R * (R + 1) + ‖δ₁‖ * (R + 1) + R * ‖δ₁‖ + R * (R + 1)) := by
      rw [mul_assoc 4 (Scales.mt I.P) s]
      exact mul_le_mul_of_nonneg_left hin (by positivity)
    linarith
  obtain ⟨hD3, hM2, hE1, hCE⟩ := k2_scal (Scales.mt I.P * s) E R ‖δ₁‖ Ct (by positivity) hE0 hCt hR2 hX hK
    (norm_nonneg _) hD2
  have hAx : ‖v‖ + ‖δ₁‖ + ‖w‖ ≤ R + ‖δ₁‖ + R → 4 * Scales.mt I.P * |s| * (‖v‖ + ‖δ₁‖ + ‖w‖) ≤ 2 * E := by
    intro hx
    rw [abs_of_pos hs]
    have : 4 * Scales.mt I.P * s * (‖v‖ + ‖δ₁‖ + ‖w‖) ≤ 4 * (Scales.mt I.P * s) * (R + ‖δ₁‖ + R) := by
      rw [mul_assoc 4 (Scales.mt I.P) s]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    linarith
  have hsum : ‖v‖ + ‖δ₁‖ + ‖w‖ ≤ R + ‖δ₁‖ + R := by linarith
  have hTe : ‖trhAffL I.P s ε δ₁ v w - (signIso ε).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 2 * E :=
    (trh_affL_dev I.P s ε δ₁ v w).trans (hAx hsum)
  have hTn : ‖trhAffL I.P s ε δ₁ v w‖ ≤ 1 + 2 * E := by
    have := trh_affL_norm I.P s ε δ₁ v w
    linarith [hAx hsum]
  have hTn2 : ‖trhAffL I.P s ε δ₁ v w‖ ≤ 2 := by linarith
  have hTT : trhAffL I.P s ε (δ₁ + t • E7.e 0) v w = trhAffL I.P s ε δ₁ v w := k2_affL_shift _ _ _ _ _ _ _
  -- the ball
  set r : ℝ := min (m.rad v) (m.rad w) / 4 with hrdef
  have hr0 : 0 < r := by rw [hrdef]; have := lt_min hrv0 hrw0; linarith
  have hrv4 : r ≤ m.rad v / 4 := by rw [hrdef]; have := min_le_left (m.rad v) (m.rad w); linarith
  have hrw4 : r ≤ m.rad w / 4 := by rw [hrdef]; have := min_le_right (m.rad v) (m.rad w); linarith
  have hUv : ball p r ⊆ ball v (m.rad v) := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have : ‖x - v‖ ≤ ‖x - p‖ + ‖p - v‖ := by simpa using norm_add_le (x - p) (p - v)
    linarith
  have hℓd : ∀ x, HasFDerivAt (trhAff I.P s ε (δ₁ + t • E7.e 0) v w) (trhAffL I.P s ε δ₁ v w) x := fun x => by
    have := trh_aff_hasFDerivAt I.P s ε (δ₁ + t • E7.e 0) v w x
    rwa [hTT] at this
  have hUw : ∀ x ∈ ball p r, trhAff I.P s ε (δ₁ + t • E7.e 0) v w x ∈ ball w (m.rad w) := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have h1 := k2_aff_lip _ _ hℓd x p
    rw [hℓp] at h1
    have h2 : ‖trhAff I.P s ε (δ₁ + t • E7.e 0) v w x - w‖ ≤
        ‖trhAff I.P s ε (δ₁ + t • E7.e 0) v w x - q‖ + ‖q - w‖ := by
      simpa using norm_add_le (trhAff I.P s ε (δ₁ + t • E7.e 0) v w x - q) (q - w)
    have h3 : ‖trhAffL I.P s ε δ₁ v w‖ * ‖x - p‖ ≤ 2 * r :=
      mul_le_mul hTn2 hx.le (norm_nonneg _) (by norm_num)
    linarith
  obtain ⟨τ, hτd, hid, hoffτ, hbr, hjet⟩ := hT v hv w hw hd ε hTS t
    (by rw [hTT]; exact hTn2) (ball p r) isOpen_ball (convex_ball _ _) hUv hUw p (mem_ball_self hr0) (E7.coord 0 q)
  have hτp : τ p = q := by
    refine k2_tau_p I (mdlCentre I p₀ s w) hs w (τ p) q (fun i hi => ?_) ?_ hbr
    · rw [hoffτ p i hi, hℓp]
    · rw [hid p (mem_ball_self hr0), hh]
  have hCnn : 0 ≤ Ct * E := mul_nonneg hCt hE0
  obtain ⟨hmv, hjets⟩ := k2_jets (ball p r) isOpen_ball (convex_ball _ _) τ
    (trhAff I.P s ε (δ₁ + t • E7.e 0) v w) (trhAffL I.P s ε δ₁ v w)
    (signIso ε).toContinuousLinearEquiv.toContinuousLinearMap hℓd hτd p q (mem_ball_self hr0) hτp hℓp r (Ct * E) (2 * E)
    (fun x hx => (mem_ball.1 hx).le.trans_eq' (by rw [dist_eq_norm]) |>.trans_eq rfl) (by rw [hrdef]; have := min_le_left (m.rad v) (m.rad w); linarith)
    hr0.le hCnn (fun x hx j hj1 hj2 => by simpa [mul_comm] using hjet x hx j hj1 hj2) hTe
  have hTc : ‖trhAffL I.P s ε δ₁ v w‖ + Ct * E ≤ 2 := by linarith
  obtain ⟨g, hgi, hgA, hgb⟩ := k2_induced I.P (bulkProj I.D p₀) hs hd kk γ hγ0 hγ1 hbase v w p q hoff
  have hgfun : ∀ x, g.toFun x = (signIso ε).toContinuousLinearEquiv.toContinuousLinearMap x +
      (q - (signIso ε).toContinuousLinearEquiv.toContinuousLinearMap p) := fun x => by
    show g.A x + g.b = _
    rw [hgA, hgb]
    rfl
  have hgp : g.toFun p = q := by rw [hgfun]; simp
  refine ⟨g, hcl g hgi p (by linarith) (by rw [hgp]; linarith), τ, hτp, ?_, ?_⟩
  · intro p' hp'
    have hp'1 : ‖p' - p‖ < r := by rw [← dist_eq_norm]; exact mem_ball.1 hp'
    have hp'v : ‖p' - v‖ ≤ m.rad v := by
      have : ‖p' - v‖ ≤ ‖p' - p‖ + ‖p - v‖ := by simpa using norm_add_le (p' - p) (p - v)
      linarith
    have hτq := hmv p' hp'
    have hτw : ‖τ p' - w‖ ≤ m.rad w := by
      have h1 : ‖τ p' - w‖ ≤ ‖τ p' - q‖ + ‖q - w‖ := by simpa using norm_add_le (τ p' - q) (q - w)
      have h2 := mul_le_mul_of_nonneg_right hTc hr0.le
      linarith
    simp only [mdlPsi, if_pos hv, if_pos hw]
    rw [acpt_sqBall_eq hrw0 hτw, acpt_sqBall_eq hrv0 hp'v, hid p' hp', bulkMap_invariant]
  · have hfun : (fun p' => τ p' - g.toFun p') = fun x => τ x -
        ((signIso ε).toContinuousLinearEquiv.toContinuousLinearMap x +
          (q - (signIso ε).toContinuousLinearEquiv.toContinuousLinearMap p)) := funext fun x => by rw [hgfun]
    rw [hfun]
    refine (ShellReduceAux7.holder_of_jets (j := 2) (B := Ct * E + 2 * E) (by positivity) (fun i hi x hx => hjets i hi x hx)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    nlinarith

theorem k2_main (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ (m : FlatModel) (R : ℝ),
        TrhModel (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) m R →
        2 ≤ R → R ≤ hiRX Sf k →
        (∀ g ∈ inducedMaps (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀),
          ∀ p : E7, ‖p‖ ≤ R + 1 → ‖g.toFun p‖ ≤ R + 1 → g ∈ m.allowed) →
      ∀ ε : ℝ, Cd * hiErr Sf k ≤ ε →
        ∀ v ∈ m.Adm R, ∀ w ∈ m.Adm R, ∀ p ∈ ball v (m.rad v / 2), ∀ q ∈ ball w (m.rad w / 2),
          hiPsi hI Sf k p₀ m R v p = hiPsi hI Sf k p₀ m R w q →
          ∃ g ∈ m.allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min (m.rad v) (m.rad w) / 4), hiPsi hI Sf k p₀ m R w (τ p') = hiPsi hI Sf k p₀ m R v p') ∧
            holderENormOn 2 0 (ball p (min (m.rad v) (m.rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤
              ENNReal.ofReal ε := by
  obtain ⟨N₁, Ct, hCt, hT⟩ := mdl_transition_t hI hF
  obtain ⟨N₂, htail⟩ := trh_tail hI (Ct + 1)
  refine ⟨max N₁ N₂, 5 * (Ct + 2), ?_⟩
  intro Sf hN k p₀ hreg m R hm hR2 hRX hcl ε hε
  obtain ⟨hsc, -, hX, -, -, hK⟩ := htail Sf ((le_max_right _ _).trans hN) k p₀ hreg R hR2 hRX
  exact fun v hv w hw p hp q hq hψ => k2_gen (Is (k + Sf.N₀)) p₀ m hm hsc (hiErr Sf k) Ct (hiErr_nonneg Sf k) hCt hR2 hX hK
    (hT Sf ((le_max_left _ _).trans hN) k p₀ hreg m R hm hR2 hRX) hcl ε hε v hv w hw p hp q hq hψ

end Approx
end EinsteinSmallDiameter
