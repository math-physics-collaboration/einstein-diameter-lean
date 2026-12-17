import EinsteinSmallDiameter.Approx.AtlasModelsNearTrivAux4

/-!
# Trivial model: lemma T3 (readings and weight).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- `C^0..C^3` bounds of the scaled raw reading. -/
theorem ntv_omega_bound {D : G2Datum} {c₀ A₀ : ℝ} {x : D.M} {Φ raw : E7 → D.M} (h : RawChart D c₀ A₀ x Φ raw)
    (hA : 0 < A₀) (j : ℕ) (hj : j ≤ 3) (q : E7) (hq : q ∈ ball (0 : E7) (2 * c₀)) :
    ‖iteratedFDeriv ℝ j (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) q‖ ≤ A₀ := by
  have hb := h.bound
  unfold holderENormOn at hb
  have h1 : (⨆ y ∈ ball (0 : E7) (2 * c₀), ‖iteratedFDeriv ℝ j (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) y‖ₑ)
      ≤ ENNReal.ofReal A₀ := by
    refine le_trans ?_ hb
    refine le_trans ?_ le_self_add
    exact Finset.single_le_sum (f := fun j => ⨆ y ∈ ball (0 : E7) (2 * c₀),
      ‖iteratedFDeriv ℝ j (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) y‖ₑ) (fun _ _ => bot_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have h2 := (le_iSup₂ (f := fun y (_ : y ∈ ball (0 : E7) (2 * c₀)) =>
    ‖iteratedFDeriv ℝ j (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) y‖ₑ) q hq).trans h1
  rw [← ofReal_norm] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hA.le).1 h2

/-- Bounds of the reading `h = lam³ ω − φ₀` on `B(0, c₀)`, and the identity of derivatives. -/
theorem ntv_h_iter {D : G2Datum} {c₀ A₀ : ℝ} {x : D.M} {Φ raw : E7 → D.M} (hr : RawChart D c₀ A₀ x Φ raw)
    (lam : ℝ) (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (q : E7) (hq : q ∈ ball (0 : E7) (2 * c₀)) :
    iteratedFDeriv ℝ j (fun y ↦ lam ^ 3 • ((D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ y) - stdPhi) q =
      lam ^ 3 • iteratedFDeriv ℝ j (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) q := by
  have hc3 : ContDiffAt ℝ j (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) q :=
    ((hr.c3.contDiffAt (isOpen_ball.mem_nhds hq)).of_le (by exact_mod_cast hj))
  have h1 : ContDiffAt ℝ j (fun y ↦ lam ^ 3 • ((D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ y)) q := hc3.const_smul _
  have h2 : ContDiffAt ℝ j (fun _ : E7 ↦ (stdPhi : Alt 3)) q := contDiffAt_const
  have := iteratedFDeriv_sub_apply (𝕜 := ℝ) h1 h2
  have e : (fun y ↦ lam ^ 3 • ((D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ y) - stdPhi) =
      (fun y ↦ lam ^ 3 • ((D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ y)) - fun _ => stdPhi := rfl
  rw [e, this, iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, sub_zero]
  exact iteratedFDeriv_const_smul_apply' hc3

theorem ntv_readwt_aux : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∃ Eb : ℝ, ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        ∀ E : ℝ, Eb ≤ E →
        ∀ v ∈ mdlTriv.Adm Rm, holderENormOn 1 α₀ (ball v (mdlTriv.rad v))
          (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading ((trivPsi At x (trivLam c₀ Smax)) v) D.φ p - stdPhi) ≤ ENNReal.ofReal E ∧
          ∀ p ∈ ball v (mdlTriv.rad v), |D.ρ ((trivPsi At x (trivLam c₀ Smax)) v p) / D.ρ x - mdlTriv.dInf p| ≤ E := by
  intro c₀ hc hc1 A₀ hA Smax hS
  have hα : α₀ ≤ 1 := by unfold α₀; norm_num
  refine ⟨4 * A₀ + ‖(stdPhi : Alt 3)‖ + Smax + 4, ?_⟩
  intro D C₀ At hraw x Rm hR1 hR2 E hE v hv
  set lam := trivLam c₀ Smax with hlam
  have hl0 : 0 < lam := ntv_lam_pos hc hS
  have hl1 : lam ≤ 1 := ntv_lam_le_one hc hc1 hS
  have hN := norm_nonneg (stdPhi : Alt 3)
  constructor
  · obtain ⟨raw, hr⟩ := hraw x
    have hρ := D.ρ_pos x
    set om : E7 → Alt 3 := fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p with hom
    set h : E7 → Alt 3 := fun y ↦ lam ^ 3 • om y - stdPhi with hh
    have hU : IsOpen {q : E7 | ‖lam • q‖ < c₀} :=
      isOpen_lt (continuous_norm.comp (continuous_const_smul lam)) continuous_const
    have hSU : ball v (mdlTriv.rad v) ⊆ {q : E7 | ‖lam • q‖ < c₀} := by
      intro p hp
      have := ntv_lam_norm hc hS (ntv_norm_full hR2 hv hp)
      show ‖lam • p‖ < c₀
      linarith
    have hcongr := ntv_holder_congr 1 α₀ (ball v (mdlTriv.rad v)) _ hU hSU
      (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading ((trivPsi At x lam) v) D.φ p - stdPhi) (fun p => h (lam • p))
      (fun q hq => by
        have hq' : ‖lam • q‖ < c₀ := hq
        show (D.ρ x)⁻¹ ^ 3 • chartReading (fun p => At.chart x (lam • p)) D.φ q - stdPhi = _
        rw [ntv_reading hr hc lam q hq', smul_comm])
    rw [hcongr]
    have hTsub : ball (0 : E7) c₀ ⊆ ball (0 : E7) (2 * c₀) := ball_subset_ball (by linarith)
    have hc3 : ContDiffOn ℝ 3 om (ball (0 : E7) (2 * c₀)) := hr.c3
    have hf2 : ContDiffOn ℝ 2 h (ball (0 : E7) c₀) :=
      (((hc3.mono hTsub).of_le (by norm_cast)).const_smul (lam ^ 3)).sub contDiffOn_const
    have hf1 : ContDiffOn ℝ (1 : ℕ) h (ball (0 : E7) c₀) := hf2.of_le (by norm_cast)
    have hdil := ntv_dil 1 α₀ lam hl0 hl1 (ball v (mdlTriv.rad v)) (ball (0 : E7) c₀) isOpen_ball
      (fun p hp => by
        rw [mem_ball, dist_zero_right]
        have := ntv_lam_norm hc hS (ntv_norm_full hR2 hv hp); linarith) h hf1
    refine hdil.trans ?_
    have hl3 : lam ^ 3 ≤ 1 := pow_le_one₀ hl0.le hl1
    have hl3' : 0 ≤ lam ^ 3 := by positivity
    have hHB := ntv_HB α₀ hα (ball (0 : E7) c₀) isOpen_ball (convex_ball _ _)
      (fun a ha b hb => by
        rw [mem_ball, dist_zero_right] at ha hb
        calc dist a b ≤ ‖a‖ + ‖b‖ := dist_le_norm_add_norm a b
          _ ≤ 2 := by linarith) h hf2 (A₀ + ‖(stdPhi : Alt 3)‖) A₀ A₀ hA.le
      (fun q hq => by
        have hq2 := hTsub hq
        have hb := ntv_omega_bound hr hA 0 (by norm_num) q hq2
        rw [norm_iteratedFDeriv_zero] at hb
        show ‖lam ^ 3 • om q - stdPhi‖ ≤ _
        calc ‖lam ^ 3 • om q - stdPhi‖ ≤ ‖lam ^ 3 • om q‖ + ‖(stdPhi : Alt 3)‖ := norm_sub_le _ _
          _ ≤ A₀ + ‖(stdPhi : Alt 3)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl3']
            nlinarith [norm_nonneg (om q)])
      (fun q hq => by
        have hq2 := hTsub hq
        have := ntv_h_iter hr lam 1 (by norm_num) le_rfl q hq2
        have hb := ntv_omega_bound hr hA 1 (by norm_num) q hq2
        show ‖iteratedFDeriv ℝ 1 h q‖ ≤ A₀
        rw [hh, hom, this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl3']
        nlinarith [norm_nonneg (iteratedFDeriv ℝ 1 (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) q)])
      (fun q hq => by
        have hq2 := hTsub hq
        have := ntv_h_iter hr lam 2 (by norm_num) (by norm_num) q hq2
        have hb := ntv_omega_bound hr hA 2 (by norm_num) q hq2
        show ‖iteratedFDeriv ℝ 2 h q‖ ≤ A₀
        rw [hh, hom, this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl3']
        nlinarith [norm_nonneg (iteratedFDeriv ℝ 2 (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) q)])
    refine hHB.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith
  · intro p hp
    have hρ := D.ρ_pos x
    have hpn := ntv_norm_full hR2 hv hp
    have hp' : lam • p ∈ ball (0 : E7) c₀ := by
      rw [mem_ball, dist_zero_right]; have := ntv_lam_norm hc hS hpn; linarith
    have hcmp := At.rho_compare x (lam • p) hp'
    have hr1 : 1 / 2 ≤ D.ρ (At.chart x (lam • p)) / D.ρ x := by
      rw [le_div_iff₀ hρ]; linarith [hcmp.1]
    have hr2 : D.ρ (At.chart x (lam • p)) / D.ρ x ≤ 2 := by
      rw [div_le_iff₀ hρ]; linarith [hcmp.2]
    have hd0 : 0 ≤ mdlTriv.dInf p := by rw [ntv_dInf]; exact infDist_nonneg
    have hd1 : mdlTriv.dInf p ≤ ‖p‖ + 1 := by rw [ntv_dInf]; exact ntv_infDist_le p
    show |D.ρ (At.chart x (lam • p)) / D.ρ x - mdlTriv.dInf p| ≤ E
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg p]

end Approx
end EinsteinSmallDiameter
