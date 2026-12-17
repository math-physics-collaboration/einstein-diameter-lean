import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux6

/-!
# Abstract versions of `sblc_margin` and `sblc_chi_chart`

Both follow from the bounds of `sblc_rY_chart` for the real function `f = g_s r_Y ∘ Φ`:
* `sblcx_margin_abs`: first-exit argument along a segment (mean value inequality);
* `sblcx_chi_abs`: `χ_c ∘ Φ = Hn(f/r_c)`, composition (`sblcx_step_comp`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace SblcAux

open Construction Existence Nil ShellReduceAux

theorem sblcx_margin_abs {ρ Kr s : ℝ} (hρ : 0 < ρ) (hKr : 0 ≤ Kr) (hs : s ≤ 2 * ρ) {f : E7 → ℝ}
    (hcont : ContinuousOn f (ball 0 1))
    (hdiff : ∀ p ∈ ball (0 : E7) 1, ρ / 2 ≤ f p → DifferentiableAt ℝ f p)
    (hder : ∀ p ∈ ball (0 : E7) 1, ρ / 2 ≤ f p → ‖fderiv ℝ f p‖ ≤ Kr * s)
    {p p' : E7} (hp : p ∈ ball (0 : E7) 1) (hp' : p' ∈ ball (0 : E7) 1) (hfp : ρ ≤ f p)
    (hd : ‖p' - p‖ < 1 / (16 * (Kr + 1))) : 7 * ρ / 8 ≤ f p' := by
  by_contra hlt
  push Not at hlt
  set γ : ℝ → E7 := fun t ↦ p + t • (p' - p) with hγ
  have hγmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : E7) 1 := fun t ht ↦
    (convex_ball (0 : E7) 1).add_smul_sub_mem hp hp' ht
  set φ : ℝ → ℝ := fun t ↦ f (γ t) with hφ
  have hγc : Continuous γ := by simp only [hγ]; fun_prop
  have hφc : ContinuousOn φ (Icc 0 1) := hcont.comp hγc.continuousOn hγmem
  set S : Set ℝ := Icc (0 : ℝ) 1 ∩ φ ⁻¹' Iic (7 * ρ / 8) with hS
  have hSc : IsClosed S := hφc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simp [hφ, hγ]; exact hlt.le⟩
  have hSne : S.Nonempty := ⟨1, h1S⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  set t₁ := sInf S with ht₁
  have ht₁S : t₁ ∈ S := hSc.csInf_mem hSne hSbdd
  have h0 : φ 0 = f p := by simp [hφ, hγ]
  have ht₁0 : 0 < t₁ := by
    rcases ht₁S.1.1.eq_or_lt with h | h
    · exfalso
      have h7 : φ t₁ ≤ 7 * ρ / 8 := ht₁S.2
      rw [← h, h0] at h7
      linarith
    · exact h
  have hbelow : ∀ t ∈ Ico (0 : ℝ) t₁, 7 * ρ / 8 < φ t := by
    intro t ht
    by_contra hc
    push Not at hc
    have : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₁S.1.2⟩, hc⟩
    have := csInf_le hSbdd this
    linarith [ht.2]
  have hIcc : Icc (0 : ℝ) t₁ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht₁S.1.2
  have hderiv : ∀ t ∈ Ico (0 : ℝ) t₁, HasDerivWithinAt φ (fderiv ℝ f (γ t) (p' - p)) (Ici t) t := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₁S.1.2⟩
    have hfd : DifferentiableAt ℝ f (γ t) :=
      hdiff _ (hγmem t ht01) (by have := hbelow t ht; simp only [hφ] at this; linarith)
    have hg : HasDerivAt γ (p' - p) t := by
      simp only [hγ]
      simpa using ((hasDerivAt_id t).smul_const (p' - p)).const_add p
    exact (hfd.hasFDerivAt.comp_hasDerivAt t hg).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) t₁, ‖fderiv ℝ f (γ t) (p' - p)‖ ≤ 2 * Kr * ρ * ‖p' - p‖ := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₁S.1.2⟩
    have hge : ρ / 2 ≤ f (γ t) := by have := hbelow t ht; simp only [hφ] at this; linarith
    calc ‖fderiv ℝ f (γ t) (p' - p)‖ ≤ ‖fderiv ℝ f (γ t)‖ * ‖p' - p‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Kr * s) * ‖p' - p‖ := by
          gcongr
          exact hder _ (hγmem t ht01) hge
      _ ≤ 2 * Kr * ρ * ‖p' - p‖ := by
          have : Kr * s ≤ Kr * (2 * ρ) := mul_le_mul_of_nonneg_left hs hKr
          nlinarith [norm_nonneg (p' - p)]
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment (hφc.mono hIcc) hderiv hbound t₁
    ⟨ht₁0.le, le_rfl⟩
  rw [Real.norm_eq_abs] at hmv
  have hpos : 0 < Kr + 1 := by linarith
  have hc1 : 2 * Kr * ρ * ‖p' - p‖ * (t₁ - 0) ≤ 2 * Kr * ρ * (1 / (16 * (Kr + 1))) := by
    have ht1 : t₁ - 0 ≤ 1 := by linarith [ht₁S.1.2]
    have h2 : 2 * Kr * ρ * ‖p' - p‖ ≤ 2 * Kr * ρ * (1 / (16 * (Kr + 1))) := by gcongr
    have h3 : 0 ≤ 2 * Kr * ρ * ‖p' - p‖ := by positivity
    nlinarith
  have hc2 : 2 * Kr * ρ * (1 / (16 * (Kr + 1))) < ρ / 8 := by
    have : 2 * Kr * ρ * (1 / (16 * (Kr + 1))) = ρ / 8 * (Kr / (Kr + 1)) := by field_simp; ring
    rw [this]
    have : Kr / (Kr + 1) < 1 := by rw [div_lt_one hpos]; linarith
    nlinarith
  have h7 : φ t₁ ≤ 7 * ρ / 8 := ht₁S.2
  have habs := abs_lt.1 (lt_of_le_of_lt (hmv.trans hc1) hc2)
  rw [h0] at habs
  linarith [habs.1]

theorem sblcx_chi_abs : ∃ Kf : ℝ → ℝ, (∀ k, 0 ≤ Kf k) ∧ ∀ {ρ Kr s : ℝ}, 0 < ρ → 0 < s → s ≤ 2 * ρ → 0 ≤ Kr →
    ∀ {f χ : E7 → ℝ}, (∀ v ∈ ball (0 : E7) 1, χ v = Hn (f v / ρ)) → ContinuousOn f (ball 0 1) →
    (∀ p ∈ ball (0 : E7) 1, ρ / 2 ≤ f p → ContDiffAt ℝ 4 f p) →
    (∀ p ∈ ball (0 : E7) 1, f p ≤ 2 * ρ) →
    (∀ p ∈ ball (0 : E7) 1, ρ / 2 ≤ f p → ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ‖iteratedFDeriv ℝ m f p‖ ≤ Kr * s) →
    ∀ p ∈ ball (0 : E7) 1, ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ‖iteratedFDeriv ℝ m χ p‖ ≤ Kf Kr * (s / ρ) := by
  obtain ⟨C, hC0, hC⟩ := Hn_jets
  refine ⟨fun k ↦ 48 * C * (max 2 (2 * k)) ^ 3 * |k|, fun k ↦ by positivity, ?_⟩
  intro ρ Kr s hρ hs0 hs hKr f χ hχ hcont hsm hbd hder p hp m hm1 hm4
  by_cases hfp : f p < ρ
  · -- `χ` vanishes near `p`
    have hN : IsOpen (ball (0 : E7) 1 ∩ {v | f v < ρ}) :=
      hcont.isOpen_inter_preimage isOpen_ball isOpen_Iio
    have hev : χ =ᶠ[nhds p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hN.mem_nhds ⟨hp, hfp⟩] with v hv
      rw [hχ v hv.1]
      unfold Hn
      exact Real.smoothTransition.zero_of_nonpos (by
        have : f v / ρ < 1 := by rw [div_lt_one hρ]; exact hv.2
        linarith)
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply, norm_zero]
    positivity
  · push Not at hfp
    set W : Set E7 := ball (0 : E7) 1 ∩ {v | ρ / 2 < f v} with hW
    have hWo : IsOpen W := hcont.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    have hpW : p ∈ W := ⟨hp, by show ρ / 2 < f p; linarith⟩
    set w : E7 → ℝ := fun v ↦ f v / ρ with hw
    have hwe : w = fun v ↦ ρ⁻¹ • f v := by funext v; simp [hw, div_eq_inv_mul]
    have hw4 : ContDiffOn ℝ 4 w W := fun v hv ↦
      (((hsm v hv.1 hv.2.le).const_smul ρ⁻¹).congr_of_eventuallyEq
        (by rw [hwe]) ).contDiffWithinAt
    have hw0 : ∀ v ∈ W, |w v| ≤ 2 := by
      intro v hv
      have h1 := hbd v hv.1
      have h2 : ρ / 2 < f v := hv.2
      rw [abs_le]
      simp only [hw]
      constructor
      · have : 0 ≤ f v / ρ := div_nonneg (by linarith) hρ.le
        linarith
      · rw [div_le_iff₀ hρ]; linarith
    have hσ : ∀ v ∈ W, ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ‖iteratedFDeriv ℝ i w v‖ ≤ Kr * (s / ρ) := by
      intro v hv i hi1 hi4
      have hcd : ContDiffAt ℝ i f v := (hsm v hv.1 hv.2.le).of_le (by exact_mod_cast hi4)
      rw [hwe, iteratedFDeriv_const_smul_apply' (a := ρ⁻¹) hcd, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ρ⁻¹ * ‖iteratedFDeriv ℝ i f v‖ ≤ ρ⁻¹ * (Kr * s) := by
            gcongr; exact hder v hv.1 hv.2.le i hi1 hi4
        _ = Kr * (s / ρ) := by field_simp
    have hstep := sblcx_step_comp hWo Hn_contDiff hC hw4 hw0 hσ p hpW m hm1 hm4
    have hχW : χ =ᶠ[nhds p] fun v ↦ Hn (w v) := by
      filter_upwards [hWo.mem_nhds hpW] with v hv using hχ v hv.1
    rw [(hχW.iteratedFDeriv ℝ m).eq_of_nhds]
    refine hstep.trans ?_
    have hσ2 : Kr * (s / ρ) ≤ 2 * Kr := by
      have : s / ρ ≤ 2 := by rw [div_le_iff₀ hρ]; linarith
      nlinarith
    have hD : max (max 2 (Kr * (s / ρ))) 1 ≤ max 2 (2 * Kr) := by
      refine max_le (max_le (le_max_left _ _) (hσ2.trans (le_max_right _ _))) ?_
      exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
    have hD3 : (max (max 2 (Kr * (s / ρ))) 1) ^ 3 ≤ (max 2 (2 * Kr)) ^ 3 := pow_le_pow_left₀ (by positivity) hD 3
    show _ ≤ (48 * C * (max 2 (2 * Kr)) ^ 3 * |Kr|) * (s / ρ)
    rw [abs_of_nonneg hKr]
    have : 8 * (6 * C * (max (max 2 (Kr * (s / ρ))) 1) ^ 3) * (Kr * (s / ρ)) ≤
        8 * (6 * C * (max 2 (2 * Kr)) ^ 3) * (Kr * (s / ρ)) := by gcongr
    refine this.trans (le_of_eq ?_)
    ring

end SblcAux
end Approx
end EinsteinSmallDiameter
