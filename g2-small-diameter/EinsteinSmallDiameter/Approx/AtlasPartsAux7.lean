import EinsteinSmallDiameter.Approx.AtlasPartsAux5
import EinsteinSmallDiameter.Approx.AtlasPartsAux3

open Metric Set
open scoped NNReal ENNReal ContDiff

namespace EinsteinSmallDiameter
namespace Existence
namespace AtlasPartsAux7

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem apa7_holder_neg (k : ℕ) (α : ℝ≥0) (s : Set E7) (f : E7 → W) :
    holderENormOn k α s (fun x => -f x) = holderENormOn k α s f := by
  unfold holderENormOn
  have hit : ∀ j x, ‖iteratedFDeriv ℝ j (fun x => -f x) x‖ₑ = ‖iteratedFDeriv ℝ j f x‖ₑ := by
    intro j x
    have e : (fun x => -f x) = -f := rfl
    rw [e, iteratedFDeriv_neg_apply, enorm_neg]
  have hit' : ∀ x y, edist (((s.domRestrict (iteratedFDeriv ℝ k (fun x => -f x))) x : _))
      ((s.domRestrict (iteratedFDeriv ℝ k (fun x => -f x))) y) =
      edist ((s.domRestrict (iteratedFDeriv ℝ k f)) x) ((s.domRestrict (iteratedFDeriv ℝ k f)) y) := by
    intro x y
    have e : (fun x => -f x) = -f := rfl
    simp only [Set.domRestrict, e, iteratedFDeriv_neg_apply, edist_neg_neg]
  simp only [hit]
  congr 1
  exact eHolderNorm_congr_edist α hit'

theorem apa7_holder_smul_abs (k : ℕ) (α : ℝ≥0) (s : Set E7) (f : E7 → W) (c : ℝ) :
    holderENormOn k α s (fun x => c • f x) ≤ ENNReal.ofReal |c| * holderENormOn k α s f := by
  rcases lt_trichotomy c 0 with h | h | h
  · have h1 := Approx.apa_holder_smul k α s (fun x => -f x) (c := -c) (by linarith)
    rw [apa7_holder_neg] at h1
    have e : (fun x => c • f x) = (-c) • (fun x => -f x) := by
      funext x; simp
    rw [e, abs_of_neg h]
    exact h1
  · subst h
    have : (fun x => (0 : ℝ) • f x) = fun _ => (0 : W) := by funext x; simp
    rw [this, Approx.apa_holder_zero]
    simp
  · have h1 := Approx.apa_holder_smul k α s f (c := c) h
    rw [abs_of_pos h]
    exact h1

theorem apa7_holder23 (s : Set E7) (f : E7 → W) :
    holderENormOn 2 0 s f ≤ 3 * holderENormOn 3 0 s f := by
  have hsum : (∑ j ∈ Finset.range 3, ⨆ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ₑ) ≤ holderENormOn 3 0 s f := by
    unfold holderENormOn
    refine le_trans ?_ le_self_add
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by norm_num))
  have hH : eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ 2 f)) ≤
      2 * ⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ₑ := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
    have hx' : ‖iteratedFDeriv ℝ 2 f x‖ₑ ≤ ⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ₑ :=
      le_iSup₂ (f := fun x _ => ‖iteratedFDeriv ℝ 2 f x‖ₑ) x hx
    have hy' : ‖iteratedFDeriv ℝ 2 f y‖ₑ ≤ ⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ₑ :=
      le_iSup₂ (f := fun x _ => ‖iteratedFDeriv ℝ 2 f x‖ₑ) y hy
    calc edist (iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ 2 f y)
        ≤ ‖iteratedFDeriv ℝ 2 f x‖ₑ + ‖iteratedFDeriv ℝ 2 f y‖ₑ := by
          rw [edist_eq_enorm_sub]; exact enorm_sub_le
      _ ≤ _ + _ := add_le_add hx' hy'
      _ = _ := by rw [two_mul]
  have h2 : (⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ₑ) ≤ ∑ j ∈ Finset.range 3, ⨆ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ₑ := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact le_add_self
  have e2 : holderENormOn 2 0 s f = (∑ j ∈ Finset.range 3, ⨆ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ₑ) +
      eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ 2 f)) := rfl
  rw [e2]
  generalize (∑ j ∈ Finset.range 3, ⨆ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ₑ) = S at *
  generalize (⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ₑ) = a2 at *
  generalize eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ 2 f)) = h at *
  calc S + h ≤ S + 2 * S := by gcongr; exact hH.trans (by gcongr)
    _ = 3 * S := by ring
    _ ≤ 3 * holderENormOn 3 0 s f := by gcongr

/-- Rescaling a frame (local copy of `Assembly.scaleEquiv`, avoiding the heavy import). -/
noncomputable def apa7ScaleEquiv (A : E7 ≃L[ℝ] E7) {c : ℝ} (hc : 0 < c) : E7 ≃L[ℝ] E7 :=
  A.trans (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 c hc.ne'))

theorem apa7_pullAlt_scale {k : ℕ} (A : E7 ≃L[ℝ] E7) {c : ℝ} (hc : 0 < c) (ξ : Alt k) :
    pullAlt (apa7ScaleEquiv A hc : E7 →L[ℝ] E7) ξ = c ^ k • pullAlt (A : E7 →L[ℝ] E7) ξ := by
  ext v
  simp only [pullAlt_apply, ContinuousLinearEquiv.coe_coe, apa7ScaleEquiv]
  have := ξ.toContinuousMultilinearMap.map_smul_univ (fun _ => c) (fun i => A (v i))
  simpa using this

theorem apa7_Theta_smul_cube {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : 0 < c) :
    Theta (c ^ 3 • w) = c ^ 4 • Theta w := by
  obtain ⟨A, rfl⟩ := hw
  have h : c ^ 3 • pullAlt (A : E7 →L[ℝ] E7) stdPhi =
      pullAlt (apa7ScaleEquiv A hc : E7 →L[ℝ] E7) stdPhi := by
    rw [apa7_pullAlt_scale]
  rw [h, Theta_eq_pullAlt, Theta_eq_pullAlt, apa7_pullAlt_scale]

end AtlasPartsAux7

namespace AtlasPartsAux7b
open AtlasPartsAux7

theorem apa7_read_id (D : E7 →L[ℝ] E7) (hD : D.IsInvertible) {w1 w2 : Alt 3} (h1 : IsPositive w1)
    (h2 : IsPositive w2) (τ : ℝ) {s : ℝ} (hs : 0 < s) :
    s⁻¹ ^ 4 • (τ • Theta w1 - τ • Theta w2).compContinuousLinearMap D =
      τ • (Theta (s⁻¹ ^ 3 • w1.compContinuousLinearMap D) -
        Theta (s⁻¹ ^ 3 • w2.compContinuousLinearMap D)) := by
  obtain ⟨B, hB⟩ := hD
  subst hB
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  have e1 : ∀ w : Alt 3, w.compContinuousLinearMap (B : E7 →L[ℝ] E7) =
      pullAlt (B : E7 →L[ℝ] E7) w := fun w => rfl
  have e2 : ∀ w : Alt 4, w.compContinuousLinearMap (B : E7 →L[ℝ] E7) =
      pullAlt (B : E7 →L[ℝ] E7) w := fun w => rfl
  have p1 : IsPositive (pullAlt (B : E7 →L[ℝ] E7) w1) := csAux_isPositive_pullAlt h1 B
  have p2 : IsPositive (pullAlt (B : E7 →L[ℝ] E7) w2) := csAux_isPositive_pullAlt h2 B
  simp only [e1, e2]
  rw [apa7_Theta_smul_cube p1 hs', apa7_Theta_smul_cube p2 hs', Theta_pullAlt h1 B, Theta_pullAlt h2 B]
  ext v
  simp [pullAlt]
  ring

/-- Same as `apa7_read_id`, with the scaled readings named (`X`, `Y`). -/
theorem apa7_read_id' (D : E7 →L[ℝ] E7) (hD : D.IsInvertible) {w1 w2 : Alt 3} (h1 : IsPositive w1)
    (h2 : IsPositive w2) (τ : ℝ) {s : ℝ} (hs : 0 < s) {X Y : Alt 3}
    (hX : X = s⁻¹ ^ 3 • w1.compContinuousLinearMap D) (hY : Y = s⁻¹ ^ 3 • w2.compContinuousLinearMap D) :
    s⁻¹ ^ 4 • (τ • Theta w1 - τ • Theta w2).compContinuousLinearMap D = τ • (Theta X - Theta Y) := by
  subst hX hY
  exact apa7_read_id D hD h1 h2 τ hs

end AtlasPartsAux7b
end Existence
end EinsteinSmallDiameter
