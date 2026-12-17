import EinsteinSmallDiameter.Approx.AtlasTransGenericAux1
import EinsteinSmallDiameter.Approx.AtlasTransGenericAux3
import EinsteinSmallDiameter.Approx.AtlasRawGenericAux1

/-!
# Transitions between raw charts: assembly of `transition_of_rawChart` (R2)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `C²,α` norm on a ball of radius `≤ 1` from the jets `D^j`, `j ≤ 3`, bounded by `B`. -/
theorem atg_holder2_of_jets {α : ℝ≥0} (hα : α ≤ 1) {c : E7} {r : ℝ} (hr : r ≤ 1) {f : E7 → E7} {B : ℝ}
    (hB : 0 ≤ B) (hf : ContDiffOn ℝ 3 f (ball c r))
    (h : ∀ j ≤ 3, ∀ x ∈ ball c r, ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    holderENormOn 2 α (ball c r) f ≤ ENNReal.ofReal (5 * B) := by
  have hO : IsOpen (ball c r) := isOpen_ball
  have hd2 : DifferentiableOn ℝ (iteratedFDeriv ℝ 2 f) (ball c r) := by
    intro x hx
    exact ((hf.contDiffAt (hO.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := 2) (by norm_num)).differentiableWithinAt
  have hH := eHolderNorm_le_two_mul_sup_fderiv (α := α) hα (c := c) (r := r) hr hd2
  have hS3 : (⨆ x ∈ ball c r, ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) x‖ₑ) ≤ ENNReal.ofReal B := by
    refine iSup₂_le fun x hx => ?_
    have h' := norm_fderiv_iteratedFDeriv (𝕜 := ℝ) (f := f) (x := x) (n := 2)
    have e : ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) x‖ₑ = ‖iteratedFDeriv ℝ 3 f x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, h']
    rw [e, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h 3 le_rfl x hx)
  have hS : ∀ j ∈ Finset.range 3, (⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ j f x‖ₑ) ≤ ENNReal.ofReal B := by
    intro j hj
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h j (by simp at hj; omega) x hx)
  have e2 : holderENormOn 2 α (ball c r) f =
      (∑ j ∈ Finset.range 3, ⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ j f x‖ₑ) +
      eHolderNorm α ((ball c r).domRestrict (iteratedFDeriv ℝ 2 f)) := rfl
  rw [e2]
  calc _ ≤ ∑ _j ∈ Finset.range 3, ENNReal.ofReal B + 2 * ENNReal.ofReal B :=
        add_le_add (Finset.sum_le_sum hS) (hH.trans (by gcongr))
    _ = ENNReal.ofReal (5 * B) := by
        rw [Finset.sum_const, Finset.card_range, ENNReal.ofReal_mul (by norm_num)]
        simp only [nsmul_eq_mul, Nat.cast_ofNat, ENNReal.ofReal_ofNat]
        rw [← add_mul]
        norm_num

/-- **Lemma T4** (`raw_lift` is a hypothesis). -/
theorem transition_of_rawChart' (c₀ A : ℝ) (α : ℝ≥0) (hα : α ≤ 1) (hc : 0 < c₀) (hc1 : c₀ < 1) (hA : 0 < A)
    (hlift : ∃ r' > 0, ∀ (D : G2Datum) (x y : D.M) (Φx Φy rx ry : E7 → D.M),
      RawChart D c₀ A x Φx rx → RawChart D c₀ A y Φy ry →
      D.ρ x / 2 ≤ D.ρ y → D.ρ y ≤ 2 * D.ρ x →
      ∀ p' : E7, ‖p'‖ ≤ 3 / 2 * c₀ → rx p' = y →
      ∃ τ' : E7 → E7, τ' p' = 0 ∧ ContDiffOn ℝ ∞ τ' (ball p' r') ∧
        ∀ q ∈ ball p' r', τ' q ∈ ball (0 : E7) (c₀ / 2) ∧ ry (τ' q) = rx q) :
    ∃ r₁ > 0, ∃ CT : ℝ, ∀ (D : G2Datum) (x y : D.M) (Φx Φy rx ry : E7 → D.M),
      RawChart D c₀ A x Φx rx → RawChart D c₀ A y Φy ry →
      D.ρ x / 2 ≤ D.ρ y → D.ρ y ≤ 2 * D.ρ x →
      ∀ p ∈ ball (0 : E7) c₀, Φx p = y →
      ∃ τ : E7 → E7, τ p = 0 ∧ (∀ q ∈ ball p r₁, τ q ∈ ball (0 : E7) (c₀ / 2) ∧ Φy (τ q) = Φx q) ∧
        holderENormOn 2 α (ball p r₁) τ ≤ ENNReal.ofReal CT ∧ ContDiffOn ℝ 2 τ (ball p r₁) := by
  obtain ⟨r', hr', hlift'⟩ := hlift
  obtain ⟨L, hL1, hLj, hLlip⟩ := sqBall_jets' c₀ hc
  obtain ⟨C3, hC3⟩ := raw_lift_jets' c₀ A hc hA
  have hL0 : 0 < L := by linarith
  set r2 : ℝ := min r' c₀ with hr2
  have hr2pos : 0 < r2 := lt_min hr' hc
  set r₁ : ℝ := min 1 (r2 / L) with hr₁
  have hr₁pos : 0 < r₁ := lt_min one_pos (div_pos hr2pos hL0)
  set Cx : ℝ := max c₀ (max C3 0) with hCx
  set Dd : ℝ := max L 1 with hDd
  have hDd1 : 1 ≤ Dd := le_max_right _ _
  have hCx0 : 0 ≤ Cx := le_trans hc.le (le_max_left _ _)
  set B : ℝ := 6 * Cx * Dd ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨r₁, hr₁pos, 5 * B, ?_⟩
  intro D x y Φx Φy rx ry hx hy hρ1 hρ2 p hp hpy
  have hpn : ‖p‖ < c₀ := by rwa [mem_ball_zero_iff] at hp
  have hsp : sqBall c₀ p = p := acpt_sqBall_eq hc hpn.le
  have hrxp : rx p = y := by rw [← hpy, hx.eq p, hsp]
  obtain ⟨τ', hτ0, hτs, hτp⟩ := hlift' D x y Φx Φy rx ry hx hy hρ1 hρ2 p (by linarith) hrxp
  set V : Set E7 := ball p r2 with hV
  have hVo : IsOpen V := isOpen_ball
  have hVsub : V ⊆ ball p r' := ball_subset_ball (min_le_left _ _)
  have hVb : V ⊆ ball 0 (2 * c₀) := by
    intro q hq
    rw [mem_ball_iff_norm] at hq
    rw [mem_ball_zero_iff]
    have h1 : r2 ≤ c₀ := min_le_right _ _
    calc ‖q‖ = ‖(q - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖q - p‖ + ‖p‖ := norm_add_le _ _
      _ < 2 * c₀ := by linarith
  have hτV : ContDiffOn ℝ ∞ τ' V := hτs.mono hVsub
  have hjets : ∀ j, 1 ≤ j → j ≤ 3 → ∀ q ∈ V, ‖iteratedFDeriv ℝ j τ' q‖ ≤ C3 :=
    hC3 D x y Φx Φy rx ry V τ' hx hy hρ1 hρ2 hVo hVb hτV
      (fun q hq => by
        have := (hτp q (hVsub hq)).1
        rw [mem_ball_zero_iff] at this ⊢; linarith)
      (fun q hq => (hτp q (hVsub hq)).2) 
  set W : Set E7 := ball p r₁ with hW
  have hWo : IsOpen W := isOpen_ball
  have hWV : Set.MapsTo (fun q => sqBall c₀ q) W V := by
    intro q hq
    rw [hW, mem_ball_iff_norm] at hq
    rw [hV, mem_ball_iff_norm]
    have h1 : ‖sqBall c₀ q - p‖ ≤ L * ‖q - p‖ := by
      have := hLlip q p
      rwa [hsp] at this
    have h2 : r₁ ≤ r2 / L := min_le_right _ _
    calc ‖sqBall c₀ q - p‖ ≤ L * ‖q - p‖ := h1
      _ < L * r₁ := by gcongr
      _ ≤ L * (r2 / L) := by gcongr
      _ = r2 := by field_simp
  have hsqd : ContDiff ℝ ∞ (fun v : E7 => sqBall c₀ v) := acpt_sqBall_contDiff c₀
  have hτc : ContDiffOn ℝ ∞ (fun q => τ' (sqBall c₀ q)) W :=
    hτV.comp hsqd.contDiffOn hWV
  have hjet : ∀ n ≤ 3, ∀ q ∈ W, ‖iteratedFDeriv ℝ n (fun q => τ' (sqBall c₀ q)) q‖ ≤ B := by
    intro n hn q hq
    have hq2 := hWV hq
    have hfac : ((n.factorial : ℕ) : ℝ) ≤ 6 := by
      interval_cases n <;> norm_num [Nat.factorial]
    have hmain := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := τ') (f := fun v : E7 => sqBall c₀ v)
      (n := n) (s := W) (t := V) (x := q) (N := 3) (C := Cx) (D := Dd)
      (hτV.of_le (by simp)) (hsqd.contDiffOn.of_le (by simp)) (by exact_mod_cast hn)
      hVo.uniqueDiffOn hWo.uniqueDiffOn hWV hq
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen i hVo hq2]
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0
          rw [norm_iteratedFDeriv_zero]
          have := (hτp _ (hVsub hq2)).1
          rw [mem_ball_zero_iff] at this
          exact (this.le.trans (by linarith)).trans (le_max_left _ _)
        · exact (hjets i h0 (hi.trans hn) _ hq2).trans ((le_max_left C3 0).trans (le_max_right c₀ _)))
      (fun i h1 hi => by
        rw [iteratedFDerivWithin_of_isOpen i hWo hq]
        have := hLj i (by omega) q
        refine this.trans ?_
        calc L ≤ Dd := le_max_left _ _
          _ = Dd ^ 1 := (pow_one _).symm
          _ ≤ Dd ^ i := pow_le_pow_right₀ hDd1 h1)
    rw [iteratedFDerivWithin_of_isOpen n hWo hq] at hmain
    refine hmain.trans ?_
    calc ((n.factorial : ℕ) : ℝ) * Cx * Dd ^ n ≤ 6 * Cx * Dd ^ 3 := by
          gcongr
    _ = B := rfl
  refine ⟨fun q => τ' (sqBall c₀ q), ?_, ?_, ?_, ?_⟩
  · show τ' (sqBall c₀ p) = 0
    rw [hsp]; exact hτ0
  · intro q hq
    have hq2 := hWV hq
    have h1 := hτp _ (hVsub hq2)
    refine ⟨h1.1, ?_⟩
    have hz : ‖τ' (sqBall c₀ q)‖ ≤ c₀ := by
      have := h1.1
      rw [mem_ball_zero_iff] at this; linarith
    show Φy (τ' (sqBall c₀ q)) = Φx q
    rw [hy.eq, acpt_sqBall_eq hc hz, h1.2, hx.eq q]
  · exact atg_holder2_of_jets hα (by exact min_le_left _ _) hB0 (hτc.of_le (by simp)) hjet
  · exact hτc.of_le (by simp)

end Approx
end EinsteinSmallDiameter
