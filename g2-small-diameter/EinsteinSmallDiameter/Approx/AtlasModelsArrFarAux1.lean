import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC1

/-!
# Array readings, far part, part 1: smallness composition to order 3

`arrF_comp_small3`: the order-3 analogue of `hiC_comp_small` (Faà di Bruno after rescaling: `g(a₀ + z) − g a₀ = G(z/η)`,
`G w = g(a₀ + η w) − g a₀`, whose derivatives of order `i ≥ 1` on the unit ball are `≤ η^i C_i`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

theorem arrF_iter_sub_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E7 → V} {x : E7} {i : ℕ}
    (hi : i ≠ 0) (hf : ContDiffAt ℝ i f x) (c : V) :
    iteratedFDeriv ℝ i (fun q => f q - c) x = iteratedFDeriv ℝ i f x := by
  have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) hf (contDiffAt_const (c := c))
  have h2 : iteratedFDeriv ℝ i (fun _ : E7 => c) x = 0 := by
    rw [iteratedFDeriv_const_of_ne hi]; rfl
  rw [h2, sub_zero] at h
  exact h

/-- **Smallness composition, orders `≤ 3`.** If `‖a − a₀‖ ≤ η ≤ 1` and `‖Dⁱa‖ ≤ η` (`1 ≤ i ≤ 3`) on an open `U`, then
`g ∘ a − g a₀` is `C³` with all jets of order `≤ 3` bounded by `C η`, `C` depending on `g, a₀` only. -/
theorem arrF_comp_small3 {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : X → W} (hg : ContDiff ℝ ∞ g) (a₀ : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set E7}, IsOpen U → ∀ {a : E7 → X}, ContDiffOn ℝ 3 a U → ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 →
      (∀ x ∈ U, ‖a x - a₀‖ ≤ η) → (∀ x ∈ U, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i a x‖ ≤ η) →
      ContDiffOn ℝ 3 (fun x => g (a x) - g a₀) U ∧
      ∀ x ∈ U, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun x => g (a x) - g a₀) x‖ ≤ C * η := by
  have hK : IsCompact (closedBall a₀ 1) := isCompact_closedBall _ _
  have hb : ∀ i : ℕ, ∃ C : ℝ, ∀ z ∈ closedBall a₀ 1, ‖iteratedFDeriv ℝ i g z‖ ≤ C := fun i => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hg.continuous_iteratedFDeriv (m := i)
      (by exact_mod_cast le_top)).continuousOn
    exact ⟨C, hC⟩
  choose Cb hCb using hb
  set C₀ : ℝ := |Cb 1| + |Cb 2| + |Cb 3| with hC₀
  have hC0 : 0 ≤ C₀ := by positivity
  have hCbi : ∀ i, 1 ≤ i → i ≤ 3 → |Cb i| ≤ C₀ := by
    intro i h1 h3
    interval_cases i
    · linarith [abs_nonneg (Cb 2), abs_nonneg (Cb 3)]
    · linarith [abs_nonneg (Cb 1), abs_nonneg (Cb 3)]
    · linarith [abs_nonneg (Cb 1), abs_nonneg (Cb 2)]
  refine ⟨6 * C₀, by positivity, fun {U} hU {a} ha {η} hη0 hη1 h0 hD => ?_⟩
  have hcd : ContDiffOn ℝ 3 (fun x => g (a x) - g a₀) U :=
    ((hg.contDiffOn.of_le (by norm_cast)).comp ha (fun x _ => mem_univ _)).sub contDiffOn_const
  refine ⟨hcd, fun x hx j hj => ?_⟩
  rcases hη0.eq_or_lt with hη | hη
  · -- η = 0
    have hev : (fun x => g (a x) - g a₀) =ᶠ[nhds x] fun _ => (0 : W) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have : a y = a₀ := by
        have := h0 y hy
        rw [← hη] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      simp [this]
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
    have : iteratedFDeriv ℝ j (fun _ : E7 => (0 : W)) x = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · ext m; simp [iteratedFDeriv_zero_apply]
      · rw [iteratedFDeriv_const_of_ne hj0.ne']; rfl
    rw [this, norm_zero, ← hη]; simp
  · -- η > 0
    have uD : UniqueDiffOn ℝ (closedBall (0 : X) 1) :=
      uniqueDiffOn_convex (convex_closedBall _ _) (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
    set G : X → W := fun w => g (a₀ + η • w) - g a₀ with hGdef
    have hGc : ContDiff ℝ ∞ G :=
      (hg.comp (contDiff_const.add (contDiff_const.smul contDiff_id))).sub contDiff_const
    set z : E7 → X := fun y => η⁻¹ • (a y - a₀) with hzdef
    have hzc : ContDiffOn ℝ 3 z U := (ha.sub contDiffOn_const).const_smul η⁻¹
    have hGb : ∀ w ∈ closedBall (0 : X) 1, ∀ i ≤ 3, ‖iteratedFDerivWithin ℝ i G (closedBall 0 1) w‖ ≤ C₀ * η := by
      intro w hw i hi
      have hUD : UniqueDiffOn ℝ (closedBall (0 : X) 1) := uD
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hUD (hGc.contDiffAt.of_le (by exact_mod_cast le_top)) hw]
      have hwn : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
      have hin : a₀ + η • w ∈ closedBall a₀ 1 := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη0]
        nlinarith
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rw [norm_iteratedFDeriv_zero]
        have hgd : ∀ z, DifferentiableAt ℝ g z := fun z => hg.differentiable (by simp) z
        have hC1 : ∀ z ∈ closedBall a₀ 1, ‖fderiv ℝ g z‖ ≤ |Cb 1| := fun z hz => by
          rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact (hCb 1 z hz).trans (le_abs_self _)
        have hmv := (convex_closedBall a₀ 1).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := |Cb 1|)
          (fun z _ => hgd z) hC1 (mem_closedBall_self zero_le_one) hin
        calc ‖G w‖ = ‖g (a₀ + η • w) - g a₀‖ := rfl
          _ ≤ |Cb 1| * ‖a₀ + η • w - a₀‖ := hmv
          _ ≤ |Cb 1| * η := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη0]; nlinarith
          _ ≤ C₀ * η := mul_le_mul_of_nonneg_right (hCbi 1 le_rfl (by norm_num)) hη0
      · have hsub : iteratedFDeriv ℝ i G w =
            iteratedFDeriv ℝ i (fun w => g (a₀ + η • w)) w := by
          have h1 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i)
            (f := fun w => g (a₀ + η • w)) (g := fun _ : X => g a₀) (x := w)
            ((hg.comp (contDiff_const.add (contDiff_const.smul contDiff_id))).contDiffAt.of_le
              (by exact_mod_cast le_top)) contDiffAt_const
          have h2 : iteratedFDeriv ℝ i (fun _ : X => g a₀) w = 0 := by
            rw [iteratedFDeriv_const_of_ne hipos.ne']; rfl
          rw [h2, sub_zero] at h1
          exact h1
        rw [hsub]
        have hf : ContDiff ℝ i (fun y => g (a₀ + y)) :=
          (hg.comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast le_top)
        have e := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (f := fun y => g (a₀ + y)) (i := i) η hf
        have e2 : iteratedFDeriv ℝ i (fun w => g (a₀ + η • w)) w =
            η ^ i • iteratedFDeriv ℝ i (fun y => g (a₀ + y)) (η • w) := congrFun e w
        rw [e2, iteratedFDeriv_comp_add_left, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hη0]
        have hi3 : i ≤ 3 := hi
        calc η ^ i * ‖iteratedFDeriv ℝ i g (a₀ + η • w)‖ ≤ η ^ i * |Cb i| :=
              mul_le_mul_of_nonneg_left ((hCb i _ hin).trans (le_abs_self _)) (by positivity)
          _ ≤ η * C₀ := by
            have h1 : η ^ i ≤ η := by
              calc η ^ i ≤ η ^ 1 := pow_le_pow_of_le_one hη0 hη1 hipos
                _ = η := pow_one _
            exact mul_le_mul h1 (hCbi i hipos hi3) (abs_nonneg _) hη0
          _ = C₀ * η := mul_comm _ _
    have hst : MapsTo z U (closedBall (0 : X) 1) := fun y hy => by
      rw [mem_closedBall_zero_iff, hzdef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg hη0]
      calc η⁻¹ * ‖a y - a₀‖ ≤ η⁻¹ * η := by gcongr; exact h0 y hy
        _ = 1 := inv_mul_cancel₀ hη.ne'
    have hDz : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDerivWithin ℝ i z U x‖ ≤ 1 ^ i := by
      intro i h1 hij
      rw [iteratedFDerivWithin_of_isOpen i hU hx, one_pow]
      have hi3 : i ≤ 3 := hij.trans hj
      have hai : ContDiffAt ℝ i a x := (ha.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hi3)
      have e1 : iteratedFDeriv ℝ i z x = η⁻¹ • iteratedFDeriv ℝ i (fun y => a y - a₀) x :=
        iteratedFDeriv_const_smul_apply' (hai.sub contDiffAt_const)
      have e2 : iteratedFDeriv ℝ i (fun y => a y - a₀) x = iteratedFDeriv ℝ i a x :=
        arrF_iter_sub_const (by omega) hai a₀
      rw [e1, e2, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg hη0]
      calc η⁻¹ * ‖iteratedFDeriv ℝ i a x‖ ≤ η⁻¹ * η := by gcongr; exact hD x hx i h1 hi3
        _ = 1 := inv_mul_cancel₀ hη.ne'
    have key := norm_iteratedFDerivWithin_comp_le (g := G) (f := z) (n := j) (s := U) (t := closedBall (0 : X) 1)
      (x := x) (N := 3) (hGc.contDiffOn.of_le (by norm_cast)) hzc (by exact_mod_cast hj)
      uD hU.uniqueDiffOn hst hx (C := C₀ * η) (D := 1)
      (fun i hi => hGb (z x) (hst hx) i (hi.trans hj)) hDz
    have hev : (fun x => g (a x) - g a₀) =ᶠ[nhds x] G ∘ z := by
      filter_upwards [hU.mem_nhds hx] with y hy
      show g (a y) - g a₀ = g (a₀ + η • (η⁻¹ • (a y - a₀))) - g a₀
      rw [smul_smul, mul_inv_cancel₀ hη.ne', one_smul, add_sub_cancel]
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds, ← iteratedFDerivWithin_of_isOpen j hU hx]
    refine key.trans ?_
    rw [one_pow, mul_one]
    have hf : (j.factorial : ℝ) ≤ 6 := by
      interval_cases j <;> simp [Nat.factorial] <;> norm_num
    calc (j.factorial : ℝ) * (C₀ * η) ≤ 6 * (C₀ * η) := by
          have : 0 ≤ C₀ * η := by positivity
          gcongr
      _ = 6 * C₀ * η := by ring

end Approx
end EinsteinSmallDiameter
