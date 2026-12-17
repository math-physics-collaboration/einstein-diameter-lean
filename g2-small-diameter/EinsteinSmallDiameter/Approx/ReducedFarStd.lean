import EinsteinSmallDiameter.Approx.ReducedFarAlg3
import EinsteinSmallDiameter.Approx.ReducedSplitAux4
import EinsteinSmallDiameter.Approx.BulkTorsionTheta

/-!
# `red_far` in the standard frame

For `c` near `1`, `G ∈ Λ²`, `m ≥ 0`: the error `∗_{φ(c)}(d k_a − τ₀Θ'k_a) − τ₀ Σ 𝖬_{ab}k_b` (`τ₀ = −2m`, `d k_a = rfbS a G m`) has
`|·|_{φ(c)} ≤ C(‖G − F₀s(m)‖ + m‖c − 1‖)` (`s8c_std_bound`): exact identity at `(c, G) = (1, F₀s m)` (`s8c_id_aux`), homogeneity in `m`,
linearity in `G`, smoothness of `c ↦ ∗_{φ(c)}(…)`.
-/

open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion G2

/-- `Φ_a(c) = ∗_{φ(c)}(d k_a(1) + 2Θ'_{φ(c)}k_a)` at `m̃ = 1`, `G = F₀s 1`. -/
noncomputable def s8cPhi (a : Fin 7) (c : Fin 4 → ℝ) : Alt 3 :=
  starφ (stdForm c) Models.four_add_three
    (rfbS a (F0s 1) 1 + (2 : ℝ) • fderiv ℝ Theta (stdForm c) (s8cK a))

theorem s8cPhi_one (a : Fin 7) : s8cPhi a (fun _ => 1) + (2 : ℝ) • ∑ b, s8cM a b • s8cK b = 0 := by
  unfold s8cPhi
  rw [stdForm_one, sb_starφ, fderiv_Theta_eq_star_opS sb_isPos, sb_opSφ, sb_starφ]
  have := s8c_id_aux a
  exact this

/-- Smoothness of `Φ_a` where `φ(c)` is positive. -/
theorem s8cPhi_smooth (a : Fin 7) {δ₁ : ℝ} (hpos : ∀ c ∈ Metric.ball (1 : Fin 4 → ℝ) δ₁, IsPositive (stdForm c)) :
    ContDiffOn ℝ ∞ (s8cPhi a) (Metric.ball (1 : Fin 4 → ℝ) δ₁) := by
  have hS : ContDiffOn ℝ ∞ (fun w : Alt 3 => (fderiv ℝ Theta w (s8cK a) : Alt 4)) {w : Alt 3 | IsPositive w} := by
    have h := csn_contDiffOn_fderivTheta.comp
      (f := fun w : Alt 3 => (w, s8cK a))
      ((contDiff_id.prodMk contDiff_const).contDiffOn (s := {w : Alt 3 | IsPositive w})) (fun p hp => hp)
    exact h
  have h2 : ContDiffOn ℝ ∞ (fun w : Alt 3 =>
      (rfbS a (F0s 1) 1 + (2 : ℝ) • fderiv ℝ Theta w (s8cK a) : Alt 4)) {w : Alt 3 | IsPositive w} :=
    contDiffOn_const.add (hS.const_smul _)
  have h3 : ContDiffOn ℝ ∞ (fun w : Alt 3 => starφ w Models.four_add_three
      (rfbS a (F0s 1) 1 + (2 : ℝ) • fderiv ℝ Theta w (s8cK a))) {w : Alt 3 | IsPositive w} := by
    have h := (chna_contDiffOn_starφ_pair (k := 4) (l := 3) Models.four_add_three).comp
      (f := fun w : Alt 3 => (w, (rfbS a (F0s 1) 1 + (2 : ℝ) • fderiv ℝ Theta w (s8cK a) : Alt 4)))
      ((contDiff_id.contDiffOn (s := {w : Alt 3 | IsPositive w})).prodMk h2) (fun p hp => ⟨hp, Set.mem_univ _⟩)
    exact h
  exact h3.comp (contDiff_stdForm.contDiffOn) (fun c hc => hpos c hc)

/-- Lipschitz bound at `1` of a `C¹` map on a ball. -/
theorem s8c_lip {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {δ₁ δ : ℝ} (hδ : δ < δ₁) (hδ0 : 0 < δ)
    (g : (Fin 4 → ℝ) → V) (hg : ContDiffOn ℝ 1 g (Metric.ball (1 : Fin 4 → ℝ) δ₁)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ c ∈ Metric.ball (1 : Fin 4 → ℝ) δ, ‖g c - g 1‖ ≤ L * ‖c - 1‖ := by
  have hopen : IsOpen (Metric.ball (1 : Fin 4 → ℝ) δ₁) := Metric.isOpen_ball
  have hcpt : IsCompact (Metric.closedBall (1 : Fin 4 → ℝ) δ) := isCompact_closedBall _ _
  have hsub : Metric.closedBall (1 : Fin 4 → ℝ) δ ⊆ Metric.ball (1 : Fin 4 → ℝ) δ₁ :=
    Metric.closedBall_subset_ball hδ
  have hc1 : ContinuousOn (fderiv ℝ g) (Metric.ball (1 : Fin 4 → ℝ) δ₁) :=
    hg.continuousOn_fderiv_of_isOpen hopen le_rfl
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn (hc1.norm.mono hsub)
  refine ⟨max B 0, le_max_right _ _, fun c hc => ?_⟩
  have hconv : Convex ℝ (Metric.closedBall (1 : Fin 4 → ℝ) δ) := convex_closedBall _ _
  have hd : ∀ x ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ, DifferentiableAt ℝ g x := fun x hx =>
    (hg.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds (hsub hx))
  have hb : ∀ x ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ, ‖fderiv ℝ g x‖ ≤ max B 0 := fun x hx => by
    have := hB x hx
    rw [norm_norm] at this
    exact this.trans (le_max_left _ _)
  have h1 : (1 : Fin 4 → ℝ) ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ := Metric.mem_closedBall_self hδ0.le
  have h2 : c ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ := Metric.ball_subset_closedBall hc
  have := hconv.norm_image_sub_le_of_norm_fderiv_le hd hb h1 h2
  exact this

/-- `rfbS` is additive in the `G` slot up to the homogeneous part: `rfbS a G m = rfbS a (G − F₀s m) 0 + rfbS a (F₀s m) m`. -/
theorem s8c_S_split (a : Fin 7) (G : Alt 2) (m : ℝ) :
    rfbS a G m = rfbS a (G - F0s m) 0 + rfbS a (F0s m) m := by
  have h1 : ∀ (i j : Fin 6) (Fa H : Alt 2) (u v w : Alt 1),
      D3s (Fa + H) (dstd m i) (dstd m j) u v w = D3s Fa (dstd 0 i) (dstd 0 j) u v w + D3s H (dstd m i) (dstd m j) u v w := by
    intro i j Fa H u v w
    rw [rfb_D3s_add_left]
    have h0 : D3s Fa (dstd 0 i) (dstd 0 j) u v w = w22 Fa (w11 v w) := by
      have hz : ∀ i : Fin 6, dstd 0 i = 0 := fun i => by fin_cases i <;> simp [dstd]
      rw [hz i, hz j]
      simp only [D3s, D2s, bt_w21_zero_left, bt_w12_zero_right, sub_zero, bt_w13_zero_right]
    rw [h0]
  have hG : G = (G - F0s m) + F0s m := by abel
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by fin_cases a <;> simp
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => rw [hG]
    exact h1 0 5 _ _ _ _ _
  · conv_lhs => rw [hG]
    exact h1 1 3 _ _ _ _ _
  · conv_lhs => rw [hG]
    exact h1 2 4 _ _ _ _ _
  all_goals
    simp only [rfbS]
    have hz : ∀ i : Fin 6, dstd 0 i = 0 := fun i => by fin_cases i <;> simp [dstd]
    simp only [hz, D3s, D2s, bt_w22_zero_left, bt_w21_zero_left, bt_w12_zero_right, bt_w13_zero_right, sub_zero, zero_add]

theorem s8c_S_hom (a : Fin 7) (m : ℝ) : rfbS a (F0s m) m = m • rfbS a (F0s 1) 1 := by
  rw [rfb_F0s_smul m]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by fin_cases a <;> simp
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [rfbS, rfb_dstd_smul m]
      exact rfb_D3s_smul m _ _ _ _ _ _

/-- **Uniform metric equivalence for forms of any degree** (as `bt_stdForm_formNorm_le`, for `k`-forms). -/
theorem s8c_stdForm_formNorm_le_k (k : ℕ) :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ c ∈ Metric.ball (1 : Fin 4 → ℝ) δ, ∀ η : Alt k,
      formNorm (stdForm c) η ≤ K * ‖η‖ := by
  obtain ⟨δ₁, hδ₁, hpos⟩ := exists_ball_positive
  set δ := δ₁ / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hsub : Metric.closedBall (1 : Fin 4 → ℝ) δ ⊆ Metric.ball (1 : Fin 4 → ℝ) δ₁ :=
    Metric.closedBall_subset_ball (by rw [hδ]; linarith)
  have hcpt : IsCompact (Metric.closedBall (1 : Fin 4 → ℝ) δ ×ˢ Metric.closedBall (0 : Alt k) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (fun q : (Fin 4 → ℝ) × Alt k ↦ formNorm (stdForm q.1) q.2)
      (Metric.closedBall (1 : Fin 4 → ℝ) δ ×ˢ Metric.closedBall (0 : Alt k) 1) := by
    have h := (bfA_continuousOn_formNorm (k := k)).comp
      (g := fun p : Alt 3 × Alt k × Alt k ↦ formNorm p.1 p.2.1)
      (f := fun q : (Fin 4 → ℝ) × Alt k ↦ (stdForm q.1, q.2, q.2))
      (s := Metric.closedBall (1 : Fin 4 → ℝ) δ ×ˢ Metric.closedBall (0 : Alt k) 1)
      ((contDiff_stdForm.continuous.comp continuous_fst).prodMk
        (continuous_snd.prodMk continuous_snd)).continuousOn
      (fun q hq ↦ hpos q.1 (hsub (Set.mem_prod.mp hq).1))
    exact h
  obtain ⟨K, hK⟩ := hcpt.exists_bound_of_continuousOn hcont
  refine ⟨δ, max K 0, hδpos, le_max_right _ _, fun c hc η ↦ ?_⟩
  have hcb : c ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ := Metric.ball_subset_closedBall hc
  by_cases hη : η = 0
  · subst hη
    have := formNorm_smul_right_aux (stdForm c) 0 (0 : Alt k)
    simp at this ⊢
    exact this.le
  · have hn : 0 < ‖η‖ := norm_pos_iff.mpr hη
    have h1 := hK (c, ‖η‖⁻¹ • η) ⟨hcb, by
      simp [norm_smul, hn.ne']⟩
    have h2 := formNorm_smul_right_aux (stdForm c) ‖η‖ (‖η‖⁻¹ • η)
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul, abs_of_pos hn] at h2
    have h3 : ‖η‖ * formNorm (stdForm c) (‖η‖⁻¹ • η) ≤ ‖η‖ * K := by
      refine mul_le_mul_of_nonneg_left ?_ hn.le
      have h1' : formNorm (stdForm c) (‖η‖⁻¹ • η) ≤ K := by
        have := le_abs_self (formNorm (stdForm c) (‖η‖⁻¹ • η))
        simpa [Real.norm_eq_abs] using this.trans h1
      exact h1'
    calc formNorm (stdForm c) η = ‖η‖ * formNorm (stdForm c) (‖η‖⁻¹ • η) := h2
      _ ≤ ‖η‖ * K := h3
      _ ≤ max K 0 * ‖η‖ := by nlinarith [le_max_left K 0, norm_nonneg η]

/-- `formNorm` of a sum. -/
theorem s8c_fn_add {k : ℕ} (w : Alt 3) (x y : Alt k) : formNorm w (x + y) ≤ formNorm w x + formNorm w y := by
  unfold formNorm
  rw [bt_pullAlt_add]
  exact norm_add_le _ _

/-- **`red_far` in the standard frame.** -/
theorem s8c_std_bound : ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧ ∀ c ∈ Metric.ball (1 : Fin 4 → ℝ) δ, IsPositive (stdForm c) ∧
    ∀ (a : Fin 7) (G : Alt 2) (m : ℝ), 0 ≤ m →
      formNorm (stdForm c) (starφ (stdForm c) Models.four_add_three
          (rfbS a G m - (-(2 * m)) • fderiv ℝ Theta (stdForm c) (s8cK a)) -
        (-(2 * m)) • ∑ b, s8cM a b • s8cK b) ≤ C * (‖G - F0s m‖ + m * ‖c - 1‖) := by
  obtain ⟨δ₁, hδ₁, hpos⟩ := exists_ball_positive
  obtain ⟨δ₂, K, hδ₂, hK0, hK⟩ := s8c_stdForm_formNorm_le_k 4
  obtain ⟨δ₃, K3, hδ₃, hK30, hK3⟩ := s8c_stdForm_formNorm_le_k 3
  obtain ⟨Cst, hCst0, hCst⟩ := rs4_star_le (k := 4) (l := 3) Models.four_add_three
  obtain ⟨CS, hCS0, hCS⟩ := rfb_S_bound
  set δ := min (min (δ₁ / 2) δ₂) δ₃ with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by positivity) hδ₂) hδ₃
  have hδ1 : δ < δ₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hLip : ∀ a : Fin 7, ∃ L : ℝ, 0 ≤ L ∧ ∀ c ∈ Metric.ball (1 : Fin 4 → ℝ) δ,
      ‖s8cPhi a c - s8cPhi a (fun _ => 1)‖ ≤ L * ‖c - 1‖ := fun a =>
    s8c_lip hδ1 hδ0 (s8cPhi a) ((s8cPhi_smooth a hpos).of_le (by simp))
  choose L hL0 hL using hLip
  refine ⟨δ, Cst * K * CS + K3 * ∑ a, L a, hδ0, add_nonneg (mul_nonneg (mul_nonneg hCst0 hK0) hCS0) (mul_nonneg hK30 (Finset.sum_nonneg fun a _ => hL0 a)), fun c hc => ⟨hpos c (Metric.ball_subset_ball hδ1.le hc), ?_⟩⟩
  intro a G m hm
  have hcp : IsPositive (stdForm c) := hpos c (Metric.ball_subset_ball hδ1.le hc)
  have hcK : c ∈ Metric.ball (1 : Fin 4 → ℝ) δ₂ := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hc
  have hcK3 : c ∈ Metric.ball (1 : Fin 4 → ℝ) δ₃ := Metric.ball_subset_ball (min_le_right _ _) hc
  have hε : s8cPhi a (fun _ => 1) = - ((2 : ℝ) • ∑ b, s8cM a b • s8cK b) := eq_neg_of_add_eq_zero_left (s8cPhi_one a)
  -- the decomposition
  set Δ := rfbS a (G - F0s m) 0 with hΔ
  set Y := rfbS a (F0s 1) 1 with hY
  set DT := fderiv ℝ Theta (stdForm c) (s8cK a) with hDT
  have hsplit : rfbS a G m - (-(2 * m)) • DT = Δ + m • (Y + (2 : ℝ) • DT) := by
    rw [s8c_S_split, s8c_S_hom]
    module
  have hE : starφ (stdForm c) Models.four_add_three (rfbS a G m - (-(2 * m)) • DT) -
      (-(2 * m)) • ∑ b, s8cM a b • s8cK b =
      starφ (stdForm c) Models.four_add_three Δ + m • (s8cPhi a c - s8cPhi a (fun _ => 1)) := by
    rw [hsplit, slv_starφ_add, slv_starφ_smul, hε]
    unfold s8cPhi
    module
  rw [hE]
  refine (s8c_fn_add _ _ _).trans ?_
  have t1 : formNorm (stdForm c) (starφ (stdForm c) Models.four_add_three Δ) ≤ Cst * K * CS * ‖G - F0s m‖ := by
    refine (hCst _ hcp Δ).trans ?_
    have h1 := hK c hcK Δ
    have h2 := hCS a (G - F0s m) 0
    rw [show F0s 0 = 0 by unfold F0s; simp, sub_zero, abs_zero, add_zero] at h2
    calc Cst * formNorm (stdForm c) Δ ≤ Cst * (K * ‖Δ‖) := mul_le_mul_of_nonneg_left h1 hCst0
      _ ≤ Cst * (K * (CS * ‖G - F0s m‖)) := by
          gcongr
      _ = _ := by ring
  have t2 : formNorm (stdForm c) (m • (s8cPhi a c - s8cPhi a (fun _ => 1))) ≤ K3 * (L a) * (m * ‖c - 1‖) := by
    rw [formNorm_smul_right_aux, abs_of_nonneg hm]
    have h1 := hK3 c hcK3 (s8cPhi a c - s8cPhi a (fun _ => 1))
    have h2 := hL a c hc
    calc m * formNorm (stdForm c) (s8cPhi a c - s8cPhi a (fun _ => 1))
        ≤ m * (K3 * ‖s8cPhi a c - s8cPhi a (fun _ => 1)‖) := mul_le_mul_of_nonneg_left h1 hm
      _ ≤ m * (K3 * (L a * ‖c - 1‖)) := by gcongr
      _ = _ := by ring
  have hLa : L a ≤ ∑ a, L a := Finset.single_le_sum (f := L) (fun a _ => hL0 a) (Finset.mem_univ a)
  have hm1 : 0 ≤ m * ‖c - 1‖ := mul_nonneg hm (norm_nonneg _)
  have hn1 : 0 ≤ ‖G - F0s m‖ := norm_nonneg _
  have hSL : 0 ≤ ∑ a, L a := Finset.sum_nonneg fun a _ => hL0 a
  calc _ ≤ Cst * K * CS * ‖G - F0s m‖ + K3 * (L a) * (m * ‖c - 1‖) := add_le_add t1 t2
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left hLa (mul_nonneg hK30 hm1),
        mul_nonneg (mul_nonneg (mul_nonneg hCst0 hK0) hCS0) hm1,
        mul_nonneg (mul_nonneg hK30 hSL) hn1]

end Approx
end EinsteinSmallDiameter
