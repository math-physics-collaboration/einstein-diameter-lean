import EinsteinSmallDiameter.Approx.AtlasModelsCoreScalesAuxY1
import EinsteinSmallDiameter.Approx.AtlasModelsCoreScalesAuxY2

/-!
# `exists_goodChartY`, helper 4: the end part

For `r_Y y > R₂` (`R₂` depending on the package only) the unit end chart `G v = endMap (ghF (v/2))`
(`P₀` the parameters with `g_s = 1`, scale `s = 8`, so `ghκ = 1`) is a `PreGood` chart: the metric comparison from
`end_metric_lower_wG` and `jb_SgabG`, the `C³` bounds from `jb_SgabG`, `jb_SabG`, the radius from `sqNorm_ghFG`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology ComplexConjugate
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreChartY

open Construction Existence Nil AHEndModel Models Phi1RR2 ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- Parameters with `g_s = 1`. -/
noncomputable def P0 : Params :=
  ⟨4, 4, 1, 1, 1 / 32, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

theorem ghκ_P0 : ghκ P0 8 = 1 := by
  unfold ghκ P0; norm_num

theorem jb_pi2 {n : ℕ} {s : Set E4} (hs : IsOpen s) {F : E4 → Fin 4 → Fin 4 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a b, JB n s (fun x => F x a b) c) : JB n s F c := by
  refine ⟨contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => (h a b).1, fun i hi x hx => ?_⟩
  have hF : ContDiffAt ℝ n F x := contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun b =>
    ((h a b).1.contDiffAt (hs.mem_nhds hx))
  refine ContinuousMultilinearMap.opNorm_le_bound hc fun m => ?_
  have hprod : 0 ≤ c * ∏ j, ‖m j‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hprod).2 fun a => (pi_norm_le_iff_of_nonneg hprod).2 fun b => ?_
  set L : (Fin 4 → Fin 4 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj b : (Fin 4 → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj a) with hL
  have h1 := L.iteratedFDeriv_comp_left hF (n := n) (i := i) (by exact_mod_cast hi) (x := x)
  have h2 : iteratedFDeriv ℝ i (fun x => F x a b) x m = iteratedFDeriv ℝ i F x m a b := by
    have : (fun x => F x a b) = L ∘ F := rfl
    rw [this, h1]; rfl
  have h3 := (iteratedFDeriv ℝ i (fun x => F x a b) x).le_opNorm m
  rw [h2] at h3
  refine (Real.norm_eq_abs _ ▸ h3).trans ?_
  exact mul_le_mul_of_nonneg_right ((h a b).2 i hi x hx) (by positivity)

theorem upper_of_gread (AH : AtiyahHitchinData) (f : E4 → AH.Y) (w : E4) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a, greadG AH f w a a ≤ B) (u : E4) :
    ‖mfderiv 𝓘₄ 𝓘₄ f w u‖ ^ 2 ≤ 16 * B * ‖u‖ ^ 2 := by
  have hu : u = ∑ a, u.ofLp a • basisE4 a := by
    have h0 : ∀ v : EuclideanSpace ℝ (Fin 4),
        v = ∑ a, v.ofLp a • (EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) := fun v => by
      have := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
      simpa using this.symm
    exact h0 u
  set L := mfderiv 𝓘₄ 𝓘₄ f w with hLdef
  have hLe : ∀ a, ‖L (basisE4 a)‖ ≤ Real.sqrt B := fun a => by
    have := hB a
    unfold greadG at this
    rw [real_inner_self_eq_norm_sq] at this
    calc ‖L (basisE4 a)‖ = Real.sqrt (‖L (basisE4 a)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt B := Real.sqrt_le_sqrt this
  have hLu : L u = ∑ a, u.ofLp a • L (basisE4 a) := by
    conv_lhs => rw [hu]
    exact (map_sum L _ _).trans (Finset.sum_congr rfl fun a _ => map_smul L _ _)
  have h1 : ‖L u‖ ≤ ∑ a : Fin 4, ‖u‖ * Real.sqrt B := by
    rw [hLu]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (by simpa using u1_abs_coord4 u a) (hLe a) (norm_nonneg _) (norm_nonneg _)
  have h2 : ∑ a : Fin 4, ‖u‖ * Real.sqrt B = 4 * (‖u‖ * Real.sqrt B) := by simp
  rw [h2] at h1
  calc ‖L u‖ ^ 2 ≤ (4 * (‖u‖ * Real.sqrt B)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = 16 * B * ‖u‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hB0]; ring

theorem fEnd_contMDiffAt_w (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {u : E4} (hu : ‖u‖ ≤ 1) :
    ContMDiffAt 𝓘₄ 𝓘₄ ∞ (fEndG P AH north x₀ ψ₀ s) u := by
  have hR := AH.two_lt_R₁
  have hr := h.2.1
  have hbd := (ghF_sqNorm_boundsG P AH north x₀ ψ₀ s hi h hu).1
  have hR1 : AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s u) := by linarith
  have hF : ContMDiffAt 𝓘₄ 𝓘(ℝ, C2) ∞ (ghF P north x₀ ψ₀ s) u :=
    (u1_contDiffAt_ghFG P AH north x₀ ψ₀ s hi h u hu).contMDiffAt
  exact (endMap_contMDiffAt' AH hR1).comp u hF

/-- **The end part.** -/
theorem end_pre (AH : AtiyahHitchinData) :
    ∃ R₂ C : ℝ, ∀ y : AH.Y, R₂ < AH.r y → ∃ G : E4 → AH.Y, PreGood AH C G y := by
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  obtain ⟨m, hm0, hm⟩ := end_metric_lower_wG AH
  obtain ⟨CS, hCS0, hCS⟩ := jb_SgabG AH
  obtain ⟨CW, hCW0, hCW⟩ := jb_SabG AH
  have hR := AH.two_lt_R₁
  obtain ⟨Ch, hCh0, hCh⟩ := norm_aff_jet
  set C : ℝ := 1 + 4 / m + 4 * CS + 2 * CW + Ch with hC
  have hCpos : 0 < C := by rw [hC]; have : 0 ≤ 4 / m := by positivity
                           linarith
  refine ⟨max 8 (2 * AH.R₁), C, fun y hy => ?_⟩
  have hy8 : 8 < AH.r y := lt_of_le_of_lt (le_max_left _ _) hy
  have hy2 : 2 * AH.R₁ < AH.r y := lt_of_le_of_lt (le_max_right _ _) hy
  have hR1y : AH.R₁ < AH.r y := by linarith
  obtain ⟨z0, hz0, hz0y⟩ := AH.endMap_surj y hR1y
  have hrz : AH.r y = sqNorm z0 := by rw [← hz0y]; exact AH.r_endMap z0 hz0
  have hz0pos : 0 < sqNorm z0 := by linarith
  set north := ghN0 z0 with hnorth
  set x0 := ghX0 z0 with hx0
  set ψ0 := ghψ0 z0 with hψ0
  have hnx : ‖x0‖ = AH.r y := by rw [hrz, hx0]; exact norm_ghX0 z0
  have hGH : GHPtG P0 AH north x0 8 (P0.gs * ‖x0‖) := by
    have hgs : P0.gs = 1 := rfl
    refine ⟨by norm_num, ?_, ?_, le_rfl, ?_⟩
    · rw [hnx]; linarith
    · rw [hgs, hnx]; linarith
    · have := ghN0_spec z0
      have hn0 : 0 ≤ ‖x0‖ := norm_nonneg _
      rw [← hnorth] at this
      cases hb : north <;> simp [hb] at this ⊢ <;> linarith
  set F := fEndG P0 AH north x0 ψ0 8 with hF
  have hκ : ghκ P0 8 = 1 := ghκ_P0
  have hFs : ∀ u ∈ ball (0 : E4) 1, ContMDiffAt 𝓘₄ 𝓘₄ ∞ F u := fun u hu =>
    fEnd_contMDiffAt_w P0 AH north x0 ψ0 8 _ hGH (by simpa using (mem_ball_zero_iff.1 hu).le)
  have hFdiff : ∀ u ∈ ball (0 : E4) 1, MDifferentiableAt 𝓘₄ 𝓘₄ F u := fun u hu =>
    (hFs u hu).mdifferentiableAt (by simp)
  have hFon : ContMDiffOn 𝓘₄ 𝓘₄ ∞ F (ball (0 : E4) 1) := fun u hu => (hFs u hu).contMDiffWithinAt
  have hhalf : ∀ v ∈ ball (0 : E4) 2, (0 : E4) + (1 / 2 : ℝ) • v ∈ ball (0 : E4) 1 := by
    intro v hv
    rw [mem_ball_zero_iff] at hv ⊢
    rw [zero_add, norm_smul]; norm_num; linarith
  -- readings of `F`
  have hgF : JB 3 (ball (0 : E4) 1) (greadG AH F) CS := by
    refine jb_pi2 isOpen_ball hCS0 fun a b => ?_
    refine (hCS P0 north x0 ψ0 8 _ hGH a b).congr isOpen_ball (fun w hw => ?_)
    rw [hκ]; simp [greadG, hF, basisE4, e4G]
    try rfl
  have hwF : ∀ i : Fin 3, JB 3 (ball (0 : E4) 1) (cptWReadG AH F i) CW := by
    intro i
    refine jb_pi2 isOpen_ball hCW0 fun a b => ?_
    refine (hCW P0 north x0 ψ0 8 _ hGH i a b).congr isOpen_ball (fun w hw => ?_)
    rw [hκ]; simp [cptWReadG, hF, basisE4, e4G]
    try rfl
  have hn : ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E4‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  have hmx : max (‖(0 : E4)‖ + ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E4‖) 1 = 1 := by
    rw [norm_zero, zero_add]; exact max_eq_right (by linarith)
  have hr1all : ∀ v ∈ ball (0 : E4) 1, hHat AH (AH.r (F ((0 : E4) + (1 / 2 : ℝ) • v))) =
      ‖x0 + ((1 / 2 : ℝ) • (ghX3 : E4 →L[ℝ] E3)) v‖ := by
    intro v hv
    have hv1 := hhalf v (ball_subset_ball (by norm_num) hv)
    have hu1 : ‖(0 : E4) + (1 / 2 : ℝ) • v‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hv1).le
    have hsq := sqNorm_ghFG P0 AH north x0 ψ0 8 _ hGH hu1
    have hbd := (ghF_sqNorm_boundsG P0 AH north x0 ψ0 8 _ hGH hu1).1
    have hRR : AH.R₁ < sqNorm (ghF P0 north x0 ψ0 8 ((0 : E4) + (1 / 2 : ℝ) • v)) := by
      have : 5 / 4 * AH.R₁ < ‖x0‖ := by rw [hnx]; linarith
      linarith
    have hr1 : AH.r (F ((0 : E4) + (1 / 2 : ℝ) • v)) =
        ‖x0 + ghκ P0 8 • ghX3 ((0 : E4) + (1 / 2 : ℝ) • v)‖ := by
      show AH.r (AH.endMap (ghF P0 north x0 ψ0 8 _)) = _
      rw [AH.r_endMap _ hRR, hsq]
    have hv' : ‖v‖ < 1 := by simpa using hv
    have hX : ‖ghX3 ((0 : E4) + (1 / 2 : ℝ) • v)‖ ≤ 1 / 2 := by
      refine (u1_ghX3_norm_le _).trans ?_
      rw [zero_add, norm_smul]; norm_num; linarith
    have hge : AH.R₁ + 2 ≤ AH.r (F ((0 : E4) + (1 / 2 : ℝ) • v)) := by
      rw [hr1, hκ, one_smul]
      have h6 := norm_sub_norm_le x0 (-(ghX3 ((0 : E4) + (1 / 2 : ℝ) • v)))
      rw [sub_neg_eq_add, norm_neg] at h6
      rw [← hnx] at hy8 hy2
      linarith
    rw [cy_hHat_of_ge AH hge, hr1, hκ, one_smul]
    have : ghX3 ((0 : E4) + (1 / 2 : ℝ) • v) = ((1 / 2 : ℝ) • (ghX3 : E4 →L[ℝ] E3)) v := by
      rw [zero_add, map_smul]; rfl
    rw [this]
  refine ⟨fun v => F ((0 : E4) + (1 / 2 : ℝ) • v), hCpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hFon.comp (contDiff_const.add (contDiff_id.const_smul (1 / 2 : ℝ))).contMDiff.contMDiffOn hhalf
  · show F ((0 : E4) + (1 / 2 : ℝ) • 0) = y
    rw [smul_zero, add_zero, hF]
    show AH.endMap (ghF P0 north x0 ψ0 8 0) = y
    have : ghF P0 north x0 ψ0 8 0 = z0 := by
      unfold ghF
      have e1 : (ghX3 (0 : E4)) = 0 := map_zero _
      rw [e1, smul_zero, add_zero]
      have e2 : (0 : E4).ofLp 0 = 0 := rfl
      rw [e2, mul_zero, add_zero]
      exact u1_ghZ_centre z0 hz0pos
    rw [this, hz0y]
  · -- invertibility
    refine isInv_of_lower AH _ (c := m / 4) (by positivity) (fun u => ?_)
    have h0 : (0 : E4) + (1 / 2 : ℝ) • (0 : E4) ∈ ball (0 : E4) 1 := by simp
    have := hm P0 north x0 ψ0 8 _ hGH ((0 : E4) + (1 / 2 : ℝ) • 0) (by simpa using h0) u
    rw [mfderiv_aff AH F 0 (1 / 2) 0 (hFdiff _ h0), norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    rw [hκ] at this
    nlinarith [sq_nonneg ‖u‖]
  · intro w hw u
    have hw' := hhalf w (ball_subset_ball (by norm_num) hw)
    rw [mfderiv_aff AH F 0 (1 / 2) w (hFdiff _ hw') u, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    have hlow := hm P0 north x0 ψ0 8 _ hGH ((0 : E4) + (1 / 2 : ℝ) • w) (by simpa using hw') u
    rw [hκ] at hlow
    have hdiag : ∀ a, greadG AH F ((0 : E4) + (1 / 2 : ℝ) • w) a a ≤ CS := fun a => by
      have h0 := hgF.2 0 (by norm_num) _ hw'
      rw [norm_iteratedFDeriv_zero] at h0
      have h1 := (norm_le_pi_norm (greadG AH F ((0 : E4) + (1 / 2 : ℝ) • w) a) a).trans
        (norm_le_pi_norm (greadG AH F ((0 : E4) + (1 / 2 : ℝ) • w)) a)
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans h0)
    have hup := upper_of_gread AH F ((0 : E4) + (1 / 2 : ℝ) • w) hCS0 hdiag u
    constructor
    · have h4 : C⁻¹ ≤ m / 4 := by
        rw [inv_le_comm₀ hCpos (by positivity), inv_div]
        rw [hC]
        have : 0 ≤ CS := hCS0
        have : 0 ≤ CW := hCW0
        linarith
      calc C⁻¹ * ‖u‖ ^ 2 ≤ m / 4 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ ≤ _ := by nlinarith
    · calc _ ≤ (1 / 2 : ℝ) ^ 2 * (16 * CS * ‖u‖ ^ 2) := by gcongr
        _ ≤ C * ‖u‖ ^ 2 := by
          have : 0 ≤ CW := hCW0
          have : 0 ≤ 4 / m := by positivity
          rw [hC]; nlinarith [sq_nonneg ‖u‖, mul_nonneg hCS0 (sq_nonneg ‖u‖), mul_nonneg hCW0 (sq_nonneg ‖u‖)]
  · intro v hv
    have hv1 := hhalf v hv
    have hu1 : ‖(0 : E4) + (1 / 2 : ℝ) • v‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hv1).le
    have hsq := sqNorm_ghFG P0 AH north x0 ψ0 8 _ hGH hu1
    have hbd := (ghF_sqNorm_boundsG P0 AH north x0 ψ0 8 _ hGH hu1).1
    have hRR : AH.R₁ < sqNorm (ghF P0 north x0 ψ0 8 ((0 : E4) + (1 / 2 : ℝ) • v)) := by
      have : 5 / 4 * AH.R₁ < ‖x0‖ := by rw [hnx]; linarith
      linarith
    have hr1 : AH.r (F ((0 : E4) + (1 / 2 : ℝ) • v)) = ‖x0 + ghκ P0 8 • ghX3 ((0 : E4) + (1 / 2 : ℝ) • v)‖ := by
      show AH.r (AH.endMap (ghF P0 north x0 ψ0 8 _)) = _
      rw [AH.r_endMap _ hRR, hsq]
    rw [hr1, ← hnx, hκ, one_smul]
    have h5 := norm_add_le x0 (ghX3 ((0 : E4) + (1 / 2 : ℝ) • v))
    have h6 := norm_sub_norm_le (x0 + ghX3 ((0 : E4) + (1 / 2 : ℝ) • v)) x0
    rw [add_sub_cancel_left] at h6
    have h7 := u1_ghX3_norm_le ((0 : E4) + (1 / 2 : ℝ) • v)
    have h8 : ‖(0 : E4) + (1 / 2 : ℝ) • v‖ < 1 := by simpa using (mem_ball_zero_iff.1 hv1)
    have h9 := norm_sub_norm_le x0 (x0 + ghX3 ((0 : E4) + (1 / 2 : ℝ) • v))
    rw [sub_add_cancel_left, norm_neg] at h9
    rw [abs_le]
    constructor <;> linarith
  · intro j hj w hw
    have hw' := fun w (hw : w ∈ ball (0 : E4) 1) => hhalf w (ball_subset_ball (by norm_num) hw)
    have hJ := jb_comp_aff (greadG AH F) isOpen_ball (hgF.1) 0 (1 / 2) (fun w hw => hw' w hw) hCS0
      (fun w hw j hj => hgF.2 j hj _ (hw' w hw))
    have hJ2 := (hJ.smul_const isOpen_ball ((1 / 2 : ℝ) ^ 2)).congr isOpen_ball
      (g := greadG AH (fun v => F ((0 : E4) + (1 / 2 : ℝ) • v)))
      (fun w hw => (gread_aff AH F 0 (1 / 2) w (hFdiff _ (hw' w hw))).symm)
    refine (hJ2.2 j hj w hw).trans ?_
    rw [hmx]
    have : 0 ≤ CW := hCW0
    have : 0 ≤ 4 / m := by positivity
    rw [abs_of_nonneg (by positivity), hC]
    norm_num
    nlinarith
  · intro i j hj w hw
    have hw' := fun w (hw : w ∈ ball (0 : E4) 1) => hhalf w (ball_subset_ball (by norm_num) hw)
    have hJ := jb_comp_aff (cptWReadG AH F i) isOpen_ball ((hwF i).1) 0 (1 / 2) (fun w hw => hw' w hw) hCW0
      (fun w hw j hj => (hwF i).2 j hj _ (hw' w hw))
    have hJ2 := (hJ.smul_const isOpen_ball ((1 / 2 : ℝ) ^ 2)).congr isOpen_ball
      (g := cptWReadG AH (fun v => F ((0 : E4) + (1 / 2 : ℝ) • v)) i)
      (fun w hw => (wread_aff AH F 0 (1 / 2) w i (hFdiff _ (hw' w hw))).symm)
    refine (hJ2.2 j hj w hw).trans ?_
    rw [hmx]
    have : 0 ≤ CS := hCS0
    have : 0 ≤ 4 / m := by positivity
    rw [abs_of_nonneg (by positivity), hC]
    norm_num
    nlinarith
  · intro j hj1 hj3 w hw
    rw [iter_congr_ball (g := fun v => ‖x0 + ((1 / 2 : ℝ) • (ghX3 : E4 →L[ℝ] E3)) v‖) hr1all j hw]
    have hL : ‖(1 / 2 : ℝ) • (ghX3 : E4 →L[ℝ] E3)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have := u1_ghX3_opNorm_leG
      linarith
    have hx0 : 2 ≤ ‖x0‖ := by rw [hnx]; linarith
    have := hCh x0 _ hx0 hL j hj1 hj3 w hw
    have : 0 ≤ 4 / m := by positivity
    rw [hC]; linarith

end CoreChartY
end Approx
end EinsteinSmallDiameter
