import EinsteinSmallDiameter.Approx.AtlasModelsTransAux2

/-!
# Jets of the lift of a non-raw chart (generalises `raw_lift_jets'`)

`isometry_transfer'` is applied to the plain forms `ω₁(u) = s⁻³Φ^*φ(p + ρu)` and `ω₂(u) = K³ρ(z)⁻³raw^*φ(κ'u)`, `κ' = K ℓ ρ`,
`ℓ = s/ρ(z)`, for the rescaled lift `τ̂(u) = κ'⁻¹ η(p + ρu)`; result `‖D^jη‖ ρ^j ≤ C ℓ ρ`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem atm_pull_smulL {k : ℕ} (c : ℝ) (X : E7 →L[ℝ] E7) (om : Alt k) :
    pullAlt (c • X) om = c ^ k • pullAlt X om := by
  ext v
  simp only [pullAlt_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have h := ContinuousMultilinearMap.map_smul_univ om.toContinuousMultilinearMap (fun _ : Fin k => c)
    (fun i => X (v i))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Derivative of `u ↦ κ'⁻¹ η(p + ρ u)`. -/
theorem atm_fderiv_resc {η : E7 → E7} {p u : E7} {ρ κ : ℝ} (hd : DifferentiableAt ℝ η (p + ρ • u)) :
    fderiv ℝ (fun w => κ⁻¹ • η (p + ρ • w)) u = (κ⁻¹ * ρ) • fderiv ℝ η (p + ρ • u) := by
  have h1 : HasFDerivAt (fun w : E7 => p + ρ • w) (ρ • ContinuousLinearMap.id ℝ E7) u :=
    ((hasFDerivAt_id u).const_smul ρ).const_add p
  have h2 : HasFDerivAt (fun w : E7 => κ⁻¹ • η (p + ρ • w))
      (κ⁻¹ • ((fderiv ℝ η (p + ρ • u)).comp (ρ • ContinuousLinearMap.id ℝ E7))) u :=
    (hd.hasFDerivAt.comp u h1).const_smul κ⁻¹
  rw [h2.fderiv]
  ext v
  simp [smul_smul]

/-- Iterated derivatives of `u ↦ κ'⁻¹ g(p + ρ u)`. -/
theorem atm_it_resc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) (hc : c ≠ 0)
    (g : E7 → F) (p : E7) (j : ℕ) (u : E7) :
    iteratedFDeriv ℝ j (fun w => c • g (p + ρ • w)) u = c • ρ ^ j • iteratedFDeriv ℝ j g (p + ρ • u) := by
  have e1 := atg_it_smul hc (fun w => g (p + ρ • w)) j u
  have e2 := iteratedFDeriv_comp_dilation ρ hρ (fun w => g (p + w)) j u
  have e3 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := g) j p (ρ • u)
  rw [e1]
  congr 1
  rw [show (fun w => g (p + ρ • w)) = fun w => (fun w' => g (p + w')) (ρ • w) from rfl, e2, e3]

/-- `C³` norm (exponent `0`) from pointwise bounds of the derivatives of orders `0..3` (copy of `cvr_holder3_of_enorm`). -/
theorem atm_holder3_of_enorm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set E7} (g : E7 → W)
    {M : ℝ≥0∞} (h : ∀ j ≤ 3, ∀ x ∈ s, ‖iteratedFDeriv ℝ j g x‖ₑ ≤ M) :
    holderENormOn 3 0 s g ≤ 6 * M := by
  have hS : ∀ j ≤ 3, (⨆ x ∈ s, ‖iteratedFDeriv ℝ j g x‖ₑ) ≤ M :=
    fun j hj => iSup₂_le fun x hx => h j hj x hx
  have hH : eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ 3 g)) ≤ 2 * M := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
    calc edist (iteratedFDeriv ℝ 3 g x) (iteratedFDeriv ℝ 3 g y)
        ≤ ‖iteratedFDeriv ℝ 3 g x‖ₑ + ‖iteratedFDeriv ℝ 3 g y‖ₑ := by
          rw [edist_eq_enorm_sub]; exact enorm_sub_le
      _ ≤ M + M := add_le_add (h 3 le_rfl x hx) (h 3 le_rfl y hy)
      _ = 2 * M := by rw [two_mul]
  unfold holderENormOn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  calc _ ≤ M + M + M + M + 2 * M := by
        gcongr
        · exact hS 0 (by norm_num)
        · exact hS 1 (by norm_num)
        · exact hS 2 (by norm_num)
        · exact hS 3 (by norm_num)
    _ = 6 * M := by ring

theorem atm_jets (c₀ A : ℝ) (hc : 0 < c₀) (hc1 : c₀ < 1) (hA : 0 < A) :
    ∃ C : ℝ, ∀ (D : G2Datum) (z : D.M) (Φz raw Φ : E7 → D.M) (p : E7) (s μ : ℝ),
      AtmSetup c₀ A D z Φz raw Φ p s μ →
      ContDiffOn ℝ 3 (fun q => s⁻¹ ^ 3 • chartReading Φ D.φ q) (ball p μ) →
      (∀ j ≤ 3, ∀ q ∈ ball p μ, ‖iteratedFDeriv ℝ j (fun q => s⁻¹ ^ 3 • chartReading Φ D.φ q) q‖ * μ ^ j ≤ A) →
      atmS A D z s * μ ≤ c₀ / 2 → ∀ η : E7 → E7, AtlLift c₀ Φ raw p (μ / 2) η →
      ∀ j, 1 ≤ j → j ≤ 3 → ∀ q ∈ ball p (μ / 2),
        ‖iteratedFDeriv ℝ j η q‖ * (μ / 2) ^ j ≤ C * (s / D.ρ z) * (μ / 2) := by
  set K1 : ℝ := 1 + A ^ 5 with hK1def
  have hK1 : 1 ≤ K1 := by have := pow_pos hA 5; linarith
  set A2 : ℝ := 6 * K1 ^ 3 * A with hA2def
  have hK13 : 1 ≤ K1 ^ 3 := one_le_pow₀ hK1
  have hA2 : 6 * A ≤ A2 := by rw [hA2def]; nlinarith
  have hA2pos : 0 < A2 := by positivity
  have hAA2 : A ≤ A2 := by linarith
  obtain ⟨C1, hC1⟩ := ShellReduceAux6.isometry_transfer_main A2
  refine ⟨K1 * max C1 0, ?_⟩
  intro D z Φz raw Φ p s μ S hcd hjet hsm η hη j hj1 hj3 q hq
  have hρz : 0 < D.ρ z := csAux_rho_pos D z
  have hs := S.hs
  have hμ0 := S.hRb
  set ρ : ℝ := μ / 2 with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρμ : ρ ≤ μ := by linarith
  have hSK : atmS A D z s = K1 * (s / D.ρ z) := rfl
  have hSpos := atmS_pos hA D z hs
  set κ : ℝ := atmS A D z s * ρ with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκc : κ ≤ c₀ / 4 := by rw [hκdef, hρdef]; nlinarith
  have hκ1 : κ < 1 := by linarith
  have hbd := atm_bound S hρ0 hρμ hη
  have hηκ : ∀ w ∈ ball p ρ, ‖η w‖ < κ := by
    intro w hw
    have h1 := hbd w hw
    rw [mem_ball, dist_eq_norm] at hw
    calc ‖η w‖ ≤ atmS A D z s * ‖w - p‖ := h1
      _ < atmS A D z s * ρ := by gcongr
  have hm1 : ∀ u ∈ ball (0 : E7) 1, p + ρ • u ∈ ball p ρ := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le]
    nlinarith
  have hm2 : ∀ u ∈ ball (0 : E7) 1, κ • u ∈ ball (0 : E7) (2 * c₀) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_smul, Real.norm_of_nonneg hκ0.le]
    nlinarith
  set f₁ : E7 → Alt 3 := fun q => s⁻¹ ^ 3 • chartReading Φ D.φ q with hf₁
  set f₂ : E7 → Alt 3 := fun q => (D.ρ z)⁻¹ ^ 3 • chartReading raw D.φ q with hf₂
  set ω₁ : E7 → Alt 3 := fun u => f₁ (p + ρ • u) with hω₁
  set ω₂ : E7 → Alt 3 := fun u => K1 ^ 3 • f₂ (κ • u) with hω₂
  set tt : E7 → E7 := fun u => κ⁻¹ • η (p + ρ • u) with htt
  have hU : ball (0 : E7) 1 ⊆ ball 0 1 := subset_rfl
  have hs1 : ContDiff ℝ ∞ (fun u : E7 => ρ • u) := contDiff_const_smul ρ
  have hs2 : ContDiff ℝ ∞ (fun u : E7 => κ • u) := contDiff_const_smul κ
  have hcomp1 : ContDiff ℝ ∞ (fun u : E7 => p + ρ • u) := contDiff_const.add hs1
  have hcomp1' : ContDiff ℝ 3 (fun u : E7 => p + ρ • u) := hcomp1.of_le (by simp)
  have hcomp2' : ContDiff ℝ 3 (fun u : E7 => κ • u) := hs2.of_le (by simp)
  -- smoothness
  have hc1' : ContDiffOn ℝ 3 ω₁ (ball 0 1) :=
    hcd.comp hcomp1'.contDiffOn (fun u hu => ball_subset_ball hρμ (hm1 u hu))
  have hc2' : ContDiffOn ℝ 3 ω₂ (ball 0 1) :=
    (S.hy.c3.comp hcomp2'.contDiffOn hm2).const_smul (K1 ^ 3)
  -- holder bounds
  have hh1 : holderENormOn 3 0 (ball 0 1) ω₁ ≤ ENNReal.ofReal A2 := by
    have hpt : ∀ i ≤ 3, ∀ u ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ i ω₁ u‖ₑ ≤ ENNReal.ofReal A := by
      intro i hi u hu
      have e := atm_it_resc hρ0 (1 : ℝ) one_ne_zero (fun q => f₁ q) p i u
      have e' : iteratedFDeriv ℝ i ω₁ u = ρ ^ i • iteratedFDeriv ℝ i f₁ (p + ρ • u) := by
        have : ω₁ = fun w => (1 : ℝ) • f₁ (p + ρ • w) := by funext w; simp [hω₁]
        rw [this, e, one_smul]
      rw [e', ← ofReal_norm, norm_smul, norm_pow, Real.norm_of_nonneg hρ0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hq' := hjet i hi _ (ball_subset_ball hρμ (hm1 u hu))
      rw [mem_ball_zero_iff] at hu
      have hρi : ρ ^ i ≤ μ ^ i := pow_le_pow_left₀ hρ0.le hρμ i
      calc ρ ^ i * ‖iteratedFDeriv ℝ i f₁ (p + ρ • u)‖ ≤ μ ^ i * ‖iteratedFDeriv ℝ i f₁ (p + ρ • u)‖ := by gcongr
        _ ≤ A := by rw [mul_comm]; exact hq'

    have := atm_holder3_of_enorm ω₁ hpt
    refine this.trans ?_
    rw [show (6 : ℝ≥0∞) * ENNReal.ofReal A = ENNReal.ofReal (6 * A) by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp]
    exact ENNReal.ofReal_le_ofReal hA2
  have hh2 : holderENormOn 3 0 (ball 0 1) ω₂ ≤ ENNReal.ofReal A2 := by
    have e : ω₂ = (K1 ^ 3) • (fun u => f₂ (κ • u)) := rfl
    rw [e]
    have h1 := holderENormOn_comp_smul 3 0 (lam := κ) (c := 1) hκ0 f₂
    have hmax : max 1 (κ ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ))) = 1 := by
      simp only [Nat.cast_ofNat, NNReal.coe_zero, add_zero]
      rw [show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact max_eq_left (pow_le_one₀ hκ0.le hκ1.le)
    rw [hmax, mul_one, ENNReal.ofReal_one, one_mul] at h1
    have h2 : holderENormOn 3 0 (ball (0 : E7) κ) f₂ ≤ ENNReal.ofReal A :=
      (holderENormOn_mono 3 0 (fun u hu => by
        rw [mem_ball_zero_iff] at hu ⊢; linarith) f₂).trans S.hy.bound
    calc _ ≤ ENNReal.ofReal (K1 ^ 3) * holderENormOn 3 0 (ball (0 : E7) 1) (fun u => f₂ (κ • u)) :=
          apa_holder_smul 3 0 _ _ (by positivity)
      _ ≤ ENNReal.ofReal (K1 ^ 3) * ENNReal.ofReal A := by gcongr; exact h1.trans h2
      _ = ENNReal.ofReal (K1 ^ 3 * A) := by rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal A2 := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hA2def]; nlinarith [mul_pos (pow_pos (by linarith : (0:ℝ) < K1) 3) hA]
  -- pointwise positivity and metric bounds
  have hp1 : ∀ u ∈ ball (0 : E7) 1, IsPositive (ω₁ u) ∧ ∀ v : E7, A2⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₁ u) v‖ ^ 2 := by
    intro u hu
    have hqm := ball_subset_ball hρμ (hm1 u hu)
    refine ⟨S.hpos _ hqm, fun v => le_trans ?_ (S.hlow _ hqm v)⟩
    gcongr
  have hp2 : ∀ u ∈ ball (0 : E7) 1, IsPositive (ω₂ u) ∧ ∀ v : E7, A2⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₂ u) v‖ ^ 2 := by
    intro u hu
    obtain ⟨hpos, hlow⟩ := S.hy.pos _ (hm2 u hu)
    have hK0 : 0 < K1 := by linarith
    refine ⟨csAux_isPositive_smul hpos hK0.ne', fun v => ?_⟩
    show A2⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (K1 ^ 3 • f₂ (κ • u)) v‖ ^ 2
    rw [apa_frame_smul hpos hK0, mul_pow]
    have h1 := hlow v
    have hK2 : 1 ≤ K1 ^ 2 := one_le_pow₀ hK1
    have hinv : A2⁻¹ ≤ A⁻¹ := inv_anti₀ hA hAA2
    calc A2⁻¹ * ‖v‖ ^ 2 ≤ A⁻¹ * ‖v‖ ^ 2 := by gcongr
      _ ≤ K1 ^ 2 * (A⁻¹ * ‖v‖ ^ 2) := by nlinarith [mul_nonneg (inv_nonneg.2 hA.le) (sq_nonneg ‖v‖)]
      _ ≤ _ := by gcongr
  -- the rescaled lift
  have hηc : ContDiffOn ℝ ∞ η (ball p ρ) := hη.1
  have httc : ContDiffOn ℝ ∞ tt (ball 0 1) :=
    ((hηc.comp hcomp1.contDiffOn (fun u hu => hm1 u hu))).const_smul κ⁻¹
  have httm : Set.MapsTo tt (ball (0 : E7) 1) (ball 0 1) := by
    intro u hu
    have h := hηκ _ (hm1 u hu)
    rw [mem_ball_zero_iff]
    show ‖κ⁻¹ • η (p + ρ • u)‖ < 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hκ0.le, inv_mul_lt_iff₀ hκ0]
    linarith
  have heq1 : ∀ u ∈ ball (0 : E7) 1, pullAlt (fderiv ℝ tt u) (ω₂ (tt u)) = ω₁ u := by
    intro u hu
    have hqb := hm1 u hu
    have hqμ : p + ρ • u ∈ ball p μ := ball_subset_ball hρμ hqb
    have hηd : DifferentiableAt ℝ η (p + ρ • u) :=
      (hηc.contDiffAt (isOpen_ball.mem_nhds hqb)).differentiableAt (by simp)
    have hw : η (p + ρ • u) ∈ ball (0 : E7) (2 * c₀) := (hη.2.1 _ hqb).1
    have hrawd : MDifferentiableAt 𝓘₇ 𝓘₇ raw (η (p + ρ • u)) :=
      (S.hy.smooth.contMDiffAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt (by simp)
    have hev : Φ =ᶠ[nhds (p + ρ • u)] raw ∘ η :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hqb) fun w hw => (hη.2.1 w hw).2.symm
    have hch := chartReading_chain D.φ (p + ρ • u) hev hrawd hηd
    have hD := atm_fderiv_resc (κ := κ) hηd
    have e2 : κ • tt u = η (p + ρ • u) := by
      show κ • κ⁻¹ • η (p + ρ • u) = _
      rw [smul_smul, mul_inv_cancel₀ hκ0.ne', one_smul]
    show pullAlt (fderiv ℝ (fun w => κ⁻¹ • η (p + ρ • w)) u) (K1 ^ 3 • f₂ (κ • tt u)) = f₁ (p + ρ • u)
    rw [hD, e2, atm_pull_smulL, atg_pull_smul]
    simp only [hf₂, hf₁]
    rw [atg_pull_smul, ← hch]
    rw [smul_smul, smul_smul]
    congr 1
    have hκeq : κ = K1 * (s / D.ρ z) * ρ := by rw [hκdef, hSK]
    rw [hκeq]
    field_simp
  have hmain := hC1 (ball 0 1) ω₁ ω₂ tt isOpen_ball hU hc1' hc2' hh1 hh2 hp1 hp2 httc httm heq1
  set u0 : E7 := ρ⁻¹ • (q - p) with hu0
  have hqu : p + ρ • u0 = q := by
    rw [hu0, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, add_sub_cancel]
  have hu0b : u0 ∈ ball (0 : E7) 1 := by
    rw [mem_ball_zero_iff, hu0, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, inv_mul_lt_iff₀ hρ0, mul_one]
    have := hq; rw [mem_ball_iff_norm] at this; exact this
  have h0 := hmain j hj1 (by omega) u0 hu0b
  have e3 := atm_it_resc hρ0 κ⁻¹ (inv_ne_zero hκ0.ne') η p j u0
  rw [hqu] at e3
  have e3' : iteratedFDeriv ℝ j tt u0 = κ⁻¹ • ρ ^ j • iteratedFDeriv ℝ j η q := e3
  rw [e3', norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hκ0.le, norm_pow,
    Real.norm_of_nonneg hρ0.le] at h0
  set T := ‖iteratedFDeriv ℝ j η q‖ with hT
  have hT0 : 0 ≤ T := norm_nonneg _
  have h1 : T * ρ ^ j ≤ κ * C1 := by
    have : κ⁻¹ * (ρ ^ j * T) ≤ C1 := h0
    have h2 : ρ ^ j * T ≤ κ * C1 := by
      rw [← div_eq_inv_mul, div_le_iff₀ hκ0] at this; linarith
    linarith
  calc T * ρ ^ j ≤ κ * C1 := h1
    _ ≤ κ * max C1 0 := by gcongr; exact le_max_left _ _
    _ = K1 * max C1 0 * (s / D.ρ z) * ρ := by rw [hκdef, hSK]; ring

end Approx
end EinsteinSmallDiameter
