import EinsteinSmallDiameter.Approx.AtlasEndRawAux1

/-!
# AtlasModelsCoreReadingCrudeAuxW4E1: copy of the `GHPtG`-dependent part of `AtlasEndRawAux1` for the centres
`GHPtW4` (lower radius `R₁ + 1`, scale `s ≤ g_s|x₀|/(8(R₁+2))`); declarations renamed `…G` → `…W4`.
-/

open scoped ContDiff Manifold

open Set

namespace EinsteinSmallDiameter

namespace Approx

open Construction Existence Nil AHEndModel

open Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The centres of the crude end charts: lower radius `R₁ + 1 ≤ |x₀|` paid for by the small scale
`s ≤ g_s|x₀|/(8(R₁+2))` (second conjunct); the other conjuncts are those of `GHPtG` in the same positions, so the copied
proofs that destructure `h` are unchanged. -/
def GHPtW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ) : Prop :=
  0 < s ∧ (AH.R₁ + 1 ≤ ‖x₀‖ ∧ s ≤ 1 / (8 * (AH.R₁ + 2)) * (P.gs * ‖x₀‖)) ∧ s ≤ P.gs * ‖x₀‖ ∧ P.gs * ‖x₀‖ ≤ hi ∧
    ‖x₀‖ / 2 ≤ ‖x₀‖ + (if north then x₀ 2 else -x₀ 2)




theorem w4_kappa_le {P : Params} {AH : AtiyahHitchinData} {north : Bool} {x₀ : E3} {s hi : ℝ}
    (h : GHPtW4 P AH north x₀ s hi) : ghκ P s ≤ ‖x₀‖ / (64 * (AH.R₁ + 2)) := by
  obtain ⟨hs, ⟨-, hθ⟩, -, -, -⟩ := h
  have hg := P.gs_pos
  have hR := AH.two_lt_R₁
  unfold ghκ
  rw [div_le_iff₀ (by positivity)]
  have e : ‖x₀‖ / (64 * (AH.R₁ + 2)) * (8 * P.gs) = 1 / (8 * (AH.R₁ + 2)) * (P.gs * ‖x₀‖) := by
    field_simp; ring
  rw [e]; exact hθ

theorem w4_ball_pt {P : Params} {AH : AtiyahHitchinData} {north : Bool} {x₀ : E3} {s hi : ℝ}
    (h : GHPtW4 P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 2) :
    ‖(x₀ + ghκ P s • ghX3 w) - x₀‖ ≤ ‖x₀‖ / (32 * (AH.R₁ + 2)) := by
  have hκ := w4_kappa_le h
  have hκ0 : 0 ≤ ghκ P s := by have := P.gs_pos; have := h.1; unfold ghκ; positivity
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκ0]
  have hR := AH.two_lt_R₁
  have e : ‖x₀‖ / (32 * (AH.R₁ + 2)) = 2 * (‖x₀‖ / (64 * (AH.R₁ + 2))) := by field_simp; ring
  rw [e]
  calc ghκ P s * ‖ghX3 w‖ ≤ ghκ P s * 2 :=
        mul_le_mul_of_nonneg_left ((u1_ghX3_norm_leG w).trans hw) hκ0
    _ ≤ 2 * (‖x₀‖ / (64 * (AH.R₁ + 2))) := by linarith

theorem w4_ball_pt8 {P : Params} {AH : AtiyahHitchinData} {north : Bool} {x₀ : E3} {s hi : ℝ}
    (h : GHPtW4 P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 2) :
    ‖(x₀ + ghκ P s • ghX3 w) - x₀‖ ≤ ‖x₀‖ / 8 := by
  refine (w4_ball_pt h w hw).trans ?_
  have hR := AH.two_lt_R₁
  apply div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by linarith)

theorem w4_hc {P : Params} {AH : AtiyahHitchinData} {north : Bool} {x₀ : E3} {s hi : ℝ}
    (h : GHPtW4 P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 2) :
    if north then 0 < ‖x₀ + ghκ P s • ghX3 w‖ + (x₀ + ghκ P s • ghX3 w) 2
      else 0 < ‖x₀ + ghκ P s • ghX3 w‖ - (x₀ + ghκ P s • ghX3 w) 2 := by
  obtain ⟨r1, r2, r3⟩ := u1_regionG north x₀ _ h.2.2.2.2 (w4_ball_pt8 h w hw)
  have : 0 < ‖x₀‖ := by have := h.2.1.1; have := AH.two_lt_R₁; linarith
  split_ifs at r3 ⊢ <;> linarith

/-- The radius on the `2`-ball of a crude end chart: `R₁ + 1/2 ≤ |z|² ≤ 9|x₀|/8`. -/
theorem w4_sqNorm {P : Params} {AH : AtiyahHitchinData} {north : Bool} {x₀ : E3} {s hi : ℝ} (ψ₀ : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 2) :
    AH.R₁ + 1 / 2 ≤ sqNorm (ghF P north x₀ ψ₀ s w) ∧ sqNorm (ghF P north x₀ ψ₀ s w) ≤ 9 / 8 * ‖x₀‖ ∧
      7 / 8 * ‖x₀‖ ≤ sqNorm (ghF P north x₀ ψ₀ s w) := by
  have hd := w4_ball_pt h w hw
  obtain ⟨r1, r2, -⟩ := u1_regionG north x₀ _ h.2.2.2.2 (w4_ball_pt8 h w hw)
  have := (u1_ghZ_specG north _ (ψ₀ + ghκ P s * w.ofLp 0) (w4_hc h w hw)).1
  unfold ghF
  rw [this]
  refine ⟨?_, r2, r1⟩
  have hR := AH.two_lt_R₁
  have hx := h.2.1.1
  have h1 : ‖x₀‖ - ‖x₀ + ghκ P s • ghX3 w‖ ≤ ‖(x₀ + ghκ P s • ghX3 w) - x₀‖ := by
    have := norm_sub_norm_le x₀ (x₀ + ghκ P s • ghX3 w)
    rwa [norm_sub_rev] at this
  have hb : 0 < 32 * (AH.R₁ + 2) := by linarith
  have h2 : ‖x₀‖ - ‖x₀‖ / (32 * (AH.R₁ + 2)) ≥ AH.R₁ + 1 / 2 := by
    rw [ge_iff_le, ← sub_nonneg]
    have e : ‖x₀‖ - ‖x₀‖ / (32 * (AH.R₁ + 2)) - (AH.R₁ + 1 / 2) =
        (‖x₀‖ * (32 * (AH.R₁ + 2) - 1) - (AH.R₁ + 1 / 2) * (32 * (AH.R₁ + 2))) / (32 * (AH.R₁ + 2)) := by
      field_simp
    rw [e]
    apply div_nonneg _ hb.le
    nlinarith
  linarith

theorem u1_ball_ptW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 1) :
    ‖(x₀ + ghκ P s • ghX3 w) - x₀‖ ≤ ‖x₀‖ / 8 := by
  obtain ⟨hs, -, hsle, -, -⟩ := h
  have hg := P.gs_pos
  have hκ : ghκ P s ≤ ‖x₀‖ / 8 := by
    unfold ghκ
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hκ0 : 0 ≤ ghκ P s := by unfold ghκ; positivity
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκ0]
  calc ghκ P s * ‖ghX3 w‖ ≤ ghκ P s * 1 := by
        apply mul_le_mul_of_nonneg_left _ hκ0
        exact (u1_ghX3_norm_leG w).trans hw
    _ ≤ ‖x₀‖ / 8 := by linarith


theorem u1_gh_ballW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) (v : E7) (hv : v ∈ Metric.ball (0 : E7) 1) :
    7 / 8 * ‖x₀‖ ≤ sqNorm (ghF P north x₀ ψ₀ s (wProj v)) ∧ sqNorm (ghF P north x₀ ψ₀ s (wProj v)) ≤ 9 / 8 * ‖x₀‖ := by
  have hv1 : ‖v‖ < 1 := by simpa using hv
  have hw : ‖wProj v‖ ≤ 1 := (prc_wProj_norm_le v).trans hv1.le
  have hd := u1_ball_ptW4 P AH north x₀ ψ₀ s hi h (wProj v) hw
  obtain ⟨r1, r2, r3⟩ := u1_regionG north x₀ _ h.2.2.2.2 hd
  have hc : if north then 0 < ‖x₀ + ghκ P s • ghX3 (wProj v)‖ + (x₀ + ghκ P s • ghX3 (wProj v)) 2
      else 0 < ‖x₀ + ghκ P s • ghX3 (wProj v)‖ - (x₀ + ghκ P s • ghX3 (wProj v)) 2 := by
    have : 0 < ‖x₀‖ := by have := h.2.1.1; have := AH.two_lt_R₁; linarith
    split_ifs at r3 ⊢ <;> linarith
  have := (u1_ghZ_specG north _ (ψ₀ + ghκ P s * (wProj v).ofLp 0) hc).1
  unfold ghF
  rw [this]
  exact ⟨r1, r2⟩




theorem u1_contDiffAt_ghFW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 1) :
    ContDiffAt ℝ ∞ (ghF P north x₀ ψ₀ s) w := by
  have hd := u1_ball_ptW4 P AH north x₀ ψ₀ s hi h w hw
  obtain ⟨r1, r2, r3⟩ := u1_regionG north x₀ _ h.2.2.2.2 hd
  have hc : if north then 0 < ‖x₀ + ghκ P s • ghX3 w‖ + (x₀ + ghκ P s • ghX3 w) 2
      else 0 < ‖x₀ + ghκ P s • ghX3 w‖ - (x₀ + ghκ P s • ghX3 w) 2 := by
    have : 0 < ‖x₀‖ := by have := h.2.1.1; have := AH.two_lt_R₁; linarith
    split_ifs at r3 ⊢ <;> linarith
  have hH : ContDiffAt ℝ ∞ (fun w : E4 => ghHopf north (x₀ + ghκ P s • ghX3 w)) w :=
    (u1_contDiffAt_hopfG north _ hc).comp w
      ((contDiffAt_const.add ((ghX3.contDiff.const_smul (ghκ P s)).contDiffAt)))
  have hp : ContDiff ℝ ∞ (fun w : E4 => Complex.exp (Complex.I * (((ψ₀ + ghκ P s * w.ofLp 0) / 4 : ℝ) : ℂ))) := by
    apply Complex.contDiff_exp.comp
    apply contDiff_const.mul
    apply Complex.ofRealCLM.contDiff.comp
    exact (contDiff_const.add (contDiff_const.mul (u1_contDiff_coord4G 0))).div_const 4
  exact hp.contDiffAt.smul hH





theorem u1_hcW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 1) :
    if north then 0 < ‖x₀ + ghκ P s • ghX3 w‖ + (x₀ + ghκ P s • ghX3 w) 2
      else 0 < ‖x₀ + ghκ P s • ghX3 w‖ - (x₀ + ghκ P s • ghX3 w) 2 := by
  have hd := u1_ball_ptW4 P AH north x₀ 0 s hi h w hw
  obtain ⟨r1, r2, r3⟩ := u1_regionG north x₀ _ h.2.2.2.2 hd
  have : 0 < ‖x₀‖ := by have := h.2.1.1; have := AH.two_lt_R₁; linarith
  split_ifs at r3 ⊢ <;> linarith


theorem u1_ghF_xhW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 1) (j : Fin 3) :
    xh (ghF P north x₀ ψ₀ s w) j = (x₀ + ghκ P s • ghX3 w) j := by
  have := (u1_ghZ_specG north _ (ψ₀ + ghκ P s * w.ofLp 0) (u1_hcW4 P AH north x₀ s hi h w hw)).2
  rw [← u1_ghX0_applyG]
  unfold ghF
  rw [this]


theorem u1_ghF_neW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) : ghHopf north x₀ ≠ 0 := by
  intro h0
  have hc := u1_hcW4 P AH north x₀ s hi h 0 (by simp)
  simp only [map_zero, smul_zero, add_zero] at hc
  have := (u1_ghZ_specG north x₀ ψ₀ hc).1
  have e : ghZ north x₀ ψ₀ = 0 := by unfold ghZ; rw [h0]; simp
  rw [e] at this
  have h2 : 0 < ‖x₀‖ := by have := h.2.1.1; have := AH.two_lt_R₁; linarith
  simp [sqNorm] at this
  linarith


theorem u1_injDerivW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) : Function.Injective (fderiv ℝ (ghF P north x₀ ψ₀ s) 0) := by
  have hF : ContDiffAt ℝ ∞ (ghF P north x₀ ψ₀ s) 0 := u1_contDiffAt_ghFW4 P AH north x₀ ψ₀ s hi h 0 (by simp)
  have hFd : DifferentiableAt ℝ (ghF P north x₀ ψ₀ s) 0 := hF.differentiableAt (by simp)
  have hκ : 0 < ghκ P s := by
    have := P.gs_pos; have := h.1; unfold ghκ; positivity
  rw [injective_iff_map_eq_zero]
  intro w hw
  -- step 1
  have hx3 : ∀ j : Fin 3, (ghX3 w) j = 0 := by
    intro j
    have heq : (fun w' => xh (ghF P north x₀ ψ₀ s w') j) =ᶠ[nhds (0 : E4)]
        (fun w' => x₀ j + ghκ P s * (ghX3 w') j) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E4) one_pos] with w' hw'
      have hw'1 : ‖w'‖ ≤ 1 := by simpa using hw'.out.le
      rw [u1_ghF_xhW4 P AH north x₀ ψ₀ s hi h w' hw'1 j]
      simp
    have h1 : HasFDerivAt (fun w' => xh (ghF P north x₀ ψ₀ s w') j)
        ((fderiv ℝ (fun z : C2 => xh z j) (ghF P north x₀ ψ₀ s 0)).comp (fderiv ℝ (ghF P north x₀ ψ₀ s) 0)) 0 :=
      ((u1_contDiff_xhG j).differentiable (by simp) _).hasFDerivAt.comp (0 : E4) hFd.hasFDerivAt
    have h2 : HasFDerivAt (fun w' : E4 => x₀ j + ghκ P s * (ghX3 w') j)
        (ghκ P s • ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp ghX3)) 0 := by
      have := (((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp ghX3).hasFDerivAt (x := (0 : E4))).const_smul (ghκ P s)
      exact this.const_add (x₀ j)
    have h3 := h1.unique (h2.congr_of_eventuallyEq heq)
    have h4 := congrArg (fun L => L w) h3
    simp only [ContinuousLinearMap.comp_apply, hw, map_zero, ContinuousLinearMap.smul_apply,
      smul_eq_mul] at h4
    have h5 : ghκ P s * (ghX3 w) j = 0 := by simpa using h4.symm
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact absurd h6 hκ.ne'
    · exact h6
  -- step 2
  have hx3' : ghX3 w = 0 := by ext j; exact hx3 j
  have hline : ∀ t : ℝ, ghF P north x₀ ψ₀ s (t • w) =
      Complex.exp (Complex.I * (((ψ₀ + ghκ P s * (t * w.ofLp 0)) / 4 : ℝ) : ℂ)) • ghHopf north x₀ := by
    intro t
    unfold ghF ghZ
    rw [prc_E4_smul]
    simp only [map_smul, hx3', smul_zero, add_zero]
  have h1 : HasDerivAt (fun t : ℝ => ghF P north x₀ ψ₀ s (t • w)) (fderiv ℝ (ghF P north x₀ ψ₀ s) 0 w) 0 := by
    have := hFd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).smul_const w) (by simp)
    rw [one_smul] at this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => ghF P north x₀ ψ₀ s (t • w))
      ((Complex.exp (Complex.I * (((ψ₀ + ghκ P s * (0 * w.ofLp 0)) / 4 : ℝ) : ℂ))
        * (Complex.I * ((ghκ P s * w.ofLp 0 / 4 : ℝ) : ℂ))) • ghHopf north x₀) 0 := by
    have hr : HasDerivAt (fun t : ℝ => (ψ₀ + ghκ P s * (t * w.ofLp 0)) / 4) (ghκ P s * w.ofLp 0 / 4) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const (w.ofLp 0)).const_mul (ghκ P s)).const_add ψ₀).div_const 4
      simpa using this
    have hc := (hr.ofReal_comp.const_mul Complex.I).cexp
    have := hc.smul_const (ghHopf north x₀)
    simp only [hline]
    exact this
  have h3 := h1.unique h2
  rw [hw] at h3
  have h0 := h3.symm
  rcases smul_eq_zero.1 h0 with h6 | h6
  · rcases mul_eq_zero.1 h6 with h7 | h7
    · exact absurd h7 (Complex.exp_ne_zero _)
    · rcases mul_eq_zero.1 h7 with h8 | h8
      · exact absurd h8 Complex.I_ne_zero
      · have h9 : ghκ P s * w.ofLp 0 / 4 = 0 := by exact_mod_cast h8
        have : w.ofLp 0 = 0 := by
          rcases mul_eq_zero.1 (by linarith : ghκ P s * w.ofLp 0 = 0) with h10 | h10
          · exact absurd h10 hκ.ne'
          · exact h10
        refine PiLp.ext (p := 2) (fun i => ?_)
        fin_cases i
        · exact this
        · exact hx3 0
        · exact hx3 1
        · exact hx3 2
  · exact absurd h6 (u1_ghF_neW4 P AH north x₀ ψ₀ s hi h)





theorem u1_end_R1W4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) (v : E7) (hv : v ∈ Metric.ball (0 : E7) 1) :
    AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s (wProj v)) := by
  have hv1 : ‖v‖ < 1 := by simpa using hv
  have := (w4_sqNorm ψ₀ h (wProj v) (by linarith [prc_wProj_norm_le v])).1
  linarith


theorem u1_endChartU_propsW4 (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ : ℝ)
    {s : ℝ} (h : GHPtW4 P AH north x₀ s (P.gs * ‖x₀‖)) :
    endChartU P AH n₀ north x₀ ψ₀ s 0 = (n₀, AH.endMap (ghZ north x₀ ψ₀)) ∧
      ContMDiffOn 𝓘₇ 𝓘₇ ∞ (endChartU P AH n₀ north x₀ ψ₀ s) (Metric.ball 0 1) ∧
      (mfderiv 𝓘₇ 𝓘₇ (endChartU P AH n₀ north x₀ ψ₀ s) 0).IsInvertible := by
  have hF : ∀ w : E4, ‖w‖ ≤ 1 → ContMDiffAt 𝓘₄ 𝓘(ℝ, C2) ∞ (ghF P north x₀ ψ₀ s) w := fun w hw =>
    (u1_contDiffAt_ghFW4 P AH north x₀ ψ₀ s _ h w hw).contMDiffAt
  have hcomp : ∀ v ∈ Metric.ball (0 : E7) 1,
      ContMDiffAt 𝓘₄ 𝓘₄ ∞ (fun w => AH.endMap (ghF P north x₀ ψ₀ s w)) (wProj v) := by
    intro v hv
    have hv1 : ‖v‖ < 1 := by simpa using hv
    have hw : ‖wProj v‖ ≤ 1 := (prc_wProj_norm_le v).trans hv1.le
    exact (endMap_contMDiffAt' AH (u1_end_R1W4 P AH north x₀ ψ₀ s _ h v hv)).comp (wProj v) (hF _ hw)
  have hz0 : (0 : E4).ofLp 0 = 0 := rfl
  refine ⟨by simp [endChartU, rawChart, ghF, hz0], ?_, ?_⟩
  · intro v hv
    exact (rawChart_contMDiffAt AH n₀ (chartT P n₀ s) _ v (hcomp v hv)).contMDiffWithinAt
  · have h0 : (0 : E7) ∈ Metric.ball (0 : E7) 1 := Metric.mem_ball_self one_pos
    have hz1 := u1_end_R1W4 P AH north x₀ ψ₀ s _ h 0 h0
    have hs : 0 < s := h.1
    refine rawChart_isInvertible AH n₀ (chartT P n₀ s) _ 0 (hcomp 0 h0) (chartT_inj P n₀ hs.ne') ?_
    have hw0 : wProj (0 : E7) = 0 := map_zero _
    have hz1' : AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s (0 : E4)) := by rw [hw0] at hz1; exact hz1
    refine prc_isInvertible_of_injective (E := E4) _ ?_
    rw [hw0]
    have hFd : MDifferentiableAt 𝓘₄ 𝓘(ℝ, C2) (ghF P north x₀ ψ₀ s) 0 := (hF 0 (by simp)).mdifferentiableAt (by simp)
    have hcomp' := mfderiv_comp (I := 𝓘₄) (I' := 𝓘(ℝ, C2)) (I'' := 𝓘₄) (0 : E4)
      ((endMap_contMDiffAt' AH hz1').mdifferentiableAt (by simp)) hFd
    have hd : mfderiv 𝓘₄ 𝓘(ℝ, C2) (ghF P north x₀ ψ₀ s) 0 = fderiv ℝ (ghF P north x₀ ψ₀ s) 0 := mfderiv_eq_fderiv
    have h3 : (mfderiv 𝓘₄ 𝓘₄ (fun w => AH.endMap (ghF P north x₀ ψ₀ s w)) 0 : E4 →L[ℝ] E4) =
        (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s 0)).comp (fderiv ℝ (ghF P north x₀ ψ₀ s) 0) := by
      rw [hd] at hcomp'; exact hcomp'
    rw [h3]
    exact (endMap_injDeriv AH hz1').comp (u1_injDerivW4 P AH north x₀ ψ₀ s _ h)



/-- **Unwrapped end chart.** The unwrapped end chart is centred, smooth on the unit ball, with invertible
differential at `0`. Proof: on the ball `|x − x₀| ≤ κ ≤ |x₀|/8`, so `|x| ≥ 7|x₀|/8 > R₁` (`sqNorm (ghZ x ψ) = |x|`) and
`|x| ± x³ ≥ 3|x₀|/4 > 0` (the square roots of `ghHopf` are smooth there); `endMap` smooth on `{R₁ < |z|²}` (`endMap_contMDiffAt'`);
`rawChart_contMDiffAt`, `rawChart_isInvertible` with `chartT_inj` and injectivity of `D ghF 0` (the four vectors
`∂_{x^a} hopf`, `i hopf/4` are independent: `dxh ∘ D hopf = id`, `θ(i z/4) = 1`, `θ ∘ D hopf = connection form`) composed with
`endMap_injDeriv`. -/
theorem endChartU_propsW4 (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ : ℝ) {s : ℝ}
    (h : GHPtW4 P AH north x₀ s (P.gs * ‖x₀‖)) :
    endChartU P AH n₀ north x₀ ψ₀ s 0 = (n₀, AH.endMap (ghZ north x₀ ψ₀)) ∧
      ContMDiffOn 𝓘₇ 𝓘₇ ∞ (endChartU P AH n₀ north x₀ ψ₀ s) (Metric.ball 0 1) ∧
      (mfderiv 𝓘₇ 𝓘₇ (endChartU P AH n₀ north x₀ ψ₀ s) 0).IsInvertible :=
  u1_endChartU_propsW4 P AH n₀ north x₀ ψ₀ h


/-- **R2 (`gh_ball`).** On the unit ball of an end chart, `7|x₀|/8 ≤ |z|² ≤ 9|x₀|/8`.
(`ExtGammaLeaves.gh_ball` is the same statement.) -/
theorem gh_ball_UW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) (v : E7) (hv : v ∈ Metric.ball (0 : E7) 1) :
    7 / 8 * ‖x₀‖ ≤ sqNorm (ghF P north x₀ ψ₀ s (wProj v)) ∧ sqNorm (ghF P north x₀ ψ₀ s (wProj v)) ≤ 9 / 8 * ‖x₀‖ :=
  u1_gh_ballW4 P AH north x₀ ψ₀ s hi h v hv


end Approx

end EinsteinSmallDiameter
