import EinsteinSmallDiameter.Approx.AtlasEndRawAux4
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW4E3

/-!
# AtlasModelsCoreReadingCrudeAuxW4E4: copy of the `GHPtG`-dependent part of `AtlasEndRawAux4` for the centres
`GHPtW4` (lower radius `R₁ + 1`, scale `s ≤ g_s|x₀|/(8(R₁+2))`); declarations renamed `…G` → `…W4`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate

open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter

namespace Approx

namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem ghF_nhds_xhW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) :
    ∀ᶠ w' in 𝓝 w, ∀ j : Fin 3, xh (ghF P north x₀ ψ₀ s w') j = (x₀ + ghκ P s • ghX3 w') j := by
  have h1 : ∀ᶠ w' in 𝓝 w, w' ∈ ball (0 : E4) 1 := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)
  have : ∀ᶠ w' in 𝓝 w, ‖w'‖ < 1 := h1.mono fun w' hw' ↦ by simpa using hw'
  filter_upwards [this] with w' hw' j
  exact u1_ghF_xhW4 P AH north x₀ ψ₀ s hi h w' hw'.le j


theorem ghF_dxW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (u : E4) (j : Fin 3) :
    dx j (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u) = ghκ P s * (ghX3 u) j := by
  have hF : DifferentiableAt ℝ (ghF P north x₀ ψ₀ s) w :=
    ((u1_contDiffAt_ghFW4 P AH north x₀ ψ₀ s hi h w hw.le).differentiableAt (by simp))
  have h1 : HasFDerivAt (fun z : C2 => xh z j) (dx j (ghF P north x₀ ψ₀ s w)) (ghF P north x₀ ψ₀ s w) :=
    ((u1_contDiff_xhG j).differentiable (by simp) _).hasFDerivAt
  have h2 := h1.comp w hF.hasFDerivAt
  have h3 : HasFDerivAt (fun w' : E4 => x₀ j + ghκ P s * (ghX3 w') j)
      (ghκ P s • ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp ghX3)) w := by
    have := (((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp ghX3).hasFDerivAt (x := w)).const_smul (ghκ P s)
    exact this.const_add (x₀ j)
  have heq : (fun w' : E4 => x₀ j + ghκ P s * (ghX3 w') j) =ᶠ[𝓝 w]
      ((fun z : C2 => xh z j) ∘ ghF P north x₀ ψ₀ s) := by
    filter_upwards [ghF_nhds_xhW4 P AH north x₀ ψ₀ s hi h hw] with w' hw'
    simp only [Function.comp, hw' j, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h4 := h2.unique (h3.congr_of_eventuallyEq heq.symm)
  have h5 := congrArg (fun L => L u) h4
  simpa using h5


theorem ghF_sqNorm_boundsW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {w : E4} (hw : ‖w‖ ≤ 1) :
    7 / 8 * ‖x₀‖ ≤ sqNorm (ghF P north x₀ ψ₀ s w) ∧ sqNorm (ghF P north x₀ ψ₀ s w) ≤ 9 / 8 * ‖x₀‖ := by
  have hd := u1_ball_ptW4 P AH north x₀ ψ₀ s hi h w hw
  obtain ⟨r1, r2, r3⟩ := u1_regionG north x₀ _ h.2.2.2.2 hd
  have hc := u1_hcW4 P AH north x₀ s hi h w hw
  have := (u1_ghZ_specG north _ (ψ₀ + ghκ P s * w.ofLp 0) hc).1
  unfold ghF
  rw [this]
  exact ⟨r1, r2⟩


theorem ghF_theta_exW4 : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtW4 P AH north x₀ s hi → ∀ w : E4, ‖w‖ < 1 → ∀ u : E4, ∃ γ : ℝ,
      theta (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u) = ghκ P s * u.ofLp 0 + γ ∧
        γ ^ 2 ≤ C₂ ^ 2 * (ghκ P s * ‖ghX3 u‖) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := ghF_iteratedFDeriv_apply_leW4
  refine ⟨7 * C, by positivity, fun P AH north x₀ ψ₀ s hi h w hw u ↦ ?_⟩
  have hF : DifferentiableAt ℝ (ghF P north x₀ ψ₀ s) w :=
    ((u1_contDiffAt_ghFW4 P AH north x₀ ψ₀ s hi h w hw.le).differentiableAt (by simp))
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1.1; linarith
  have hr0 : 0 < ‖x₀‖ := by linarith
  have hκ := ghκ_posG P h.1
  set κ := ghκ P s with hκdef
  set z := ghF P north x₀ ψ₀ s w with hz
  set u' : E4 := u - u.ofLp 0 • e0G with hu'
  have hudec : u = u.ofLp 0 • e0G + u' := by rw [hu']; abel
  have hlin : _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u =
      u.ofLp 0 • ((Complex.I * ((κ / 4 : ℝ) : ℂ)) • z) + _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u' := by
    conv_lhs => rw [hudec]
    rw [map_add, map_smul, ghF_dpsiG P north x₀ ψ₀ s w hF]
  have hzpos : 0 < sqNorm z := by
    have := (ghF_sqNorm_boundsW4 P AH north x₀ ψ₀ s hi h hw.le).1; linarith
  refine ⟨theta z (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u'), ?_, ?_⟩
  · rw [hlin, theta_add'G, theta_smul'G, theta_circleG z hzpos]
    ring
  · have hth := theta_sq_leG z (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u') hzpos
    have hu'0 : u'.ofLp 0 = 0 := by
      rw [hu']
      show u.ofLp 0 - (u.ofLp 0 • e0G).ofLp 0 = 0
      rw [prc_E4_smul, e0_ofLp0G]; ring
    have hu'3 : ghX3 u' = ghX3 u := by rw [hu', map_sub, map_smul, ghX3_e0G]; simp
    have hb := hC P AH north x₀ ψ₀ s hi h 1 (by norm_num) w hw.le ![u']
    rw [iteratedFDeriv_one_apply] at hb
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hu'0, hu'3, abs_zero, zero_add] at hb
    set e' := _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u' with he'
    have ht := (ghF_sqNorm_boundsW4 P AH north x₀ ψ₀ s hi h hw.le).1
    have hsq : (‖x₀‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖x₀‖ := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sq_sqrt hr0.le
    have hn2 : ‖e'‖ ^ 2 ≤ (C * κ ^ 1 * ‖x₀‖ ^ (1 / 2 : ℝ) * (‖ghX3 u‖ / ‖x₀‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hn3 : (C * κ ^ 1 * ‖x₀‖ ^ (1 / 2 : ℝ) * (‖ghX3 u‖ / ‖x₀‖)) ^ 2 =
        C ^ 2 * (κ * ‖ghX3 u‖) ^ 2 / ‖x₀‖ := by
      rw [mul_pow, mul_pow, mul_pow, hsq, div_pow]
      field_simp
    set Q := C ^ 2 * (κ * ‖ghX3 u‖) ^ 2 with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hn4 : ‖e'‖ ^ 2 ≤ Q := by
      refine hn2.trans ?_
      rw [hn3]
      exact div_le_self hQ0 hr1
    have ht' : 7 / 8 ≤ sqNorm z := by linarith
    calc theta z e' ^ 2 ≤ 32 * ‖e'‖ ^ 2 / sqNorm z := hth
      _ ≤ 32 * Q / (7 / 8) := by
          apply div_le_div₀ (by positivity) (by nlinarith) (by norm_num) ht'
      _ ≤ (7 * C) ^ 2 * (κ * ‖ghX3 u‖) ^ 2 := by
          rw [mul_pow, mul_assoc, ← hQ]
          nlinarith [hQ0]


/-- the model metric along the unwrapped chart: `g_TN(D ghF u, D ghF u) ≥ κ²‖u‖²/(5(1+C₂²))`. -/
theorem end_gtn_lowerW4 {C₂ : ℝ} (hC₂ : ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtW4 P AH north x₀ s hi → ∀ w : E4, ‖w‖ < 1 → ∀ u : E4, ∃ γ : ℝ,
      theta (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u) = ghκ P s * u.ofLp 0 + γ ∧
        γ ^ 2 ≤ C₂ ^ 2 * (ghκ P s * ‖ghX3 u‖) ^ 2)
    (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (u : E4) :
    ghκ P s ^ 2 * ‖u‖ ^ 2 / (24 * (1 + C₂ ^ 2)) ≤
      normSqP GTN (ghF P north x₀ ψ₀ s w)
        (fun a ↦ ucoord a (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u)) := by
  have hR := AH.two_lt_R₁
  have hr4 : 5 / 2 < ‖x₀‖ := by have := h.2.1.1; linarith
  have ht := (ghF_sqNorm_boundsW4 P AH north x₀ ψ₀ s hi h hw.le).1
  have ht' : 35 / 16 ≤ sqNorm (ghF P north x₀ ψ₀ s w) := by linarith
  have hzpos : 0 < sqNorm (ghF P north x₀ ψ₀ s w) := by linarith
  obtain ⟨γ, hγ1, hγ2⟩ := hC₂ P AH north x₀ ψ₀ s hi h w hw u
  rw [gtn_quad_eq _ hzpos, hγ1, ghF_dxW4 P AH north x₀ ψ₀ s hi h hw u 0, ghF_dxW4 P AH north x₀ ψ₀ s hi h hw u 1,
    ghF_dxW4 P AH north x₀ ψ₀ s hi h hw u 2]
  obtain ⟨hV1, hV2⟩ := Vfun_boundsG _ ht'
  have hq := quad_lbG (Vfun (ghF P north x₀ ψ₀ s w)) (ghκ P s * ‖ghX3 u‖) (ghκ P s * u.ofLp 0) γ C₂ hV1 hV2 hγ2
  have e1 : (ghκ P s * ‖ghX3 u‖) ^ 2 + (ghκ P s * u.ofLp 0) ^ 2 = ghκ P s ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sq_E4G u]; ring
  rw [e1] at hq
  refine hq.trans (le_of_eq ?_)
  have e2 : (ghκ P s * ‖ghX3 u‖) ^ 2 = ghκ P s ^ 2 * ((ghX3 u) 0 ^ 2 + (ghX3 u) 1 ^ 2 + (ghX3 u) 2 ^ 2) := by
    rw [mul_pow, ← u1_normsqG]
  rw [e2]
  ring


theorem end_metric_lowerW4 (AH : AtiyahHitchinData) :
    ∃ m : ℝ, 0 < m ∧ ∀ (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ), GHPtW4 P AH north x₀ s hi →
      ∀ p ∈ ball (0 : E7) 1, ∀ u : E4,
        m * ghκ P s ^ 2 * ‖u‖ ^ 2 ≤ ‖(mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj p)) u‖ ^ 2 := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := ghF_theta_exW4
  obtain ⟨t₁, ht₁4, ht₁⟩ := exists_t1G (AH.C 0) AH.c AH.c_pos
  have hR := AH.two_lt_R₁
  obtain ⟨l, hl, hlow⟩ := pullMetric_lower_compact AH (AH.R₁ + 1 / 2) t₁ (by linarith)
  have hK : 0 < 24 * (1 + C₂ ^ 2) := by positivity
  set m := min (1 / (48 * (1 + C₂ ^ 2))) (l / (4608 * t₁ * (1 + C₂ ^ 2))) with hm
  have ht1pos' : 0 < t₁ := by linarith
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  refine ⟨m, hm0, fun P north x₀ ψ₀ s hi h p hp u ↦ ?_⟩
  have hv1 : ‖p‖ < 1 := by simpa using hp
  have hw : ‖wProj p‖ < 1 := lt_of_le_of_lt (prc_wProj_norm_le p) hv1
  have hnorm : ‖(mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj p)) u‖ ^ 2 =
      normSqP (pullMetric AH.endMap) (ghF P north x₀ ψ₀ s (wProj p))
        (fun a ↦ ucoord a (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj p) u)) := by
    rw [fEnd_mfderivW4 P AH north x₀ ψ₀ s hi h hp]
    exact endMap_norm_sq AH (ghF P north x₀ ψ₀ s (wProj p)) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj p) u)
  rw [hnorm]
  set z := ghF P north x₀ ψ₀ s (wProj p) with hz
  set e : C2 := _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj p) u with he
  have hG := end_gtn_lowerW4 hC₂ P AH north x₀ ψ₀ s hi h hw u
  rw [← hz, ← he] at hG
  have hbd := ghF_sqNorm_boundsW4 P AH north x₀ ψ₀ s hi h hw.le
  rw [← hz] at hbd
  have ht4 : AH.R₁ + 1 / 2 ≤ sqNorm z := by
    have := (w4_sqNorm ψ₀ h (wProj p) (by linarith)).1
    rw [← hz] at this; exact this
  have htpos : 0 < sqNorm z := by linarith
  have hκ2 : 0 ≤ ghκ P s ^ 2 * ‖u‖ ^ 2 := by positivity
  by_cases hbig : t₁ ≤ sqNorm z
  · -- exponentially close to the model
    have hz4 : 4 ≤ sqNorm z := ht₁4.trans hbig
    have hclose := AH.metric_close 0 z (by linarith)
    rw [norm_iteratedFDeriv_zero] at hclose
    have hent : ∀ a b, |pullMetric AH.endMap z a b - GTN z a b| ≤ AH.C 0 * Real.exp (-AH.c * sqNorm z) := by
      intro a b
      have := (norm_le_pi_norm ((pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)) a) b).trans
        (norm_le_pi_norm (pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)) a)
      have h2 : |pullMetric AH.endMap z a b - GTN z a b| ≤
          ‖pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)‖ := by
        simpa [GTN] using this
      exact h2.trans hclose
    have hεt : AH.C 0 * Real.exp (-AH.c * sqNorm z) * sqNorm z ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left (AH.C 0) 0) (Real.exp_pos _).le)
        htpos.le).trans (ht₁ _ hbig)
    have hhalf := metric_ge_half (GTN z) (pullMetric AH.endMap z) (sqNorm z) hz4
      (fun x ↦ QG_lower z hz4 x) _ hent hεt (fun a ↦ ucoord a e)
    have hQ : QF (GTN z) (fun a ↦ ucoord a e) = normSqP GTN z (fun a ↦ ucoord a e) := rfl
    have hQP : QF (pullMetric AH.endMap z) (fun a ↦ ucoord a e) =
        normSqP (pullMetric AH.endMap) z (fun a ↦ ucoord a e) := rfl
    rw [hQ, hQP] at hhalf
    have hm1 : m ≤ 1 / (48 * (1 + C₂ ^ 2)) := min_le_left _ _
    calc m * ghκ P s ^ 2 * ‖u‖ ^ 2 = m * (ghκ P s ^ 2 * ‖u‖ ^ 2) := by ring
      _ ≤ 1 / (48 * (1 + C₂ ^ 2)) * (ghκ P s ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_right hm1 hκ2
      _ = (ghκ P s ^ 2 * ‖u‖ ^ 2 / (24 * (1 + C₂ ^ 2))) / 2 := by field_simp; ring
      _ ≤ normSqP GTN z (fun a ↦ ucoord a e) / 2 := by linarith
      _ ≤ _ := hhalf
  · push Not at hbig
    have hz3 : 35 / 16 ≤ sqNorm z := by
      linarith
    have hP := hlow z ht4 hbig.le (fun a ↦ ucoord a e)
    have hU := QG_upperG z hz3 (fun a ↦ ucoord a e)
    have ht1pos : 0 < t₁ := by linarith
    have hm2 : m ≤ l / (4608 * t₁ * (1 + C₂ ^ 2)) := min_le_right _ _
    have hGt : normSqP GTN z (fun a ↦ ucoord a e) ≤ 192 * t₁ * AHEndAux.eNorm (fun a ↦ ucoord a e) := by
      refine hU.trans ?_
      have := eNorm_nonneg (fun a ↦ ucoord a e)
      nlinarith
    have hlg : l * normSqP GTN z (fun a ↦ ucoord a e) ≤
        192 * t₁ * normSqP (pullMetric AH.endMap) z (fun a ↦ ucoord a e) := by
      have h1 := mul_le_mul_of_nonneg_left hP (show 0 ≤ 192 * t₁ by positivity)
      have h2 := mul_le_mul_of_nonneg_left hGt hl.le
      nlinarith
    have hlg' : l / (192 * t₁) * normSqP GTN z (fun a ↦ ucoord a e) ≤
        normSqP (pullMetric AH.endMap) z (fun a ↦ ucoord a e) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    calc m * ghκ P s ^ 2 * ‖u‖ ^ 2 = m * (ghκ P s ^ 2 * ‖u‖ ^ 2) := by ring
      _ ≤ l / (4608 * t₁ * (1 + C₂ ^ 2)) * (ghκ P s ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_right hm2 hκ2
      _ = l / (192 * t₁) * (ghκ P s ^ 2 * ‖u‖ ^ 2 / (24 * (1 + C₂ ^ 2))) := by field_simp; ring
      _ ≤ l / (192 * t₁) * normSqP GTN z (fun a ↦ ucoord a e) := by
          apply mul_le_mul_of_nonneg_left hG (by positivity)
      _ ≤ _ := hlg'


end Phi1RR2

end Approx

end EinsteinSmallDiameter
