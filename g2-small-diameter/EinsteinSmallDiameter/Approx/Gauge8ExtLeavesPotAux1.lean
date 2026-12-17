import EinsteinSmallDiameter.Approx.Gauge8ExtDefs
import EinsteinSmallDiameter.Approx.CFBoundAux4

/-!
# Order-6 unit-scale atoms: copies of `CFBoundAux3/4` with `k ≤ 6`, `Finset.range 7`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.GaugeExtX.PotAux1
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials
open EinsteinSmallDiameter.Approx.BulkTorsion

theorem cfb_logNorm_bound6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
    ‖iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖w‖) v‖ ≤ C * (‖v‖⁻¹) ^ k := by
  choose C hC using cfb_logNorm_sphere_bound
  refine ⟨∑ k ∈ Finset.range 7, |C k|, by positivity, ?_⟩
  intro v hv k hk1 hk6
  have hs : 0 < ‖v‖ := norm_pos_iff.2 hv
  set s := ‖v‖ with hsdef
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := s⁻¹ • ContinuousLinearMap.id ℝ _
  have hM : ‖M‖ ≤ s⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
    simp [M, norm_smul, abs_of_pos hs]
  have hMv : ‖M v‖ = 1 := by
    simp only [M, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hs)]
    exact inv_mul_cancel₀ hs.ne'
  have hev : (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖w‖) =ᶠ[nhds v]
      fun w => (fun u : EuclideanSpace ℝ (Fin 2) => Real.log ‖u‖) (M w) + Real.log s := by
    have : {w : EuclideanSpace ℝ (Fin 2) | w ≠ 0} ∈ nhds v := isOpen_ne.mem_nhds hv
    filter_upwards [this] with w hw
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    simp only [M, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
    rw [Real.log_mul (inv_ne_zero hs.ne') hw', Real.log_inv]
    ring
  have hFM : ContDiffAt ℝ ∞ ((fun u : EuclideanSpace ℝ (Fin 2) => Real.log ‖u‖) ∘ M) v :=
    (cfb_logNorm_contDiffOn.contDiffAt (isOpen_ne.mem_nhds (by
      intro h; rw [h] at hMv; simp at hMv))).comp v M.contDiff.contDiffAt
  have h1 := (hev.iteratedFDeriv ℝ k).self_of_nhds
  rw [h1]
  have h2 : iteratedFDeriv ℝ k (fun w => (fun u : EuclideanSpace ℝ (Fin 2) => Real.log ‖u‖) (M w) + Real.log s) v =
      iteratedFDeriv ℝ k ((fun u : EuclideanSpace ℝ (Fin 2) => Real.log ‖u‖) ∘ M) v := by
    have hsum : (fun w => (fun u : EuclideanSpace ℝ (Fin 2) => Real.log ‖u‖) (M w) + Real.log s) =
        ((fun u : EuclideanSpace ℝ (Fin 2) => Real.log ‖u‖) ∘ M) + fun _ => Real.log s := rfl
    rw [hsum, iteratedFDeriv_add_apply (hFM.of_le (by exact_mod_cast le_top)) contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero]
  rw [h2]
  refine (cfb_iter_comp_right _ _ isOpen_ne cfb_logNorm_contDiffOn M v (by
    intro h; rw [h] at hMv; simp at hMv) k).trans ?_
  have hCk : C k ≤ ∑ j ∈ Finset.range 7, |C j| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  have h3 := hC k (M v) hMv
  calc ‖iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖w‖) (M v)‖ * ‖M‖ ^ k
      ≤ (∑ j ∈ Finset.range 7, |C j|) * (s⁻¹) ^ k := by
        apply mul_le_mul (h3.trans hCk) (pow_le_pow_left₀ (norm_nonneg _) hM k) (by positivity) (by positivity)
    _ = _ := by rw [hsdef]

theorem cfb_log_rhoAx_bound6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Assembly.Potentials.E3, 0 < rhoAx Y → ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
    ‖iteratedFDeriv ℝ k (fun Y => Real.log (rhoAx Y)) Y‖ ≤ C * (rhoAx Y)⁻¹ ^ k := by
  obtain ⟨C, hC0, hC⟩ := cfb_logNorm_bound6
  refine ⟨C, hC0, fun Y hY k hk1 hk6 => ?_⟩
  have hne : projE32 Y ≠ 0 := by
    intro h; have := norm_projE32 Y; rw [h, norm_zero] at this; linarith
  have hfun : (fun Y => Real.log (rhoAx Y)) = (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖w‖) ∘ projE32 := by
    funext Y; simp [norm_projE32]
  rw [hfun]
  refine (cfb_iter_comp_right _ _ isOpen_ne cfb_logNorm_contDiffOn projE32 Y hne k).trans ?_
  have h1 := hC (projE32 Y) hne k hk1 hk6
  rw [norm_projE32] at h1
  calc _ ≤ (C * (rhoAx Y)⁻¹ ^ k) * ‖projE32‖ ^ k := mul_le_mul h1 le_rfl (by positivity) (by positivity)
    _ ≤ (C * (rhoAx Y)⁻¹ ^ k) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_one₀ (norm_nonneg _) norm_projE32_le
    _ = _ := mul_one _

theorem cfb_array_far6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Assembly.Potentials.E3, 1 / 2 ≤ rhoAx Y →
    |arrayPot Y| ≤ C * (1 + Real.log (1 + rhoAx Y)) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      ‖iteratedFDeriv ℝ k arrayPot Y‖ ≤ C * (1 + rhoAx Y)⁻¹ ^ k := by
  obtain ⟨Cu, hCu⟩ := Assembly.Potentials.arrayPot_osc_decay
  obtain ⟨CL, hCL0, hCL⟩ := cfb_log_rhoAx_bound6
  choose D hD0 hD using cfb_exp_decay
  have hγ := abs_nonneg Real.eulerMascheroniConstant
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hl4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  refine ⟨(|Cu| + 2 * Real.log 2 + 2 * Real.log 4 + 2 * |Real.eulerMascheroniConstant| + 2) +
    ∑ k ∈ Finset.range 7, (|Cu| * D k + 2 * CL * 3 ^ k),
    add_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => by have := hD0 k; positivity)), fun Y hY => ?_⟩
  have hρ : 0 < rhoAx Y := by linarith
  set ρ := rhoAx Y with hρdef
  have hYn : Y ∉ charges := fun hc => by have := Assembly.PotentialDecay.rhoAx_charge hc; linarith
  set U : Assembly.Potentials.E3 → ℝ := fun Y => arrayPot Y - (2 * Real.log (rhoAx Y / 4) +
    2 * Real.eulerMascheroniConstant) with hU
  have hopen : IsOpen chargesᶜ := Assembly.Potentials.isClosed_charges.isOpen_compl
  have hcd : ContDiffOn ℝ ∞ arrayPot chargesᶜ := Assembly.Potentials.arrayPot_props.1.of_le (by exact_mod_cast le_top)
  have hAP : ContDiffAt ℝ ∞ arrayPot Y := hcd.contDiffAt (hopen.mem_nhds hYn)
  have hLd := contDiffAt_log_rhoAx Y hρ
  have hpos : ∀ᶠ Y' in nhds Y, 0 < rhoAx Y' :=
    Assembly.PotentialDecay.continuous_rhoAx.continuousAt.eventually (lt_mem_nhds hρ)
  have hlogeq : ∀ᶠ Y' in nhds Y, Real.log (rhoAx Y' / 4) = Real.log (rhoAx Y') - Real.log 4 := by
    filter_upwards [hpos] with Y' h
    rw [Real.log_div h.ne' (by norm_num)]
  have hUd : ContDiffAt ℝ ∞ U Y := by
    have : U =ᶠ[nhds Y] fun Y' => arrayPot Y' - (2 * (Real.log (rhoAx Y') - Real.log 4) +
        2 * Real.eulerMascheroniConstant) := by
      filter_upwards [hlogeq] with Y' h
      simp only [hU, h]
    refine ContDiffAt.congr_of_eventuallyEq ?_ this
    exact hAP.sub (((hLd.sub contDiffAt_const).const_smul (2 : ℝ)).add contDiffAt_const)
  have hsplit : arrayPot =ᶠ[nhds Y] (U + (2 : ℝ) • fun Y => Real.log (rhoAx Y)) +
      fun _ => (-(2 * Real.log 4) + 2 * Real.eulerMascheroniConstant) := by
    filter_upwards [hlogeq] with Y' h
    simp only [hU, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hinv : ∀ k : ℕ, ρ⁻¹ ^ k ≤ 3 ^ k * (1 + ρ)⁻¹ ^ k := by
    intro k
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hρ (by linarith)]
    nlinarith
  have hexp1 : Real.exp (-Real.pi * ρ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have hP : 0 < (1 + ρ)⁻¹ := by positivity
  have hsum : ∀ k ∈ Finset.range 7, 0 ≤ |Cu| * D k + 2 * CL * 3 ^ k := fun k _ => by
    have := hD0 k; positivity
  have hle : ∀ k ∈ Finset.range 7, (|Cu| * D k + 2 * CL * 3 ^ k) ≤
      ∑ k ∈ Finset.range 7, (|Cu| * D k + 2 * CL * 3 ^ k) :=
    fun k hk => Finset.single_le_sum (f := fun k => |Cu| * D k + 2 * CL * 3 ^ k) hsum hk
  refine ⟨?_, fun k hk1 hk6 => ?_⟩
  · -- order zero
    have h0 := hCu 0 (by norm_num) Y hY
    simp only [norm_iteratedFDeriv_zero] at h0
    have hUY : |U Y| ≤ |Cu| := by
      have : |U Y| ≤ Cu * Real.exp (-Real.pi * ρ) := h0
      calc |U Y| ≤ Cu * Real.exp (-Real.pi * ρ) := this
        _ ≤ |Cu| * Real.exp (-Real.pi * ρ) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |Cu| * 1 := mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
        _ = |Cu| := mul_one _
    have hlog : |Real.log ρ| ≤ Real.log (1 + ρ) + Real.log 2 := by
      have h1 : Real.log ρ ≤ Real.log (1 + ρ) := Real.log_le_log hρ (by linarith)
      have h2 : -Real.log 2 ≤ Real.log ρ := by
        rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
      have h3 : 0 ≤ Real.log (1 + ρ) := Real.log_nonneg (by linarith)
      rw [abs_le]; constructor <;> linarith
    have e : arrayPot Y = U Y + (2 * (Real.log ρ - Real.log 4) + 2 * Real.eulerMascheroniConstant) := by
      simp only [hU]; rw [Real.log_div hρ.ne' (by norm_num)]; ring
    rw [e]
    have hl1p : 0 ≤ Real.log (1 + ρ) := Real.log_nonneg (by linarith)
    have hab : |2 * (Real.log ρ - Real.log 4) + 2 * Real.eulerMascheroniConstant| ≤
        2 * (Real.log (1 + ρ) + Real.log 2) + 2 * Real.log 4 + 2 * |Real.eulerMascheroniConstant| := by
      have := abs_add_le (2 * (Real.log ρ - Real.log 4)) (2 * Real.eulerMascheroniConstant)
      have h2 : |2 * (Real.log ρ - Real.log 4)| ≤ 2 * (Real.log (1 + ρ) + Real.log 2) + 2 * Real.log 4 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_sub (Real.log ρ) (Real.log 4)
        rw [abs_of_pos hl4] at this
        nlinarith
      have h3 : |2 * Real.eulerMascheroniConstant| = 2 * |Real.eulerMascheroniConstant| := by
        rw [abs_mul]; norm_num
      linarith
    have hS : 0 ≤ ∑ k ∈ Finset.range 7, (|Cu| * D k + 2 * CL * 3 ^ k) := Finset.sum_nonneg hsum
    calc |U Y + (2 * (Real.log ρ - Real.log 4) + 2 * Real.eulerMascheroniConstant)|
        ≤ |U Y| + |2 * (Real.log ρ - Real.log 4) + 2 * Real.eulerMascheroniConstant| := abs_add_le _ _
      _ ≤ _ := by
        have k1 := mul_nonneg hS (by linarith : 0 ≤ 1 + Real.log (1 + ρ))
        have k2 := mul_nonneg (by positivity : 0 ≤ |Cu| + 2 * Real.log 2 + 2 * Real.log 4 +
          2 * |Real.eulerMascheroniConstant|) hl1p
        nlinarith
  · -- orders 1..3
    have hev := (hsplit.iteratedFDeriv ℝ k).self_of_nhds
    have hg : ContDiffAt ℝ k ((2 : ℝ) • fun Y => Real.log (rhoAx Y)) Y :=
      (hLd.const_smul (2 : ℝ)).of_le (by exact_mod_cast le_top)
    have hUk : ContDiffAt ℝ k U Y := hUd.of_le (by exact_mod_cast le_top)
    have hf1 : ContDiffAt ℝ k (U + (2 : ℝ) • fun Y => Real.log (rhoAx Y)) Y := hUk.add hg
    rw [hev, iteratedFDeriv_add_apply hf1 contDiffAt_const,
      iteratedFDeriv_add_apply (f := U) (g := (2 : ℝ) • fun Y => Real.log (rhoAx Y)) hUk hg,
      iteratedFDeriv_const_smul_apply (hLd.of_le (by exact_mod_cast le_top)),
      iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.add_apply, Pi.zero_apply, add_zero]
    have h1 := hCu k (by omega) Y hY
    have h2 := hCL Y hρ k hk1 hk6
    have h3 := hD k ρ hY
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have hk' : (|Cu| * D k + 2 * CL * 3 ^ k) * (1 + ρ)⁻¹ ^ k ≤
        (∑ k ∈ Finset.range 7, (|Cu| * D k + 2 * CL * 3 ^ k)) * (1 + ρ)⁻¹ ^ k :=
      mul_le_mul_of_nonneg_right (hle k (Finset.mem_range.2 (by omega))) (by positivity)
    have h4 : ‖iteratedFDeriv ℝ k U Y‖ ≤ |Cu| * (D k * (1 + ρ)⁻¹ ^ k) := by
      calc _ ≤ Cu * Real.exp (-Real.pi * ρ) := h1
        _ ≤ |Cu| * Real.exp (-Real.pi * ρ) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |Cu| * (D k * (1 + ρ)⁻¹ ^ k) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have h5 : ‖(2 : ℝ)‖ * ‖iteratedFDeriv ℝ k (fun Y => Real.log (rhoAx Y)) Y‖ ≤
        2 * CL * 3 ^ k * (1 + ρ)⁻¹ ^ k := by
      have : ‖(2 : ℝ)‖ = 2 := by norm_num
      rw [this]
      calc 2 * ‖iteratedFDeriv ℝ k (fun Y => Real.log (rhoAx Y)) Y‖ ≤ 2 * (CL * ρ⁻¹ ^ k) := by linarith
        _ ≤ 2 * (CL * (3 ^ k * (1 + ρ)⁻¹ ^ k)) := by
            have := hinv k; nlinarith [mul_le_mul_of_nonneg_left this hCL0]
        _ = _ := by ring
    have hC0 : 0 ≤ |Cu| + 2 * Real.log 2 + 2 * Real.log 4 + 2 * |Real.eulerMascheroniConstant| + 2 := by positivity
    have := mul_nonneg hC0 (pow_nonneg hP.le k)
    rw [add_mul]
    nlinarith

theorem cfb_array_unit6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Assembly.Potentials.E3,
    (∀ j : ℤ, 1 / 64 ≤ ‖Y - ((2 * j : ℝ)) • ez‖) →
    |arrayPot Y| ≤ C * (1 + Real.log (1 + rhoAx Y)) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      ‖iteratedFDeriv ℝ k arrayPot Y‖ ≤ C * (1 + rhoAx Y)⁻¹ ^ k := by
  obtain ⟨Cf, hCf0, hCf⟩ := cfb_array_far6
  choose M hM using cfb_array_near_bound
  refine ⟨Cf + ∑ k ∈ Finset.range 7, |M k| * (3 / 2) ^ k, add_nonneg hCf0 (Finset.sum_nonneg (fun k _ => by positivity)),
    fun Y hd => ?_⟩
  have hS : 0 ≤ ∑ k ∈ Finset.range 7, |M k| * (3 / 2) ^ k := Finset.sum_nonneg (fun k _ => by positivity)
  have hρ0 : 0 ≤ rhoAx Y := Real.sqrt_nonneg _
  by_cases hρ : 1 / 2 ≤ rhoAx Y
  · obtain ⟨h0, hk⟩ := hCf Y hρ
    refine ⟨?_, fun k hk1 hk6 => ?_⟩
    · have l0 : 0 ≤ Real.log (1 + rhoAx Y) := Real.log_nonneg (by linarith)
      have := mul_nonneg hS (by linarith : 0 ≤ 1 + Real.log (1 + rhoAx Y))
      nlinarith
    · have := mul_nonneg hS (pow_nonneg (inv_nonneg.2 (by linarith : 0 ≤ 1 + rhoAx Y)) k)
      have := hk k hk1 hk6
      nlinarith
  · push_neg at hρ
    have hρ' : rhoAx Y ≤ 1 / 2 := hρ.le
    have hP : (2 / 3 : ℝ) ≤ (1 + rhoAx Y)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hnear : ∀ k ∈ Finset.range 7, |M k| * (3 / 2) ^ k ≤ ∑ k ∈ Finset.range 7, |M k| * (3 / 2) ^ k :=
      fun k hk => Finset.single_le_sum (f := fun k => |M k| * (3 / 2) ^ k) (fun k _ => by positivity) hk
    refine ⟨?_, fun k hk1 hk6 => ?_⟩
    · have := hM 0 Y hρ' hd
      simp only [norm_iteratedFDeriv_zero] at this
      have l0 : 0 ≤ Real.log (1 + rhoAx Y) := Real.log_nonneg (by linarith)
      have h1 : |arrayPot Y| ≤ |M 0| := this.trans (le_abs_self _)
      have h2 := hnear 0 (by simp)
      simp at h2
      have := mul_nonneg hCf0 (by linarith : 0 ≤ 1 + Real.log (1 + rhoAx Y))
      have := mul_nonneg hS l0
      nlinarith
    · have h1 := hM k Y hρ' hd
      have h2 := hnear k (Finset.mem_range.2 (by omega))
      have h3 : (2 / 3 : ℝ) ^ k ≤ (1 + rhoAx Y)⁻¹ ^ k := pow_le_pow_left₀ (by norm_num) hP k
      have h4 : (3 / 2 : ℝ) ^ k * (2 / 3) ^ k = 1 := by rw [← mul_pow]; norm_num
      have h5 : ‖iteratedFDeriv ℝ k arrayPot Y‖ ≤ |M k| * (3 / 2) ^ k * (1 + rhoAx Y)⁻¹ ^ k := by
        calc _ ≤ |M k| := h1.trans (le_abs_self _)
          _ = |M k| * ((3 / 2) ^ k * (2 / 3) ^ k) := by rw [h4, mul_one]
          _ = |M k| * (3 / 2) ^ k * (2 / 3) ^ k := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      have h6 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (inv_nonneg.2 (by linarith : 0 ≤ 1 + rhoAx Y)) k)
      have := mul_nonneg hCf0 (pow_nonneg (inv_nonneg.2 (by linarith : 0 ≤ 1 + rhoAx Y)) k)
      nlinarith

theorem cutN_bound6 : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ k ≤ 6, ∀ v : EuclideanSpace ℝ (Fin 2),
    ‖iteratedFDeriv ℝ k (cutN (E := EuclideanSpace ℝ (Fin 2))) v‖ ≤ Cf :=
  hasCompactSupport_cutN.exists_bound_iteratedFDeriv contDiff_cutN 6

theorem cutN_comp_boundG6 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (N : G →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ k ≤ 6, ∀ x : G,
    ‖iteratedFDeriv ℝ k (cutN ∘ N) x‖ ≤ Cf * ‖N‖ ^ k := by
  obtain ⟨Cf, hC0, hC⟩ := cutN_bound6
  refine ⟨Cf, hC0, fun k hk x => ?_⟩
  rw [N.iteratedFDeriv_comp_right contDiff_cutN x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hC k hk _) (by positivity)

theorem Ssum_bound6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 6, ∀ x : E2, ‖iteratedFDeriv ℝ k Ssum x‖ ≤ C := by
  let N8 : E2 →L[ℝ] E2 := (8 : ℝ) • ContinuousLinearMap.id ℝ E2
  obtain ⟨Cf, hC0, hC⟩ := cutN_comp_boundG6 N8
  have hN8 : ‖N8‖ ≤ 8 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun w => ?_)
    simp [N8, norm_smul]
  refine ⟨Cf * (1 + 8 ^ 6), by positivity, fun k hk x => ?_⟩
  have hb : ∀ k ≤ 6, Cf * ‖N8‖ ^ k ≤ Cf * (1 + 8 ^ 6) := by
    intro k hk
    have h1 : ‖N8‖ ^ k ≤ 8 ^ k := pow_le_pow_left₀ (norm_nonneg _) hN8 k
    have h2 : (8 : ℝ) ^ k ≤ 8 ^ 6 := pow_le_pow_right₀ (by norm_num) hk
    exact mul_le_mul_of_nonneg_left (by linarith) hC0
  rcases Ssum_loc x with ⟨a, -, hev⟩ | ⟨-, hev⟩
  · have h1 := (hev.iteratedFDeriv ℝ k).self_of_nhds
    have e : (fun x' : E2 => cutN ((8 : ℝ) • (x' - latPt a))) = fun x' => (cutN ∘ N8) (x' - latPt a) := by
      funext x'; simp [N8]
    rw [h1, e, iteratedFDeriv_comp_sub]
    exact (hC k hk _).trans (hb k hk)
  · have h1 := (hev.iteratedFDeriv ℝ k).self_of_nhds
    rw [h1]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp; positivity
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp; positivity

theorem green1_far_bound6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 6, ∀ x : E2, (∀ a : ℤ × ℤ, 1 / 16 ≤ ‖x - latPt a‖) →
    ‖iteratedFDeriv ℝ k green1 x‖ ≤ C := by
  obtain ⟨C0, -, -, hG, -, -⟩ := green1_spec
  let K : Set E2 := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧
    ∀ a ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)), 1 / 16 ≤ ‖x - latPt a‖}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have c0 : Continuous fun x : E2 => x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
      have c1 : Continuous fun x : E2 => x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
      have : K = {x | 0 ≤ x 0} ∩ {x | x 0 ≤ 1} ∩ {x | 0 ≤ x 1} ∩ {x | x 1 ≤ 1} ∩
          ⋂ a ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)), {x : E2 | 1 / 16 ≤ ‖x - latPt a‖} := by
        ext x; simp only [K, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]; tauto
      rw [this]
      refine ((((isClosed_le continuous_const c0).inter (isClosed_le c0 continuous_const)).inter
        (isClosed_le continuous_const c1)).inter (isClosed_le c1 continuous_const)).inter ?_
      exact isClosed_biInter (fun a _ => isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
    · refine (Metric.isBounded_closedBall (x := (0 : E2)) (r := 2)).subset ?_
      intro x hx
      obtain ⟨h0, h1, h2, h3, -⟩ := hx
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      apply Real.sqrt_le_iff.2
      refine ⟨by norm_num, ?_⟩
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
  have hKs : K ⊆ (rectLattice 1 1)ᶜ := by
    intro x hx hl
    obtain ⟨mn, rfl⟩ := (mem_rect_iff x).1 hl
    obtain ⟨h0, h1, h2, h3, h4⟩ := hx
    have e0 : (latPt mn) 0 = mn.1 := by simp [latPt]
    have e1 : (latPt mn) 1 = mn.2 := by simp [latPt]
    rw [e0] at h0 h1
    rw [e1] at h2 h3
    have a1 : mn.1 = 0 ∨ mn.1 = 1 := by
      have : (0 : ℤ) ≤ mn.1 := by exact_mod_cast h0
      have : mn.1 ≤ 1 := by exact_mod_cast h1
      omega
    have a2 : mn.2 = 0 ∨ mn.2 = 1 := by
      have : (0 : ℤ) ≤ mn.2 := by exact_mod_cast h2
      have : mn.2 ≤ 1 := by exact_mod_cast h3
      omega
    have hm : mn ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)) := by
      rcases a1 with a | a <;> rcases a2 with b | b <;> simp [Prod.ext_iff, a, b]
    have := h4 mn hm
    simp at this
    linarith
  have hopen : IsOpen (rectLattice 1 1 : Set E2)ᶜ := (FormsAuxGreen.isClosed_lat).isOpen_compl
  have hGk : ContDiffOn ℝ ∞ green1 (rectLattice 1 1)ᶜ := hG
  have hcK : ∀ k : ℕ, ContinuousOn (fun x => iteratedFDeriv ℝ k green1 x) (rectLattice 1 1)ᶜ := fun k => by
    have hc := hGk.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top) hopen.uniqueDiffOn
    exact hc.congr (fun w hw => (iteratedFDerivWithin_of_isOpen _ hopen hw).symm)
  have hb : ∀ k : ℕ, ∃ M : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ k green1 x‖ ≤ M := fun k =>
    hKc.exists_bound_of_continuousOn ((hcK k).mono hKs)
  choose M hM using hb
  refine ⟨∑ k ∈ Finset.range 7, |M k|, by positivity, fun k hk x hx => ?_⟩
  set m1 : ℤ := ⌊x 0⌋ with hm1
  set m2 : ℤ := ⌊x 1⌋ with hm2
  let x' : E2 := x - latPt (m1, m2)
  have hper : ∀ z : E2, green1 (z + latPt (m1, m2)) = green1 z := fun z => green1_latPt z (m1, m2)
  have e : (fun z => green1 (z + latPt (m1, m2))) = green1 := funext hper
  have hit : iteratedFDeriv ℝ k green1 x = iteratedFDeriv ℝ k green1 x' := by
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := green1) k (latPt (m1, m2)) x'
    rw [e] at h
    rw [h]; congr 1; simp [x']
  have hx'K : x' ∈ K := by
    have c0 : x' 0 = x 0 - m1 := by simp [x', latPt]
    have c1 : x' 1 = x 1 - m2 := by simp [x', latPt]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [c0]; linarith [Int.floor_le (x 0)]
    · rw [c0]; linarith [Int.lt_floor_add_one (x 0)]
    · rw [c1]; linarith [Int.floor_le (x 1)]
    · rw [c1]; linarith [Int.lt_floor_add_one (x 1)]
    · intro a _
      have := hx ((a.1 + m1, a.2 + m2))
      have e2 : x - latPt (a.1 + m1, a.2 + m2) = x' - latPt a := by
        simp only [x']; ext i; fin_cases i <;> simp [latPt] <;> ring
      rw [e2] at this; exact this
  rw [hit]
  refine (hM k x' hx'K).trans ?_
  exact Finset.single_le_sum (f := fun k => |M k|) (fun k _ => abs_nonneg _) (Finset.mem_range.2 (by omega)) |> (le_abs_self _).trans

theorem hlog_bound6 : ∃ C : ℝ, ∀ k ≤ 6, ∀ v : E2, 1 / 8 ≤ ‖v‖ → ‖v‖ ≤ 1 / 2 → ‖iteratedFDeriv ℝ k hlog v‖ ≤ C := by
  have hS : IsOpen {v : E2 | v ≠ 0} := isOpen_ne
  have hcK : ∀ k : ℕ, ContinuousOn (fun x => iteratedFDeriv ℝ k hlog x) {v : E2 | v ≠ 0} := fun k => by
    have hc := contDiffOn_hlog.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top) hS.uniqueDiffOn
    exact hc.congr (fun w hw => (iteratedFDerivWithin_of_isOpen _ hS hw).symm)
  let A : Set E2 := {v | 1 / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 / 2}
  have hA : IsCompact A := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : E2)) (r := 1 / 2)).subset (fun v hv => by
        simpa using hv.2)
  have hAs : A ⊆ {v : E2 | v ≠ 0} := fun v hv h0 => by
    have := hv.1; rw [h0, norm_zero] at this; linarith
  have hb : ∀ k : ℕ, ∃ M : ℝ, ∀ x ∈ A, ‖iteratedFDeriv ℝ k hlog x‖ ≤ M := fun k =>
    hA.exists_bound_of_continuousOn ((hcK k).mono hAs)
  choose M hM using hb
  refine ⟨∑ k ∈ Finset.range 7, |M k|, fun k hk v h1 h2 => ?_⟩
  refine (hM k v ⟨h1, h2⟩).trans ?_
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |M k|) (fun k _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega)))

theorem greenR1_bound6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 6, ∀ x : E2, ‖iteratedFDeriv ℝ k greenR1 x‖ ≤ C := by
  obtain ⟨Cg1, hCg1, hg1⟩ := green1_far_bound6
  obtain ⟨Ch, hCh⟩ := hlog_bound6
  obtain ⟨C0, -, -, hG, hg, hgg⟩ := green1_spec
  obtain ⟨C0', -, -, -, -, -, -, h7'⟩ := Classical.choose_spec (Classical.choose_spec exists_green_unit)
  have hgb : ∀ k ≤ 6, ∀ x ∈ Metric.ball (0 : E2) (1 / 2), ‖iteratedFDeriv ℝ k greenG1 x‖ ≤ C0' := h7'
  refine ⟨|C0'| + Cg1 + |Ch|, by positivity, fun k hk x => ?_⟩
  by_cases hN : ∃ a : ℤ × ℤ, ‖x - latPt a‖ < 1 / 8
  · obtain ⟨a, ha⟩ := hN
    have hball : Metric.ball (latPt a) (1/8) ∈ nhds x := Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_eq_norm]; exact ha)
    have heq : greenR1 =ᶠ[nhds x] fun x' => greenG1 (x' - latPt a) := by
      filter_upwards [hball] with x' hx'
      rw [Metric.mem_ball, dist_eq_norm] at hx'
      unfold greenR1
      split_ifs with hl
      · obtain ⟨mn', hmn'⟩ := (mem_rect_iff x').mp hl
        have : mn' = a := by
          by_contra hne
          have := norm_sub_latPt_ge x' a mn' (Ne.symm hne) hx'
          rw [hmn', sub_self, norm_zero] at this
          linarith
        subst this; subst hmn'; simp
      · have hne : x' ≠ latPt a := fun h => hl ((mem_rect_iff x').mpr ⟨a, h⟩)
        have hsum : ∑' mn : ℤ × ℤ, cutoff (8 * ‖x' - latPt mn‖) * Real.log ‖x' - latPt mn‖ =
            Real.log ‖x' - latPt a‖ := by
          rw [tsum_eq_single a]
          · rw [cutoff_of_le (by linarith), one_mul]
          · intro b hb
            have := norm_sub_latPt_ge x' a b (Ne.symm hb) hx'
            rw [cutoff_of_ge (by linarith), zero_mul]
        rw [hsum]
        have hu : ‖x' - latPt a‖ < 1/2 := by linarith
        have := hgg (x' - latPt a) (by simpa using hu) (sub_ne_zero.mpr hne)
        have hper : green1 x' = green1 (x' - latPt a) := by
          have := green1_latPt (x' - latPt a) a
          simpa using this
        rw [hper, this]; ring
    rw [(heq.iteratedFDeriv ℝ k).self_of_nhds]
    have e : (fun x' : E2 => greenG1 (x' - latPt a)) = fun x' => greenG1 (x' - latPt a) := rfl
    rw [iteratedFDeriv_comp_sub]
    have := hgb k (by omega) (x - latPt a) (by simpa using (ha.trans (by norm_num) : ‖x - latPt a‖ < 1 / 2))
    exact this.trans ((le_abs_self _).trans (by linarith [abs_nonneg C0', abs_nonneg Ch, hCg1]))
  · push_neg at hN
    have hfar : ∀ a : ℤ × ℤ, 1 / 16 ≤ ‖x - latPt a‖ := fun a => by linarith [hN a]
    have hnl : ∀ x' ∈ Metric.ball x (1 / 16), x' ∉ rectLattice 1 1 := by
      intro x' hx' hl
      obtain ⟨mn, hmn⟩ := (mem_rect_iff x').1 hl
      rw [Metric.mem_ball, dist_eq_norm] at hx'
      have h1 := hN mn
      have h2 : ‖x - latPt mn‖ = ‖x' - x‖ := by rw [← hmn, norm_sub_rev]
      linarith
    have heq : greenR1 =ᶠ[nhds x] fun x' => green1 x' - Slog x' := by
      filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 16)] with x' hx'
      unfold greenR1 Slog
      rw [if_neg (hnl x' hx')]
    have hxl : x ∉ rectLattice 1 1 := hnl x (Metric.mem_ball_self (by norm_num))
    have hg1d : ContDiffAt ℝ ∞ green1 x := hG.contDiffAt ((FormsAuxGreen.isClosed_lat).isOpen_compl.mem_nhds hxl)
    have hSl : ContDiffAt ℝ ∞ Slog x ∧ ‖iteratedFDeriv ℝ k Slog x‖ ≤ |Ch| := by
      by_cases hA : ∃ a : ℤ × ℤ, ‖x - latPt a‖ < 1 / 2
      · obtain ⟨a, ha⟩ := hA
        have hev : Slog =ᶠ[nhds x] fun x' => hlog (x' - latPt a) := by
          filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 16)] with x' hx'
          rw [Metric.mem_ball, dist_eq_norm] at hx'
          refine Slog_single a x' ?_
          have := norm_add_le (x' - x) (x - latPt a)
          rw [show x' - x + (x - latPt a) = x' - latPt a by abel] at this
          linarith
        have hne : x - latPt a ≠ 0 := by
          intro h; have := hN a; rw [h, norm_zero] at this; linarith
        refine ⟨?_, ?_⟩
        · refine ContDiffAt.congr_of_eventuallyEq ?_ hev
          have h1 : ContDiffAt ℝ ∞ hlog ((fun w : E2 => w - latPt a) x) :=
            contDiffOn_hlog.contDiffAt (isOpen_ne.mem_nhds hne)
          have h2 : ContDiffAt ℝ ∞ (fun w : E2 => w - latPt a) x :=
            (contDiff_id.sub contDiff_const).contDiffAt
          exact ContDiffAt.comp (g := hlog) (f := fun w : E2 => w - latPt a) x h1 h2
        · rw [(hev.iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_comp_sub]
          exact (hCh k hk _ (hN a) ha.le).trans (le_abs_self _)
      · push_neg at hA
        have hev : Slog =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 16)] with x' hx'
          rw [Metric.mem_ball, dist_eq_norm] at hx'
          refine Slog_zero x' (fun a => ?_)
          have := norm_sub_norm_le (x - latPt a) (x - x')
          rw [show x - latPt a - (x - x') = x' - latPt a by abel, norm_sub_rev x x'] at this
          linarith [hA a]
        refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, ?_⟩
        rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp
        · rw [iteratedFDeriv_const_of_ne (by omega)]; simp
    rw [(heq.iteratedFDeriv ℝ k).self_of_nhds]
    have hsub : iteratedFDeriv ℝ k (fun x' => green1 x' - Slog x') x =
        iteratedFDeriv ℝ k green1 x - iteratedFDeriv ℝ k Slog x := by
      have := iteratedFDeriv_sub_apply (i := k) (hg1d.of_le (by exact_mod_cast le_top))
        (hSl.1.of_le (by exact_mod_cast le_top))
      exact this
    rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    have := hg1 k hk x hfar
    linarith [hSl.2, abs_nonneg C0']

theorem array_unit_six_aux : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Assembly.Potentials.E3,
    (∀ j : ℤ, 1 / 64 ≤ ‖Y - ((2 * j : ℝ)) • Assembly.Potentials.ez‖) →
    |Assembly.Potentials.arrayPot Y| ≤ C * (1 + Real.log (1 + Assembly.Potentials.rhoAx Y)) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      ‖iteratedFDeriv ℝ k Assembly.Potentials.arrayPot Y‖ ≤ C * (1 + Assembly.Potentials.rhoAx Y)⁻¹ ^ k :=
  cfb_array_unit6

theorem greenR1_Ssum_six_aux : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 6, ∀ x : Assembly.Potentials.E2,
    ‖iteratedFDeriv ℝ k Curv.greenR1 x‖ ≤ C ∧ ‖iteratedFDeriv ℝ k BulkTorsion.Ssum x‖ ≤ C := by
  obtain ⟨C1, h1, hC1⟩ := greenR1_bound6
  obtain ⟨C2, h2, hC2⟩ := Ssum_bound6
  exact ⟨C1 + C2, add_nonneg h1 h2, fun k hk x => ⟨(hC1 k hk x).trans (by linarith),
    (hC2 k hk x).trans (by linarith)⟩⟩

end EinsteinSmallDiameter.Approx.GaugeExtX.PotAux1
