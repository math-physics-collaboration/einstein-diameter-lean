import EinsteinSmallDiameter.Approx.AtlasModelsDefsCore
import EinsteinSmallDiameter.Approx.AtlasEndRawAux6
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxB1

/-!
# `exists_goodChartY`, helper 0: jets of `hHat ∘ r_Y`

* `cy_hHat_r_contMDiff`: `hHat ∘ r_Y` is smooth on all of `Y` (copy of `CoreBaseAux.hHat_r_contMDiff`, which cannot be
  imported here: it lives downstream of `exists_goodChartY`).
* `cy_hr_contDiffOn`, `cy_hr_bound`: for a chart `F` smooth on an open set, `hHat ∘ r_Y ∘ F` is `C³` there with bounds on
  compact subsets.
* `norm_aff_jet`: jets of orders `1..3` of `v ↦ ‖x₀ + L v‖` on the unit ball are bounded by a universal constant when
  `‖x₀‖ ≥ 2`, `‖L‖ ≤ 1/2` (homogeneity: the jet of order `j` is `O(‖x₀‖^{1-j})`).
* `iter_congr_ball`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreChartY

open Construction Existence Nil Models Construction.AHEndModel ShellReduceAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem iter_congr_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : E4 → V}
    (h : ∀ v ∈ ball (0 : E4) 1, f v = g v) (j : ℕ) {w : E4} (hw : w ∈ ball (0 : E4) 1) :
    iteratedFDeriv ℝ j f w = iteratedFDeriv ℝ j g w := by
  have e1 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := g) j isOpen_ball hw
  have e2 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) j isOpen_ball hw
  have e3 := iteratedFDerivWithin_congr (𝕜 := ℝ) (f₁ := f) (f := g) (s := ball (0 : E4) 1)
    (fun y hy => h y hy) hw j
  rw [← e2, e3, e1]

theorem cy_hHat_contDiff (AH : AtiyahHitchinData) : ContDiff ℝ ∞ (hHat AH) := by
  have h1 : ContDiff ℝ ∞ (fun r : ℝ => r - AH.R₁ - 1) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition (r - AH.R₁ - 1)) :=
    Real.smoothTransition.contDiff.comp h1
  unfold hHat
  exact contDiff_const.add (h2.mul h1)

theorem cy_hHat_of_ge (AH : AtiyahHitchinData) {r : ℝ} (h : AH.R₁ + 2 ≤ r) : hHat AH r = r := by
  unfold hHat
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem cy_hHat_of_le (AH : AtiyahHitchinData) {r : ℝ} (h : r ≤ AH.R₁ + 1) : hHat AH r = AH.R₁ + 1 := by
  unfold hHat
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem cy_r_contMDiffAt (AH : AtiyahHitchinData) (y : AH.Y) (hy : AH.R₁ < AH.r y) :
    ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) ∞ AH.r y := by
  obtain ⟨z, hz, rfl⟩ := AH.endMap_surj y hy
  have := AHEndAux.r_rpow_contMDiffAt AH (-1) z hz
  simpa only [neg_neg, Real.rpow_one] using this

theorem cy_hHat_r_contMDiff (AH : AtiyahHitchinData) :
    ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (fun y : AH.Y => hHat AH (AH.r y)) := by
  intro y
  by_cases hy : AH.R₁ < AH.r y
  · exact ((cy_hHat_contDiff AH).contMDiff.contMDiffAt).comp y (cy_r_contMDiffAt AH y hy)
  · push Not at hy
    have hev : ∀ᶠ y' in 𝓝 y, AH.r y' < AH.R₁ + 1 :=
      (AH.r_continuous.continuousAt).eventually (Iio_mem_nhds (by linarith))
    refine (contMDiffAt_const (c := AH.R₁ + 1)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y' hy'
    exact cy_hHat_of_le AH hy'.le

/-- `hHat ∘ r_Y ∘ F` is smooth where the chart `F` is. -/
theorem cy_hr_contDiffOn (AH : AtiyahHitchinData) (F : E4 → AH.Y) {U : Set E4}
    (hF : ContMDiffOn 𝓘₄ 𝓘₄ ∞ F U) : ContDiffOn ℝ ∞ (fun z => hHat AH (AH.r (F z))) U := by
  have h := (cy_hHat_r_contMDiff AH).comp_contMDiffOn hF
  exact contMDiffOn_iff_contDiffOn.1 h

/-- `C³` bound of `hHat ∘ r_Y ∘ F` on a compact set inside the open domain of `F`. -/
theorem cy_hr_bound (AH : AtiyahHitchinData) (F : E4 → AH.Y) {U : Set E4} (hU : IsOpen U)
    (hF : ContMDiffOn 𝓘₄ 𝓘₄ ∞ F U) {ρ : ℝ} (hρ : closedBall (0 : E4) ρ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall (0 : E4) ρ, ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (fun z => hHat AH (AH.r (F z))) z‖ ≤ C := by
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  exact exists_jet_bound (n := 3) hU ((cy_hr_contDiffOn AH F hF).of_le h3) (isCompact_closedBall _ _) hρ

/-- Jets of the norm on the shell `1/2 ≤ ‖y‖ ≤ 2`. -/
theorem norm_shell_jet : ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ y : E3, 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 2 → ∀ i ≤ 3,
    ‖iteratedFDeriv ℝ i (fun y : E3 => ‖y‖) y‖ ≤ Cn := by
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have hP : IsOpen {y : E3 | y ≠ 0} := isOpen_ne
  have hsm : ContDiffOn ℝ 3 (fun y : E3 => ‖y‖) {y : E3 | y ≠ 0} := fun y hy =>
    (contDiffAt_norm ℝ hy).contDiffWithinAt
  have hK : IsCompact {y : E3 | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 2)).subset ?_
      intro y hy; simpa using hy.2
  have hKP : {y : E3 | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2} ⊆ {y : E3 | y ≠ 0} := by
    intro y hy h0
    have := hy.1
    rw [h0, norm_zero] at this
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_jet_bound (n := 3) hP hsm hK hKP
  exact ⟨C, hC0, fun y h1 h2 i hi => hC y ⟨h1, h2⟩ i hi⟩

/-- **Jets `1..3` of `v ↦ ‖x₀ + L v‖` on the unit ball** are bounded by a universal constant (`‖x₀‖ ≥ 2`, `‖L‖ ≤ 1/2`). -/
theorem norm_aff_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : E3) (L : E4 →L[ℝ] E3), 2 ≤ ‖x₀‖ → ‖L‖ ≤ 1 / 2 →
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ v ∈ ball (0 : E4) 1,
      ‖iteratedFDeriv ℝ j (fun v => ‖x₀ + L v‖) v‖ ≤ C := by
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  obtain ⟨Cn, hCn0, hCn⟩ := norm_shell_jet
  refine ⟨6 * Cn, by positivity, fun x₀ L hx hL j hj1 hj3 v hv => ?_⟩
  set ρ : ℝ := ‖x₀‖ with hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : 1 ≤ ρ := by linarith
  set M : E4 →L[ℝ] E3 := ρ⁻¹ • L with hM
  set c : E3 := ρ⁻¹ • x₀ with hc
  set f : E4 → E3 := fun v => c + M v with hf
  have hfv : ∀ v, f v = ρ⁻¹ • (x₀ + L v) := fun v => by simp [hf, hc, hM, smul_add]
  have hMn : ‖M‖ ≤ ρ⁻¹ := by
    rw [hM, norm_smul, norm_inv, norm_norm]
    calc ρ⁻¹ * ‖L‖ ≤ ρ⁻¹ * 1 := by gcongr; linarith
      _ = ρ⁻¹ := mul_one _
  have hcn : ‖c‖ = 1 := by
    rw [hc, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le]; exact inv_mul_cancel₀ hρ0.ne'
  have hfnorm : ∀ v ∈ ball (0 : E4) 1, 1 / 2 ≤ ‖f v‖ ∧ ‖f v‖ ≤ 2 := by
    intro v hv
    have hv1 : ‖v‖ < 1 := by simpa using hv
    have h1 : ‖M v‖ ≤ ρ⁻¹ := by
      calc ‖M v‖ ≤ ‖M‖ * ‖v‖ := M.le_opNorm v
        _ ≤ ρ⁻¹ * 1 := by gcongr
        _ = ρ⁻¹ := mul_one _
    have h2 : ρ⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hρ0 (by norm_num)]; linarith
    have := norm_add_le c (M v)
    have := norm_sub_norm_le c (-(M v))
    simp only [sub_neg_eq_add, norm_neg] at this
    have h4 := norm_sub_norm_le (c + M v) c
    rw [add_sub_cancel_left] at h4
    constructor <;> [skip; skip] <;> simp only [hf] <;> linarith
  -- the function
  have hfun : (fun v => ‖x₀ + L v‖) = fun v => ρ • ‖f v‖ := by
    funext v
    have : ‖f v‖ = ρ⁻¹ * ‖x₀ + L v‖ := by
      rw [hfv, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le]
    rw [this, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hρ0.ne', one_mul]
  have hfsm : ContDiff ℝ ∞ f := (contDiff_const.add M.contDiff)
  have hmaps : Set.MapsTo f (ball (0 : E4) 1) {y : E3 | y ≠ 0} := by
    intro v hv h0
    have := (hfnorm v hv).1
    rw [h0, norm_zero] at this
    linarith
  have hnsm : ContDiffOn ℝ 3 (fun y : E3 => ‖y‖) {y : E3 | y ≠ 0} := fun y hy =>
    (contDiffAt_norm ℝ hy).contDiffWithinAt
  have hcomp : ContDiffAt ℝ 3 (fun v => ‖f v‖) v := by
    have := hfnorm v hv
    have hne : f v ≠ 0 := by
      intro h0; have := this.1; rw [h0, norm_zero] at this; linarith
    exact (contDiffAt_norm ℝ hne).comp v (hfsm.contDiffAt.of_le h3)
  rw [hfun]
  rw [iteratedFDeriv_const_smul_apply' (hcomp.of_le (by exact_mod_cast hj3)), norm_smul,
    Real.norm_of_nonneg hρ0.le]
  have hD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDerivWithin ℝ i f (ball (0 : E4) 1) v‖ ≤ (ρ⁻¹) ^ i := by
    intro i hi1 hij
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hv]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have hfd : _root_.fderiv ℝ f = fun _ => M := by
      funext x; simp [hf]
    rw [hfd]
    rcases Nat.eq_zero_or_pos i' with h0 | h0
    · subst h0
      rw [norm_iteratedFDeriv_zero]
      simpa using hMn
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      positivity
  have hmain := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := j) (N := 3) hnsm
    (hfsm.contDiffOn.of_le h3) (by exact_mod_cast hj3)
    isOpen_ne.uniqueDiffOn isOpen_ball.uniqueDiffOn hmaps hv (C := Cn) (D := ρ⁻¹)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_ne (hmaps hv)]
      have := hfnorm v hv
      exact hCn _ this.1 this.2 i (hi.trans hj3))
    hD
  rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hv] at hmain
  have hmain' : ‖iteratedFDeriv ℝ j (fun v => ‖f v‖) v‖ ≤ (j.factorial : ℝ) * Cn * (ρ⁻¹) ^ j := hmain
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ (3).factorial := Nat.factorial_le hj3
    exact_mod_cast this
  have hpow : ρ * (ρ⁻¹) ^ j ≤ 1 := by
    have : (ρ⁻¹) ^ j ≤ ρ⁻¹ := pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hρ1) (by omega)
    calc ρ * (ρ⁻¹) ^ j ≤ ρ * ρ⁻¹ := by gcongr
      _ = 1 := by field_simp
  calc ρ * ‖iteratedFDeriv ℝ j (fun v => ‖f v‖) v‖ ≤ ρ * ((j.factorial : ℝ) * Cn * (ρ⁻¹) ^ j) := by gcongr
    _ = (j.factorial : ℝ) * Cn * (ρ * (ρ⁻¹) ^ j) := by ring
    _ ≤ 6 * Cn * 1 := by gcongr
    _ = 6 * Cn := mul_one _

end CoreChartY
end Approx
end EinsteinSmallDiameter
