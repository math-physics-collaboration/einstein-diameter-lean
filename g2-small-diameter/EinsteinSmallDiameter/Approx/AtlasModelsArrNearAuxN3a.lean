import EinsteinSmallDiameter.Approx.AtlasModelsArrNear1
import EinsteinSmallDiameter.Approx.ShellReduce
import EinsteinSmallDiameter.Approx.Phi1RefReadingAux6
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAuxW1c

/-!
# Near-plane coframe, file a: the abstract core of `arrN_Tjets`

`n3_core`: if two coframe-type maps `M₁` (source, scaled by `r⁻¹` per derivative) and `M₂` (target, unit ball) satisfy
`T^*(M₂^*φ₀) = c³ M₁^*φ₀` for a smooth `T` into the unit ball, then the jets of `T` of order `1..4` are `≤ Cn (c + r⁻¹)^j`
and `‖w‖ ≤ Cn c⁻¹ ‖DT w‖`.  Proof: rescale to the unit ball (`q = p + ρ y`, `ρ = min(3r/10, 1/c)`) and apply the proved
`isometry_transfer'` (`ShellReduce`) to the forms `ω₂ = M₂^*φ₀`, `ω₁ = (cρ)³ M₁(p+ρ·)^*φ₀`; the inverse bound is
frame naturality (`w4_frame_pull`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3

open Existence ShellReduceAux Phi1RR2

/-- `‖frame (B^*φ₀) u‖ = ‖B u‖` for an injective linear map `B`. -/
theorem n3_norm_frame (M : E7 →L[ℝ] E7) (hM : Function.Injective M) (u : E7) :
    ‖frame (pullAlt M stdPhi) u‖ = ‖M u‖ := by
  obtain ⟨B0, hB⟩ := isInv_of_inj M hM
  let B : E7 ≃L[ℝ] E7 := B0
  have hBM : (B : E7 →L[ℝ] E7) = M := hB
  have h := norm_frame_apply_eq B u
  rw [hBM] at h
  rw [h, ← hBM]
  rfl

/-- Lower bound for the norm of an operator controls injectivity. -/
theorem n3_inj_of_lower {M : E7 →L[ℝ] E7} {b : ℝ} (hb : 0 < b) (h : ∀ w, b * ‖w‖ ≤ ‖M w‖) :
    Function.Injective M := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have := h v
  rw [hv, norm_zero] at this
  have : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
  exact norm_le_zero_iff.1 this

/-- Positivity and lower metric bound of `B^*φ₀` from a lower bound `b‖w‖ ≤ ‖B w‖`. -/
theorem n3_pos_lower {M : E7 →L[ℝ] E7} {b : ℝ} (hb : 0 < b) (h : ∀ w, b * ‖w‖ ≤ ‖M w‖) :
    IsPositive (pullAlt M stdPhi) ∧ ∀ v, b ^ 2 * ‖v‖ ^ 2 ≤ ‖frame (pullAlt M stdPhi) v‖ ^ 2 := by
  refine pos_metric_of_lower (B := M) (μ := b ^ 2) (by positivity) (fun v => ?_)
  have := h v
  have h2 : (b * ‖v‖) ^ 2 ≤ ‖M v‖ ^ 2 := pow_le_pow_left₀ (by positivity) this 2
  calc b ^ 2 * ‖v‖ ^ 2 = (b * ‖v‖) ^ 2 := by ring
    _ ≤ _ := h2


/-- `g(L) = L^*φ₀` has bounded jets on balls (compactness). -/
theorem n3_g_jets (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : E7 →L[ℝ] E7, ‖L‖ ≤ B → ∀ i ≤ 3,
    ‖iteratedFDeriv ℝ i (fun L : E7 →L[ℝ] E7 => pullAlt L stdPhi) L‖ ≤ C := by
  have hg : ContDiffOn ℝ 3 (fun L : E7 →L[ℝ] E7 => pullAlt L stdPhi) univ := by
    have := (ShellReduceAux7.contDiff_pull_joint 3).comp
      ((contDiff_id : ContDiff ℝ ∞ (fun L : E7 →L[ℝ] E7 => L)).prodMk
        (contDiff_const : ContDiff ℝ ∞ (fun _ : E7 →L[ℝ] E7 => (stdPhi : Alt 3))))
    exact this.contDiffOn.of_le (by norm_num)
  obtain ⟨C, hC0, hC⟩ := exists_jet_bound isOpen_univ hg (isCompact_closedBall (0 : E7 →L[ℝ] E7) B) (subset_univ _)
  exact ⟨C, hC0, fun L hL i hi => hC L (by simpa using hL) i hi⟩

theorem n3_g_contDiff : ContDiffOn ℝ 3 (fun L : E7 →L[ℝ] E7 => pullAlt L stdPhi) univ := by
  have := (ShellReduceAux7.contDiff_pull_joint 3).comp
    ((contDiff_id : ContDiff ℝ ∞ (fun L : E7 →L[ℝ] E7 => L)).prodMk
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E7 →L[ℝ] E7 => (stdPhi : Alt 3))))
  exact this.contDiffOn.of_le (by norm_num)

/-- Jets of `y ↦ L(y)^*φ₀` from jets of `L`. -/
theorem n3_form_jb {B : ℝ} (hB : 1 ≤ B) {Cg0 : ℝ} (hCg0 : ∀ L : E7 →L[ℝ] E7, ‖L‖ ≤ B → ∀ i ≤ 3,
    ‖iteratedFDeriv ℝ i (fun L : E7 →L[ℝ] E7 => pullAlt L stdPhi) L‖ ≤ Cg0) (hC0 : 0 ≤ Cg0)
    {M : E7 → E7 →L[ℝ] E7} (hM : JB 3 (ball (0 : E7) 1) M B) :
    JB 3 (ball (0 : E7) 1) (fun y => pullAlt (M y) stdPhi) (6 * Cg0 * B ^ 3) := by
  have hmax : max B 1 = B := max_eq_left hB
  have h := JB.comp (n := 3) (s := ball (0 : E7) 1) (t := (univ : Set (E7 →L[ℝ] E7))) isOpen_ball isOpen_univ
    (g := fun L : E7 →L[ℝ] E7 => pullAlt L stdPhi) (f := M) (d := B) (C := Cg0) n3_g_contDiff hM
    (fun _ _ => mem_univ _) hC0 (fun x hx i hi => hCg0 (M x) (by
      have := hM.2 0 (by norm_num) x hx
      rwa [norm_iteratedFDeriv_zero] at this) i hi)
  rw [hmax] at h
  refine h.mono le_rfl (le_of_eq ?_)
  norm_num [Nat.factorial]


set_option maxHeartbeats 800000 in
theorem n3_core (B Cg : ℝ) (hB : 1 ≤ B) (hCg : 0 < Cg) : ∃ Cn : ℝ, 0 ≤ Cn ∧
    ∀ (M₁ M₂ : E7 → E7 →L[ℝ] E7) (S U : Set E7) (T : E7 → E7) (r c : ℝ), 0 < r → 0 < c → 1 ≤ Cg * (c * r) →
    IsOpen S → IsOpen U → (∀ q ∈ U, ball q (3 / 10 * r) ⊆ S) →
    ContDiffOn ℝ 3 M₁ S → (∀ q ∈ S, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j M₁ q‖ ≤ B * (r⁻¹) ^ j) →
    (∀ q ∈ S, ∀ w, B⁻¹ * ‖w‖ ≤ ‖M₁ q w‖) →
    ContDiffOn ℝ 3 M₂ (ball 0 1) → (∀ w ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j M₂ w‖ ≤ B) →
    (∀ w ∈ ball (0 : E7) 1, ∀ v, B⁻¹ * ‖v‖ ≤ ‖M₂ w v‖) →
    ContDiffOn ℝ ∞ T U → (∀ q ∈ U, T q ∈ ball (0 : E7) 1) →
    (∀ q ∈ U, pullAlt (fderiv ℝ T q) (pullAlt (M₂ (T q)) stdPhi) = c ^ 3 • pullAlt (M₁ q) stdPhi) →
    ∀ q ∈ U, (∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j T q‖ ≤ Cn * (c + r⁻¹) ^ j) ∧
      ∀ w, ‖w‖ ≤ Cn * c⁻¹ * ‖fderiv ℝ T q w‖ := by
  obtain ⟨Cg0, hCg00, hCg0⟩ := n3_g_jets B
  set μ₀ : ℝ := min (3 / (10 * Cg)) 1 with hμ₀
  have hμ₀pos : 0 < μ₀ := lt_min (by positivity) one_pos
  have hμ₀1 : μ₀ ≤ 1 := min_le_right _ _
  set D : ℝ := 6 * Cg0 * B ^ 3 with hD
  have hD0 : 0 ≤ D := by positivity
  have hB0 : 0 < B := by linarith
  set A : ℝ := 6 * D + (B / μ₀) ^ 2 + 1 with hA
  have hApos : 0 < A := by positivity
  have hsq0 : 0 ≤ (B / μ₀) ^ 2 := by positivity
  have h6D : 0 ≤ 6 * D := by positivity
  have hA6 : 6 * D ≤ A := by linarith
  have hAμ : (μ₀ / B) ^ 2 ≥ A⁻¹ := by
    have h1 : ((B / μ₀) ^ 2)⁻¹ = (μ₀ / B) ^ 2 := by rw [← inv_pow, inv_div]
    rw [← h1]
    exact inv_anti₀ (by positivity) (by linarith)
  have hAB : B⁻¹ ^ 2 ≥ A⁻¹ := by
    have h1 : ((B) ^ 2)⁻¹ = B⁻¹ ^ 2 := by rw [inv_pow]
    rw [← h1]
    refine inv_anti₀ (by positivity) ?_
    have : B ^ 2 ≤ (B / μ₀) ^ 2 := by
      refine pow_le_pow_left₀ hB0.le ?_ 2
      rw [le_div_iff₀ hμ₀pos]; nlinarith
    have : 0 ≤ 6 * D := by positivity
    linarith
  obtain ⟨Ciso, hCiso⟩ := isometry_transfer' A
  refine ⟨|Ciso| * (10 / 3) ^ 4 + B ^ 2, by positivity, ?_⟩
  intro M₁ M₂ S U T r c hr hc hcr hS hU hUS hM₁ hM₁j hM₁l hM₂ hM₂j hM₂l hT hTU hid
  intro q₀ hq₀
  -- the inverse bound
  have hinv : ∀ w, ‖w‖ ≤ (|Ciso| * (10 / 3) ^ 4 + B ^ 2) * c⁻¹ * ‖fderiv ℝ T q₀ w‖ := by
    intro w
    have hq₀S : q₀ ∈ S := hUS q₀ hq₀ (mem_ball_self (by positivity))
    set Tq := T q₀ with hTq
    have hTqb : Tq ∈ ball (0 : E7) 1 := hTU q₀ hq₀
    have hM2inj : Function.Injective (M₂ Tq) := n3_inj_of_lower (inv_pos.2 hB0) (hM₂l Tq hTqb)
    have hp2 := n3_pos_lower (inv_pos.2 hB0) (hM₂l Tq hTqb)
    have hp1 := n3_pos_lower (M := c • M₁ q₀) (b := c / B) (by positivity) (fun w => by
      have := hM₁l q₀ hq₀S w
      rw [smul_apply, norm_smul, Real.norm_of_nonneg hc.le]
      calc c / B * ‖w‖ = c * (B⁻¹ * ‖w‖) := by ring
        _ ≤ c * ‖M₁ q₀ w‖ := by gcongr)
    have hform : pullAlt (fderiv ℝ T q₀) (pullAlt (M₂ Tq) stdPhi) = pullAlt (c • M₁ q₀) stdPhi := by
      rw [hid q₀ hq₀, pullAlt_smul']
    have hinj : Function.Injective (fderiv ℝ T q₀) :=
      ShellReduceAux5.pullAlt_pos_inj (W := pullAlt (M₂ Tq) stdPhi) (by rw [hform]; exact hp1.1)
    have hnat := CoreReadingW1.w4_frame_pull hp2.1 (fderiv ℝ T q₀) hinj w
    rw [hform] at hnat
    have hlow := hp1.2 w
    rw [hnat, n3_norm_frame _ hM2inj] at hlow
    have hM2b : ‖M₂ Tq‖ ≤ B := by
      have := hM₂j Tq hTqb 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero] at this
    have hup : ‖M₂ Tq (fderiv ℝ T q₀ w)‖ ≤ B * ‖fderiv ℝ T q₀ w‖ :=
      (M₂ Tq).le_opNorm _ |>.trans (by gcongr)
    have h3 : (c / B * ‖w‖) ^ 2 ≤ (B * ‖fderiv ℝ T q₀ w‖) ^ 2 := by
      calc (c / B * ‖w‖) ^ 2 = (c / B) ^ 2 * ‖w‖ ^ 2 := by ring
        _ ≤ ‖M₂ Tq (fderiv ℝ T q₀ w)‖ ^ 2 := hlow
        _ ≤ (B * ‖fderiv ℝ T q₀ w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hup 2
    have h4 : c / B * ‖w‖ ≤ B * ‖fderiv ℝ T q₀ w‖ :=
      (sq_le_sq₀ (by positivity) (by positivity)).1 h3
    have h5 : ‖w‖ ≤ B ^ 2 * c⁻¹ * ‖fderiv ℝ T q₀ w‖ := by
      have : ‖w‖ = B / c * (c / B * ‖w‖) := by field_simp
      rw [this]
      calc B / c * (c / B * ‖w‖) ≤ B / c * (B * ‖fderiv ℝ T q₀ w‖) := by gcongr
        _ = B ^ 2 * c⁻¹ * ‖fderiv ℝ T q₀ w‖ := by field_simp
    refine h5.trans ?_
    have : 0 ≤ c⁻¹ * ‖fderiv ℝ T q₀ w‖ := by positivity
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg Ciso) (by positivity : (0:ℝ) ≤ (10 / 3) ^ 4)) this]
  refine ⟨fun j hj1 hj4 => ?_, hinv⟩
  have hq₀S : q₀ ∈ S := hUS q₀ hq₀ (mem_ball_self (by positivity))
  set ρ : ℝ := min (3 / 10 * r) c⁻¹ with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (inv_pos.2 hc)
  have hρr : ρ ≤ 3 / 10 * r := min_le_left _ _
  have hρc : ρ ≤ c⁻¹ := min_le_right _ _
  set μ : ℝ := c * ρ with hμ
  have hμ1 : μ ≤ 1 := by
    rw [hμ]; calc c * ρ ≤ c * c⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hc.ne'
  have hμ0 : μ₀ ≤ μ := by
    rw [hμ, hρ, mul_min_of_nonneg _ _ hc.le]
    refine le_min ?_ ?_
    · have h1 : 3 / (10 * Cg) ≤ c * (3 / 10 * r) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      exact (min_le_left _ _).trans h1
    · rw [mul_inv_cancel₀ hc.ne']; exact min_le_right _ _
  have hμpos : 0 < μ := lt_of_lt_of_le hμ₀pos hμ0
  -- the rescaling
  set a : E7 → E7 := fun y => q₀ + ρ • y with ha
  have hacd : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const_smul _)
  have hac : Continuous a := hacd.continuous
  have haball : ∀ y ∈ ball (0 : E7) 1, a y ∈ ball q₀ (3 / 10 * r) := by
    intro y hy
    rw [mem_ball, dist_eq_norm]
    have : a y - q₀ = ρ • y := by simp [ha]
    rw [this, norm_smul, Real.norm_of_nonneg hρ0.le]
    have hy1 : ‖y‖ < 1 := by simpa using hy
    calc ρ * ‖y‖ < ρ * 1 := by gcongr
      _ ≤ 3 / 10 * r := by linarith
  have haS : ∀ y ∈ ball (0 : E7) 1, a y ∈ S := fun y hy => hUS q₀ hq₀ (haball y hy)
  -- jets of the rescaled source
  have hf₁ : JB 3 (ball (0 : E7) 1) (fun y => M₁ (a y)) B := by
    refine ⟨hM₁.comp (hacd.of_le (by norm_num)).contDiffOn (fun y hy => haS y hy), fun i hi y hy => ?_⟩
    have h1 := iter_affine M₁ q₀ hρ0.ne' i y
    have h2 := hM₁j (a y) (haS y hy) i hi
    refine h1.trans ?_
    rw [abs_of_pos hρ0]
    calc ‖iteratedFDeriv ℝ i M₁ (q₀ + ρ • y)‖ * ρ ^ i ≤ B * r⁻¹ ^ i * ρ ^ i :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = B * (ρ * r⁻¹) ^ i := by rw [mul_assoc, ← mul_pow, mul_comm r⁻¹ ρ]
      _ ≤ B * 1 := by
          have : ρ * r⁻¹ ≤ 1 := by
            have : ρ * r⁻¹ ≤ 3 / 10 * r * r⁻¹ := by gcongr
            rw [mul_assoc, mul_inv_cancel₀ hr.ne'] at this; linarith
          have h3 : (ρ * r⁻¹) ^ i ≤ 1 := pow_le_one₀ (by positivity) this
          exact mul_le_mul_of_nonneg_left h3 hB0.le
      _ = B := mul_one B
  have hf₂ : JB 3 (ball (0 : E7) 1) M₂ B := ⟨hM₂, fun i hi y hy => hM₂j y hy i hi⟩
  have hJ₁ := n3_form_jb hB (fun L hL i hi => hCg0 L hL i hi) hCg00 hf₁
  have hJ₂ := n3_form_jb hB (fun L hL i hi => hCg0 L hL i hi) hCg00 hf₂
  set ω₁ : E7 → Alt 3 := fun y => pullAlt (μ • M₁ (a y)) stdPhi with hω₁
  set ω₂ : E7 → Alt 3 := fun w => pullAlt (M₂ w) stdPhi with hω₂
  have hω₁eq : ω₁ = fun y => μ ^ 3 • pullAlt (M₁ (a y)) stdPhi := by
    funext y; simp only [hω₁]; rw [pullAlt_smul']
  have hJω₁ : JB 3 (ball (0 : E7) 1) ω₁ D := by
    rw [hω₁eq]
    have := JB.smul_const (isOpen_ball) hJ₁ (μ ^ 3)
    refine this.mono le_rfl ?_
    have h1 : |μ ^ 3| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; exact pow_le_one₀ hμpos.le hμ1
    have h2 : 0 ≤ 6 * Cg0 * B ^ 3 := hD0
    calc |μ ^ 3| * (6 * Cg0 * B ^ 3) ≤ 1 * (6 * Cg0 * B ^ 3) := by gcongr
      _ = D := by rw [one_mul]
  have hJω₂ : JB 3 (ball (0 : E7) 1) ω₂ D := hJ₂
  have hhol : ∀ om : E7 → Alt 3, JB 3 (ball (0 : E7) 1) om D →
      holderENormOn 3 0 (ball (0 : E7) 1) om ≤ ENNReal.ofReal A := by
    intro om hom
    refine (ShellReduceAux7.holder_of_jets hD0 (fun i hi x hx => hom.2 i hi x hx)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    norm_num; linarith
  have hpos₁ : ∀ y ∈ ball (0 : E7) 1, IsPositive (ω₁ y) ∧ ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₁ y) v‖ ^ 2 := by
    intro y hy
    have h := n3_pos_lower (M := μ • M₁ (a y)) (b := μ₀ / B) (by positivity) (fun w => by
      have := hM₁l (a y) (haS y hy) w
      rw [smul_apply, norm_smul, Real.norm_of_nonneg hμpos.le]
      calc μ₀ / B * ‖w‖ = μ₀ * (B⁻¹ * ‖w‖) := by ring
        _ ≤ μ * (B⁻¹ * ‖w‖) := by gcongr
        _ ≤ μ * ‖M₁ (a y) w‖ := by gcongr)
    exact ⟨h.1, fun v => le_trans (by gcongr) (h.2 v)⟩
  have hpos₂ : ∀ w ∈ ball (0 : E7) 1, IsPositive (ω₂ w) ∧ ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₂ w) v‖ ^ 2 := by
    intro w hw
    have h := n3_pos_lower (M := M₂ w) (b := B⁻¹) (inv_pos.2 hB0) (hM₂l w hw)
    exact ⟨h.1, fun v => le_trans (by gcongr) (h.2 v)⟩
  -- the rescaled transition
  set τ : E7 → E7 := fun y => T (a y) with hτ
  set Uy : Set E7 := a ⁻¹' U ∩ ball 0 1 with hUy
  have hUyo : IsOpen Uy := (hU.preimage hac).inter isOpen_ball
  have hτc : ContDiffOn ℝ ∞ τ Uy := hT.comp hacd.contDiffOn (fun y hy => hy.1)
  have hτm : MapsTo τ Uy (ball (0 : E7) 1) := fun y hy => hTU _ hy.1
  have hτid : ∀ y ∈ Uy, pullAlt (fderiv ℝ τ y) (ω₂ (τ y)) = ω₁ y := by
    intro y hy
    have hq : a y ∈ U := hy.1
    have hTd : DifferentiableAt ℝ T (a y) := (hT.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    have hA' : HasFDerivAt a (ρ • ContinuousLinearMap.id ℝ E7) y := by
      have := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul ρ).const_add q₀
      simpa [ha] using this
    have hd : HasFDerivAt τ ((fderiv ℝ T (a y)).comp (ρ • ContinuousLinearMap.id ℝ E7)) y :=
      hTd.hasFDerivAt.comp y hA'
    rw [hd.fderiv, pullAlt_comp_smul]
    show ρ ^ 3 • pullAlt (fderiv ℝ T (a y)) (pullAlt (M₂ (T (a y))) stdPhi) = _
    rw [hid (a y) hq, hω₁eq]
    simp only [smul_smul]
    rw [hμ, mul_pow, mul_comm]
  have hiso := hCiso Uy ω₁ ω₂ τ hUyo (fun y hy => hy.2) hJω₁.1 hJω₂.1 (hhol _ hJω₁) (hhol _ hJω₂) hpos₁ hpos₂
    hτc hτm hτid j hj1 hj4 0 (by
      refine ⟨?_, by simp⟩
      show a 0 ∈ U
      simpa [ha] using hq₀)
  -- back to `T`
  set b : E7 → E7 := fun q => -(ρ⁻¹ • q₀) + ρ⁻¹ • q with hb
  have hρi : ρ⁻¹ ≠ 0 := inv_ne_zero hρ0.ne'
  have hab : ∀ q, a (b q) = q := by
    intro q; simp only [ha, hb]
    rw [smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, one_smul]; abel
  have heq : T =ᶠ[𝓝 q₀] fun q => τ (b q) := by
    filter_upwards [hU.mem_nhds hq₀] with q hq
    show T q = T (a (b q))
    rw [hab]
  have hbq₀ : -(ρ⁻¹ • q₀) + ρ⁻¹ • q₀ = 0 := neg_add_cancel _
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  have hit := iter_affine τ (-(ρ⁻¹ • q₀)) hρi j q₀
  rw [hbq₀, abs_of_pos (inv_pos.2 hρ0)] at hit
  have hiso' : ‖iteratedFDeriv ℝ j τ 0‖ ≤ |Ciso| := hiso.trans (le_abs_self _)
  have hρinv : ρ⁻¹ ≤ 10 / 3 * (c + r⁻¹) := by
    rcases min_choice (3 / 10 * r) c⁻¹ with h | h
    · rw [hρ, h]
      have : (3 / 10 * r)⁻¹ = 10 / 3 * r⁻¹ := by field_simp
      rw [this]; have : 0 ≤ c := hc.le
      nlinarith [inv_pos.2 hr]
    · rw [hρ, h, inv_inv]
      have : 0 < r⁻¹ := inv_pos.2 hr
      nlinarith
  have h1j : (10 / 3 : ℝ) ^ j ≤ (10 / 3) ^ 4 := pow_le_pow_right₀ (by norm_num) hj4
  have hb0 : 0 ≤ B ^ 2 := by positivity
  refine hit.trans ?_
  calc ‖iteratedFDeriv ℝ j τ 0‖ * ρ⁻¹ ^ j ≤ |Ciso| * (10 / 3 * (c + r⁻¹)) ^ j := by
        gcongr
    _ = |Ciso| * (10 / 3) ^ j * (c + r⁻¹) ^ j := by rw [mul_pow]; ring
    _ ≤ |Ciso| * (10 / 3) ^ 4 * (c + r⁻¹) ^ j := by gcongr
    _ ≤ (|Ciso| * (10 / 3) ^ 4 + B ^ 2) * (c + r⁻¹) ^ j := by
        have : 0 ≤ (c + r⁻¹) ^ j := by positivity
        nlinarith

end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
