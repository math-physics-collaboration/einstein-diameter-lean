import EinsteinSmallDiameter.Existence.PackageSplit2AuxQ9
import EinsteinSmallDiameter.Existence.PackageSplit2AuxQ8
import EinsteinSmallDiameter.Existence.PackageSplit2AuxD5

/-!
# Helpers of `PackageSplit2.lean`: the weighted norms of `Q(η) - Q(η')` and `d(Q(η) - Q(η'))`

`hq_diff_norm`: for `‖η‖, ‖η'‖ ≤ r₂/W_δ` (`W_δ = (L_b/g_s)^{|δ|}`) and a member with `|τ₀|L_b < 1`:
`φ + η` is positive and, with `f_η = -τ₀ Q_φ(η)`,
`‖f_η - f_η'‖_{C^{0,α}_{δ;1}} ≤ K W_δ (‖η‖+‖η'‖)‖η-η'‖` and
`‖d f_η - d f_η'‖_{C^{0,α}_{δ;1}} ≤ |τ₀| K W_δ (‖η‖+‖η'‖)‖η-η'‖`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem hq_pos_back (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α)
    (η : TauCeti.RoughForm 𝓘₇ G.M ℝ 3) (x : G.M) (p : E7) (hp : p ∈ ball (0 : E7) c₀)
    (hpos : IsPositive (A.scaledReading G.φ x p + A.scaledReading η x p)) :
    IsPositive (atPoint (k := 3) G.φ (A.chart x p) + atPoint (k := 3) η (A.chart x p)) := by
  have hρ := G.ρ_pos x
  have hs0 : (G.ρ x)⁻¹ ≠ 0 := (inv_pos.2 hρ).ne'
  obtain ⟨B, hB⟩ := be_exists_B (A.isInvertible x) hp
  have rφ : A.scaledReading G.φ x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 3) G.φ (A.chart x p)) := be_scaled (A.chart x) G.φ B hB _ hs0
  have rη : A.scaledReading η x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 3) η (A.chart x p)) := be_scaled (A.chart x) η B hB _ hs0
  refine hd_pos_of_pull (csnSc B hs0) ?_
  rw [pullAlt_add, ← rφ, ← rη]; exact hpos

/-- `C^{1,α}` norm of the scaled reading of `η` at `x` is at most `w_δ(x) ‖η‖_X`. -/
theorem hq_h1_le (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (η : S.X)
    (x : (D i).M) :
    holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x) ≤
      ENNReal.ofReal ((D i).w δ x * ‖η‖) := by
  have hρ := (D i).ρ_pos x
  have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
  have hw : 0 < (D i).w δ x := Real.rpow_pos_of_pos (div_pos hρ hLb) _
  have hNXe : (H.G.atlas i).weightedNorm 1 δ 0 (S.toForm η) = ENNReal.ofReal ‖η‖ := by
    rw [S.normX η, ENNReal.ofReal_toReal (S.finX η)]
  have hw0 : ScaleAtlas.weight (D i) δ 0 x = ENNReal.ofReal ((D i).w δ x)⁻¹ := by
    unfold ScaleAtlas.weight
    rw [Real.rpow_zero, mul_one]
  have h1 : ScaleAtlas.weight (D i) δ 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀)
      ((H.G.atlas i).scaledReading (S.toForm η) x) ≤ (H.G.atlas i).weightedNorm 1 δ 0 (S.toForm η) := by
    rw [ScaleAtlas.weightedNorm_eq]
    exact le_iSup (fun x => ScaleAtlas.weight (D i) δ 0 x *
      holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x)) x
  rw [hw0, hNXe] at h1
  have h2 : ENNReal.ofReal ((D i).w δ x) * (ENNReal.ofReal ((D i).w δ x)⁻¹ *
      holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x)) =
      holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hw.le, mul_inv_cancel₀ hw.ne', ENNReal.ofReal_one, one_mul]
  calc _ = ENNReal.ofReal ((D i).w δ x) * (ENNReal.ofReal ((D i).w δ x)⁻¹ *
        holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x)) := h2.symm
    _ ≤ ENNReal.ofReal ((D i).w δ x) * ENNReal.ofReal ‖η‖ := by gcongr
    _ = _ := (ENNReal.ofReal_mul hw.le).symm

theorem hq_alg_b (w ρ τ K E W : ℝ) (hw : 0 < w) (hρ : 0 < ρ) (hwW : w ≤ W) (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (hE : 0 ≤ E) : w⁻¹ * ρ * ((τ * ρ⁻¹) * (5 * (K * w ^ 2 * E))) ≤ τ * (5 * K * W * E) := by
  have e1 : w⁻¹ * ρ * ((τ * ρ⁻¹) * (5 * (K * w ^ 2 * E))) = τ * (w * (5 * K * E)) := by field_simp
  rw [e1]
  have h3 : 0 ≤ 5 * K * E := by positivity
  have h4 := mul_le_mul_of_nonneg_right hwW h3
  nlinarith [mul_le_mul_of_nonneg_left h4 hτ]

theorem hq_diff_norm (H : L2Hyps D α δ) : ∃ r₂ : ℝ, 0 < r₂ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (η η' : S.X),
      ‖η‖ ≤ r₂ / ((D i).Lb / (D i).gs) ^ |δ| → ‖η'‖ ≤ r₂ / ((D i).Lb / (D i).gs) ^ |δ| →
      (∀ x, IsPositive ((D i).φ x + S.toForm η x)) ∧
      (H.G.atlas i).weightedNorm 0 δ 1 ((-(D i).τ₀ • (D i).Q (S.toForm η)) -
          (-(D i).τ₀ • (D i).Q (S.toForm η'))) ≤
        ENNReal.ofReal (K * ((D i).Lb / (D i).gs) ^ |δ| * ((‖η‖ + ‖η'‖) * ‖η - η'‖)) ∧
      (H.G.atlas i).weightedNorm 0 δ 1 (TauCeti.mextDeriv (-(D i).τ₀ • (D i).Q (S.toForm η)) -
          TauCeti.mextDeriv (-(D i).τ₀ • (D i).Q (S.toForm η'))) ≤
        ENNReal.ofReal (|(D i).τ₀| * (K * ((D i).Lb / (D i).gs) ^ |δ| * ((‖η‖ + ‖η'‖) * ‖η - η'‖))) := by
  have hα1 : α ≤ 1 := by exact_mod_cast H.hα1.le
  obtain ⟨r₂, hr₂0, hr₂1, K, hK0, hch⟩ := hq_chart1 (c₀ := H.G.c₀) (C₀ := H.G.C₀) (α := α)
    H.G.c₀_lt_one.le hα1
  refine ⟨r₂, hr₂0, 5 * K, by positivity, ?_⟩
  filter_upwards [H.scales.τ₀_Lb.eventually (gt_mem_nhds (zero_lt_one' ℝ))] with i hi
  intro S η η' hη hη'
  set W : ℝ := ((D i).Lb / (D i).gs) ^ |δ| with hW
  have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
  have hWpos : 0 < W := Real.rpow_pos_of_pos (div_pos hLb (D i).gs_pos) _
  have hτL : |(D i).τ₀| * (D i).Lb ≤ 1 := hi.le
  have hτ0 : 0 ≤ |(D i).τ₀| := abs_nonneg _
  set E : ℝ := (‖η‖ + ‖η'‖) * ‖η - η'‖ with hE
  have hE0 : 0 ≤ E := by positivity
  have hηr : W * ‖η‖ ≤ r₂ := by have := (le_div_iff₀ hWpos).1 hη; linarith
  have hη'r : W * ‖η'‖ ≤ r₂ := by have := (le_div_iff₀ hWpos).1 hη'; linarith
  set ζ : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3 := S.toForm η with hζ
  set ζ' : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3 := S.toForm η' with hζ'
  have hζ1 : TauCeti.IsSmoothForm 𝓘₇ 1 ζ := S.c1X η
  have hζ1' : TauCeti.IsSmoothForm 𝓘₇ 1 ζ' := S.c1X η'
  have hdiff : S.toForm (η - η') = ζ - ζ' := map_sub _ _ _
  have key : ∀ x : (D i).M,
      (∀ p ∈ ball (0 : E7) H.G.c₀, IsPositive ((H.G.atlas i).scaledReading (D i).φ x p + (H.G.atlas i).scaledReading ζ x p)) ∧
      (∀ p ∈ ball (0 : E7) H.G.c₀, IsPositive ((H.G.atlas i).scaledReading (D i).φ x p + (H.G.atlas i).scaledReading ζ' x p)) ∧
      holderENormOn 0 α (ball 0 H.G.c₀) (fun p => thetaRem ((H.G.atlas i).scaledReading (D i).φ x p) ((H.G.atlas i).scaledReading ζ x p) -
          thetaRem ((H.G.atlas i).scaledReading (D i).φ x p) ((H.G.atlas i).scaledReading ζ' x p)) ≤
        ENNReal.ofReal (K * ((D i).w δ x) ^ 2 * E) ∧
      holderENormOn 0 α (ball 0 H.G.c₀) (fderiv ℝ (fun p => thetaRem ((H.G.atlas i).scaledReading (D i).φ x p) ((H.G.atlas i).scaledReading ζ x p) -
          thetaRem ((H.G.atlas i).scaledReading (D i).φ x p) ((H.G.atlas i).scaledReading ζ' x p))) ≤
        ENNReal.ofReal (K * ((D i).w δ x) ^ 2 * E) := by
    intro x
    have hρ := (D i).ρ_pos x
    have hw : 0 < (D i).w δ x := Real.rpow_pos_of_pos (div_pos hρ hLb) _
    have hwW : (D i).w δ x ≤ W := hd_w_le (D i) H.hδ0.le x
    have e1 := hq_h1_le H i S η x
    have e1' := hq_h1_le H i S η' x
    have ed := hq_h1_le H i S (η - η') x
    have hfun : (H.G.atlas i).scaledReading (S.toForm (η - η')) x =
        fun p => (H.G.atlas i).scaledReading ζ x p - (H.G.atlas i).scaledReading ζ' x p := by
      rw [hdiff, (H.G.atlas i).scaledReading_sub]; rfl
    rw [hfun] at ed
    have hadm := scaledReading_phi_admissible (D i) (H.G.atlas i) x
    have hc1 : ContDiffOn ℝ 1 ((H.G.atlas i).scaledReading ζ x) (ball 0 H.G.c₀) :=
      ((H.G.atlas i).contDiff_scaledReading ζ hζ1 x).contDiffOn
    have hc1' : ContDiffOn ℝ 1 ((H.G.atlas i).scaledReading ζ' x) (ball 0 H.G.c₀) :=
      ((H.G.atlas i).contDiff_scaledReading ζ' hζ1' x).contDiffOn
    have hb : (D i).w δ x * ‖η‖ ≤ r₂ := (mul_le_mul_of_nonneg_right hwW (norm_nonneg _)).trans hηr
    have hb' : (D i).w δ x * ‖η'‖ ≤ r₂ := (mul_le_mul_of_nonneg_right hwW (norm_nonneg _)).trans hη'r
    obtain ⟨hp1, hp2, hQ0, hQ1⟩ := hch ((H.G.atlas i).scaledReading (D i).φ x) ((H.G.atlas i).scaledReading ζ x) ((H.G.atlas i).scaledReading ζ' x)
      hadm hc1 hc1' (e1.trans (ENNReal.ofReal_le_ofReal hb)) (e1'.trans (ENNReal.ofReal_le_ofReal hb'))
    have hrhs : ENNReal.ofReal K * (holderENormOn 1 α (ball 0 H.G.c₀) ((H.G.atlas i).scaledReading ζ x) +
        holderENormOn 1 α (ball 0 H.G.c₀) ((H.G.atlas i).scaledReading ζ' x)) *
        holderENormOn 1 α (ball 0 H.G.c₀) (fun p => (H.G.atlas i).scaledReading ζ x p - (H.G.atlas i).scaledReading ζ' x p) ≤
        ENNReal.ofReal (K * ((D i).w δ x) ^ 2 * E) := by
      calc _ ≤ ENNReal.ofReal K * (ENNReal.ofReal ((D i).w δ x * ‖η‖) + ENNReal.ofReal ((D i).w δ x * ‖η'‖)) *
            ENNReal.ofReal ((D i).w δ x * ‖η - η'‖) := by gcongr
        _ = ENNReal.ofReal (K * ((D i).w δ x) ^ 2 * E) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK0,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            simp only [hE]
            ring
    exact ⟨hp1, hp2, hQ0.trans hrhs, hQ1.trans hrhs⟩
  have hpos : ∀ x, IsPositive ((D i).φ x + ζ x) := by
    intro x
    have h0 := (key x).1 0 (mem_ball_self H.G.c₀_pos)
    have := hq_pos_back (D i) (H.G.atlas i) ζ x 0 (mem_ball_self H.G.c₀_pos) h0
    rwa [(H.G.atlas i).chart_zero] at this
  have hpos' : ∀ x, IsPositive ((D i).φ x + ζ' x) := by
    intro x
    have h0 := (key x).2.1 0 (mem_ball_self H.G.c₀_pos)
    have := hq_pos_back (D i) (H.G.atlas i) ζ' x 0 (mem_ball_self H.G.c₀_pos) h0
    rwa [(H.G.atlas i).chart_zero] at this
  have hQ1 : TauCeti.IsSmoothForm 𝓘₇ 1 ((D i).Q ζ) := hq_isSmooth1_Q (D i) ζ hζ1 hpos
  have hQ1' : TauCeti.IsSmoothForm 𝓘₇ 1 ((D i).Q ζ') := hq_isSmooth1_Q (D i) ζ' hζ1' hpos'
  have hwgt : ∀ x : (D i).M, ScaleAtlas.weight (D i) δ 1 x = ENNReal.ofReal (((D i).w δ x)⁻¹ * (D i).ρ x) := by
    intro x
    unfold ScaleAtlas.weight
    rw [Real.rpow_one]
  have hsm0 : ∀ (c : ℝ) (f : E7 → Alt 4), holderENormOn 0 α (ball (0 : E7) H.G.c₀) (fun p => c • f p) =
      ENNReal.ofReal |c| * holderENormOn 0 α (ball (0 : E7) H.G.c₀) f := by
    intro c f
    have := holderENormOn_smul_of 0 α (ball (0 : E7) H.G.c₀) c f
      (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
    rw [← Real.eNorm_eq_ofReal_abs] at *
    exact this
  have hsm5 : ∀ (c : ℝ) (f : E7 → Alt 5), holderENormOn 0 α (ball (0 : E7) H.G.c₀) (fun p => c • f p) =
      ENNReal.ofReal |c| * holderENormOn 0 α (ball (0 : E7) H.G.c₀) f := by
    intro c f
    have := holderENormOn_smul_of 0 α (ball (0 : E7) H.G.c₀) c f
      (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
    rw [← Real.eNorm_eq_ofReal_abs] at *
    exact this
  refine ⟨hpos, ?_, ?_⟩
  · rw [ScaleAtlas.weightedNorm_eq]
    refine iSup_le fun x => ?_
    obtain ⟨hp1, hp2, hQ0, -⟩ := key x
    have hρ := (D i).ρ_pos x
    have hw : 0 < (D i).w δ x := Real.rpow_pos_of_pos (div_pos hρ hLb) _
    have hwW : (D i).w δ x ≤ W := hd_w_le (D i) H.hδ0.le x
    have hρL : (D i).ρ x ≤ (D i).Lb := (D i).ρ_le_Lb x
    have hread : ∀ p ∈ ball (0 : E7) H.G.c₀, (H.G.atlas i).scaledReading ((-(D i).τ₀ • (D i).Q ζ) - (-(D i).τ₀ • (D i).Q ζ')) x p =
        (-(D i).τ₀) • (thetaRem ((H.G.atlas i).scaledReading (D i).φ x p) ((H.G.atlas i).scaledReading ζ x p) -
          thetaRem ((H.G.atlas i).scaledReading (D i).φ x p) ((H.G.atlas i).scaledReading ζ' x p)) := by
      intro p hp
      rw [(H.G.atlas i).scaledReading_sub, (H.G.atlas i).scaledReading_smul, (H.G.atlas i).scaledReading_smul]
      show (-(D i).τ₀) • (H.G.atlas i).scaledReading ((D i).Q ζ) x p - (-(D i).τ₀) • (H.G.atlas i).scaledReading ((D i).Q ζ') x p = _
      rw [hq_Q_reading (D i) (H.G.atlas i) ζ x p hp (hp1 p hp), hq_Q_reading (D i) (H.G.atlas i) ζ' x p hp (hp2 p hp), smul_sub]
    rw [gh_h0_congr α _ hread, hsm0, hwgt, abs_neg]
    calc ENNReal.ofReal (((D i).w δ x)⁻¹ * (D i).ρ x) * (ENNReal.ofReal |(D i).τ₀| *
          holderENormOn 0 α (ball 0 H.G.c₀) (fun p => thetaRem ((H.G.atlas i).scaledReading (D i).φ x p) ((H.G.atlas i).scaledReading ζ x p) -
            thetaRem ((H.G.atlas i).scaledReading (D i).φ x p) ((H.G.atlas i).scaledReading ζ' x p))) ≤
        ENNReal.ofReal (((D i).w δ x)⁻¹ * (D i).ρ x) * (ENNReal.ofReal |(D i).τ₀| * ENNReal.ofReal (K * ((D i).w δ x) ^ 2 * E)) := by
          gcongr
      _ = ENNReal.ofReal (((D i).w δ x)⁻¹ * (D i).ρ x * (|(D i).τ₀| * (K * ((D i).w δ x) ^ 2 * E))) := by
          rw [← ENNReal.ofReal_mul hτ0, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (5 * K * W * E) := by
          apply ENNReal.ofReal_le_ofReal
          have e1 : ((D i).w δ x)⁻¹ * (D i).ρ x * (|(D i).τ₀| * (K * ((D i).w δ x) ^ 2 * E)) =
              ((D i).w δ x * ((D i).ρ x * |(D i).τ₀|)) * (K * E) := by field_simp
          rw [e1]
          have h1 : (D i).ρ x * |(D i).τ₀| ≤ 1 := by nlinarith [abs_nonneg (D i).τ₀]
          have h2 : (D i).w δ x * ((D i).ρ x * |(D i).τ₀|) ≤ W * 1 :=
            mul_le_mul hwW h1 (by positivity) hWpos.le
          have h3 : 0 ≤ K * E := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  · rw [ScaleAtlas.weightedNorm_eq]
    refine iSup_le fun x => ?_
    obtain ⟨hp1, hp2, -, hQ1d⟩ := key x
    have hρ := (D i).ρ_pos x
    have hw : 0 < (D i).w δ x := Real.rpow_pos_of_pos (div_pos hρ hLb) _
    have hwW : (D i).w δ x ≤ W := hd_w_le (D i) H.hδ0.le x
    have hadm := scaledReading_phi_admissible (D i) (H.G.atlas i) x
    have hdb : DifferentiableOn ℝ (fun p => atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (ball 0 H.G.c₀) :=
      hadm.smooth.differentiableOn (by simp)
    have hde : ∀ p ∈ ball (0 : E7) H.G.c₀, DifferentiableAt ℝ ((H.G.atlas i).scaledReading ζ x) p := fun p hp =>
      ((H.G.atlas i).contDiff_scaledReading ζ hζ1 x).differentiable one_ne_zero p
    have hde' : ∀ p ∈ ball (0 : E7) H.G.c₀, DifferentiableAt ℝ ((H.G.atlas i).scaledReading ζ' x) p := fun p hp =>
      ((H.G.atlas i).contDiff_scaledReading ζ' hζ1' x).differentiable one_ne_zero p
    have hFd : ∀ p ∈ ball (0 : E7) H.G.c₀, DifferentiableAt ℝ (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q)
        ((H.G.atlas i).scaledReading ζ x q)) p := fun p hp =>
      (hq_hasFDerivAt ((hdb p hp).differentiableAt (isOpen_ball.mem_nhds hp)) (hde p hp)
        (hadm.pos p hp) (hp1 p hp)).differentiableAt
    have hFd' : ∀ p ∈ ball (0 : E7) H.G.c₀, DifferentiableAt ℝ (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q)
        ((H.G.atlas i).scaledReading ζ' x q)) p := fun p hp =>
      (hq_hasFDerivAt ((hdb p hp).differentiableAt (isOpen_ball.mem_nhds hp)) (hde' p hp)
        (hadm.pos p hp) (hp2 p hp)).differentiableAt
    have hext : ∀ p ∈ ball (0 : E7) H.G.c₀, extDeriv (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q)
          ((H.G.atlas i).scaledReading ζ x q) - thetaRem ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading ζ' x q)) p =
        extDeriv (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading ζ x q)) p -
          extDeriv (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading ζ' x q)) p := by
      intro p hp
      have hfd : fderiv ℝ (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q)
            ((H.G.atlas i).scaledReading ζ x q) - thetaRem ((H.G.atlas i).scaledReading (D i).φ x q)
            ((H.G.atlas i).scaledReading ζ' x q)) p =
          fderiv ℝ (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q)
            ((H.G.atlas i).scaledReading ζ x q)) p -
          fderiv ℝ (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q)
            ((H.G.atlas i).scaledReading ζ' x q)) p :=
        ((hFd p hp).hasFDerivAt.sub (hFd' p hp).hasFDerivAt).fderiv
      unfold extDeriv
      rw [hfd]
      have := map_sub (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 4) ℝ E7 ℝ)
        (fderiv ℝ (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading ζ x q)) p)
        (fderiv ℝ (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading ζ' x q)) p)
      simpa using this
    have hread : ∀ p ∈ ball (0 : E7) H.G.c₀,
        (H.G.atlas i).scaledReading (TauCeti.mextDeriv (-(D i).τ₀ • (D i).Q ζ) - TauCeti.mextDeriv (-(D i).τ₀ • (D i).Q ζ')) x p =
        ((-(D i).τ₀) * ((D i).ρ x)⁻¹) • extDeriv (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading ζ x q) -
          thetaRem ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading ζ' x q)) p := by
      intro p hp
      rw [TauCeti.mextDeriv_smul, TauCeti.mextDeriv_smul, (H.G.atlas i).scaledReading_sub, (H.G.atlas i).scaledReading_smul,
        (H.G.atlas i).scaledReading_smul]
      show (-(D i).τ₀) • (H.G.atlas i).scaledReading (k := 5) (TauCeti.mextDeriv ((D i).Q ζ)) x p -
        (-(D i).τ₀) • (H.G.atlas i).scaledReading (k := 5) (TauCeti.mextDeriv ((D i).Q ζ')) x p = _
      rw [hq_dQ_reading (D i) (H.G.atlas i) ζ hQ1 x hp1 p hp, hq_dQ_reading (D i) (H.G.atlas i) ζ' hQ1' x hp2 p hp, smul_smul, smul_smul,
        hext p hp, smul_sub]
    have hext0 := gh_h0_extDeriv0 (k := 4) α (ball (0 : E7) H.G.c₀) (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q)
      ((H.G.atlas i).scaledReading ζ x q) - thetaRem ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading ζ' x q))
    have h5 : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
    rw [h5] at hext0
    have habs : |(-(D i).τ₀) * ((D i).ρ x)⁻¹| = |(D i).τ₀| * ((D i).ρ x)⁻¹ := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hρ)]
    rw [gh_h0_congr α _ hread, hsm5 ((-(D i).τ₀) * ((D i).ρ x)⁻¹) (extDeriv (fun q => thetaRem
      ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading ζ x q) -
        thetaRem ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading ζ' x q))), hwgt, habs]
    have hb5 : holderENormOn 0 α (ball 0 H.G.c₀) (extDeriv (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q)
        ((H.G.atlas i).scaledReading ζ x q) - thetaRem ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading ζ' x q))) ≤
        ENNReal.ofReal (5 * (K * ((D i).w δ x) ^ 2 * E)) := by
      refine hext0.trans ?_
      rw [ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul' le_rfl hQ1d
    calc ENNReal.ofReal (((D i).w δ x)⁻¹ * (D i).ρ x) * (ENNReal.ofReal (|(D i).τ₀| * ((D i).ρ x)⁻¹) *
          holderENormOn 0 α (ball 0 H.G.c₀) (extDeriv (fun q => thetaRem ((H.G.atlas i).scaledReading (D i).φ x q)
            ((H.G.atlas i).scaledReading ζ x q) - thetaRem ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading ζ' x q)))) ≤
        ENNReal.ofReal (((D i).w δ x)⁻¹ * (D i).ρ x) * (ENNReal.ofReal (|(D i).τ₀| * ((D i).ρ x)⁻¹) *
          ENNReal.ofReal (5 * (K * ((D i).w δ x) ^ 2 * E))) := by
          gcongr
      _ = ENNReal.ofReal (((D i).w δ x)⁻¹ * (D i).ρ x * ((|(D i).τ₀| * ((D i).ρ x)⁻¹) * (5 * (K * ((D i).w δ x) ^ 2 * E)))) := by
          have n1 : 0 ≤ |(D i).τ₀| * ((D i).ρ x)⁻¹ := by positivity
          have n2 : 0 ≤ ((D i).w δ x)⁻¹ * (D i).ρ x := by positivity
          rw [← ENNReal.ofReal_mul n1, ← ENNReal.ofReal_mul n2]
      _ ≤ ENNReal.ofReal (|(D i).τ₀| * (5 * K * W * E)) :=
          ENNReal.ofReal_le_ofReal (hq_alg_b _ _ _ _ _ _ hw hρ hwW hτ0 hK0 hE0)

end Existence
end EinsteinSmallDiameter
