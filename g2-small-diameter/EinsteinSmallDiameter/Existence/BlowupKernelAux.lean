import EinsteinSmallDiameter.Existence.BlowupFlat
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.SpacesLeavesAux
import EinsteinSmallDiameter.Existence.SpacesIntegralsAux

/-!
# Helpers for `BlowupKernel.lean` (flat kernel domination)

Cauchy-Schwarz for `inner3φ`, continuity of `x ↦ ⟨η, κ⟩_{φ(x)}`, and the pointwise bound
`|u(z)|_{g_φ} ≤ C₀^{k/2} B w_δ(z)` from `‖u‖_{C^{j,α}_δ} ≤ B`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

theorem bk_continuous_altInner3 : Continuous (fun p : Alt 3 × Alt 3 => altInner3 p.1 p.2) := by
  have h : ∀ i j k : Fin 7, Continuous (fun p : Alt 3 × Alt 3 =>
      p.1 ![E7.e i, E7.e j, E7.e k] * p.2 ![E7.e i, E7.e j, E7.e k]) := fun i j k =>
    ((sia_continuous_evalk _).comp continuous_fst).mul ((sia_continuous_evalk _).comp continuous_snd)
  have hs : Continuous (fun p : Alt 3 × Alt 3 => ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
      p.1 ![E7.e i, E7.e j, E7.e k] * p.2 ![E7.e i, E7.e j, E7.e k]) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => h i j k
  have h6 := (continuous_const (y := (1 / 6 : ℝ))).mul hs
  unfold altInner3
  exact h6

theorem bk_continuousOn_inner3 :
    ContinuousOn (fun p : Alt 3 × Alt 3 × Alt 3 => inner3φ p.1 p.2.1 p.2.2) {p | IsPositive p.1} := by
  refine sia_localFrame (fun L a b => altInner3 (pullAlt L a) (pullAlt L b)) ?_
    (fun w a b => inner3φ w a b) ?_
  · have h1 : Continuous (fun p : (E7 →L[ℝ] E7) × Alt 3 × Alt 3 => pullAlt p.1 p.2.1) :=
      (slv_contDiff_pullAlt2 (k := 3)).continuous.comp (continuous_fst.prodMk (continuous_snd.fst))
    have h2 : Continuous (fun p : (E7 →L[ℝ] E7) × Alt 3 × Alt 3 => pullAlt p.1 p.2.2) :=
      (slv_contDiff_pullAlt2 (k := 3)).continuous.comp (continuous_fst.prodMk (continuous_snd.snd))
    have h3 := bk_continuous_altInner3.comp (h1.prodMk h2)
    exact h3
  · intro A a b
    have h3 : ∀ w a b, inner3φ w a b = csnIn w altInner3 a b := fun _ _ _ => rfl
    beta_reduce
    rw [h3]
    exact csn_in_eq altInner3 (fun U hU x y => csn_altInner3_stab U hU x y) A a b

theorem bk_abs_sum_le (B : ℝ) (f : Fin 7 → ℝ) (h : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ 7 * B := by
  calc |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 7, B := Finset.sum_le_sum fun i _ => h i
    _ = 7 * B := by simp

theorem bk_abs_eval_le (c : Alt 3) (i j k : Fin 7) : |c ![E7.e i, E7.e j, E7.e k]| ≤ ‖c‖ := by
  have := c.le_opNorm ![E7.e i, E7.e j, E7.e k]
  simpa [Fin.prod_univ_succ, sia_norm_e] using this

theorem bk_altInner3_abs_le (a b : Alt 3) : |altInner3 a b| ≤ 343 / 6 * (‖a‖ * ‖b‖) := by
  unfold altInner3
  rw [abs_mul]
  have h := bk_abs_sum_le (7 * (7 * (‖a‖ * ‖b‖))) _ fun i =>
    bk_abs_sum_le (7 * (‖a‖ * ‖b‖)) _ fun j =>
      bk_abs_sum_le (‖a‖ * ‖b‖) _ fun k => by
        rw [abs_mul]; exact mul_le_mul (bk_abs_eval_le a i j k) (bk_abs_eval_le b i j k)
          (abs_nonneg _) (norm_nonneg _)
  have h6 : |(1 / 6 : ℝ)| = 1 / 6 := abs_of_pos (by norm_num)
  rw [h6]
  nlinarith [norm_nonneg a, norm_nonneg b, mul_nonneg (norm_nonneg a) (norm_nonneg b)]

theorem bk_inner3φ_abs_le (w0 η ζ : Alt 3) :
    |inner3φ w0 η ζ| ≤ 343 / 6 * (formNorm w0 η * formNorm w0 ζ) := by
  unfold inner3φ formNorm
  exact bk_altInner3_abs_le _ _


theorem bk_continuous_inner (D : G2Datum) (η κ : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘(ℝ, E7) 0 η) (hκ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) 0 κ) :
    Continuous (fun x : D.M => inner3φ (D.φ x) (η x) (κ x)) :=
  sia_continuous_natural (M := D.M) (fun w a b => inner3φ w a b) bk_continuousOn_inner3
    (fun w hw B a b => csn_inner3φ_pullAlt hw B a b) D.φ (D.smooth.of_le (by simp)) D.positive
    η hη κ hκ

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

/-- `‖u‖_{C^0_δ} ≤ C₀^{k/2} ‖u‖_{C^{j,α}_δ}` for every `j` (the `j = 0` case of
`weightedSupNorm_le_weightedNorm` generalised: the `j = 0` term of the sum is bounded by the sum). -/
theorem bk_sup_le (hc₀ : 0 < c₀) {k : ℕ} (j : ℕ) (δ : ℝ)
    (u : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k) :
    weightedSupNorm D δ u ≤ ENNReal.ofReal (C₀ ^ ((k : ℝ) / 2)) * A.weightedNorm j δ 0 u := by
  unfold weightedSupNorm
  refine iSup_le fun x => ?_
  have hC := A.C₀_pos hc₀ x
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hw : 0 ≤ (D.w δ x)⁻¹ := by
    unfold G2Datum.w
    exact inv_nonneg.2 (Real.rpow_nonneg (div_nonneg (D.ρ_pos x).le hLb.le) _)
  have hCk : 0 ≤ C₀ ^ ((k : ℝ) / 2) := Real.rpow_nonneg hC.le _
  have h1 := A.formNorm_le_chartReading hc₀ u x
  set f : E7 → Alt k := fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p with hf
  have h2 : ENNReal.ofReal ‖f 0‖ ≤ holderENormOn j α (ball 0 c₀) f := by
    unfold holderENormOn
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
      ⨆ x ∈ ball (0 : E7) c₀, ‖iteratedFDeriv ℝ i f x‖ₑ) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.succ_pos j)))
    refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ ball (0 : E7) c₀) => ‖iteratedFDeriv ℝ 0 f p‖ₑ)
      0 (mem_ball_self hc₀))
    rw [← ofReal_norm, norm_iteratedFDeriv_zero]
  have h3 : formNorm (D.φ x) (u x) ≤ C₀ ^ ((k : ℝ) / 2) * ‖f 0‖ := h1
  have hρ0 : D.ρ x ^ (0 : ℝ) = 1 := Real.rpow_zero _
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h3 hw)) ?_
  calc ENNReal.ofReal ((D.w δ x)⁻¹ * (C₀ ^ ((k : ℝ) / 2) * ‖f 0‖))
      = ENNReal.ofReal (C₀ ^ ((k : ℝ) / 2)) *
        (ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (0 : ℝ)) * ENNReal.ofReal ‖f 0‖) := by
        rw [hρ0, mul_one, ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul hCk]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C₀ ^ ((k : ℝ) / 2)) *
        (ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (0 : ℝ)) * holderENormOn j α (ball 0 c₀) f) := by
        gcongr
    _ ≤ _ := by
        gcongr
        exact le_iSup (fun x => ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (0 : ℝ)) *
          holderENormOn j α (ball 0 c₀)
            (fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p)) x

/-- Pointwise bound: `‖u‖_{C^{j,α}_δ} ≤ B` implies `|u(z)|_{g_φ} ≤ C₀^{k/2} B w_δ(z)`. -/
theorem bk_pointwise (hc₀ : 0 < c₀) {k : ℕ} (j : ℕ) (δ B : ℝ) (hB : 0 ≤ B)
    (u : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k) (hu : A.weightedNorm j δ 0 u ≤ ENNReal.ofReal B)
    (z : D.M) : formNorm (D.φ z) (u z) ≤ C₀ ^ ((k : ℝ) / 2) * B * D.w δ z := by
  have hC := A.C₀_pos hc₀ z
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hwpos : 0 < D.w δ z := Real.rpow_pos_of_pos (div_pos (D.ρ_pos z) hLb) _
  have hCk : 0 ≤ C₀ ^ ((k : ℝ) / 2) := Real.rpow_nonneg hC.le _
  have h1 : ENNReal.ofReal ((D.w δ z)⁻¹ * formNorm (D.φ z) (u z)) ≤ weightedSupNorm D δ u :=
    le_iSup (fun x => ENNReal.ofReal ((D.w δ x)⁻¹ * formNorm (D.φ x) (u x))) z
  have h2 := h1.trans ((A.bk_sup_le hc₀ j δ u).trans (by gcongr : ENNReal.ofReal (C₀ ^ ((k : ℝ) / 2)) * A.weightedNorm j δ 0 u ≤
      ENNReal.ofReal (C₀ ^ ((k : ℝ) / 2)) * ENNReal.ofReal B))
  rw [← ENNReal.ofReal_mul hCk, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCk hB)] at h2
  rw [inv_mul_le_iff₀ hwpos] at h2
  linarith

end ScaleAtlas


end Existence
end EinsteinSmallDiameter
