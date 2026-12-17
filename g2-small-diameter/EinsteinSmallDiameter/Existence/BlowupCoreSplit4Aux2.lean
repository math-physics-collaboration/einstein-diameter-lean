import EinsteinSmallDiameter.Existence.BlowupEquationAux5
import EinsteinSmallDiameter.Existence.BlowupEquationAux2

/-!
# Helpers of `BlowupCoreSplit4.lean` (2): `be_frame_bound` and `be_zero_step` around an arbitrary positive form

The proofs of `be_frame_bound` (`BlowupEquationAux3.lean`) and `be_zero_step` (`BlowupEquationAux5.lean`)
use nothing about the centre `stdPhi` except its positivity; here the centre is an arbitrary positive form
`P0` (in the core case the limit of the backgrounds is `c^*phiNκ κl`, not `stdPhi`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
open G2
local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `be_frame_bound` with an arbitrary positive centre `P0`: near `P0` all forms are positive and the frame
has a uniform operator bound. -/
theorem bcs4b_frame_bound {P0 : Alt 3} (hpos : IsPositive P0) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∃ η > 0, ∀ w : Alt 3, ‖w - P0‖ < η →
    IsPositive w ∧ ∀ v : E7, ‖frame w v‖ ≤ Λ * ‖v‖ := by
  have hUo : IsOpen {p : Alt 3 × (E7 × E7) | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have hc : ∀ i : Fin 7, ContinuousAt (fun w : Alt 3 => slvMet w (E7.e i) (E7.e i)) P0 := by
    intro i
    have h0 := (slv_contDiffOn_met.continuousOn).continuousAt
      (hUo.mem_nhds (show (P0, (E7.e i, E7.e i)) ∈ {p : Alt 3 × (E7 × E7) | IsPositive p.1} from hpos))
    exact h0.comp (f := fun w : Alt 3 => (w, (E7.e i, E7.e i))) (continuousAt_id.prodMk continuousAt_const)
  set B : ℝ := ∑ i, (slvMet P0 (E7.e i) (E7.e i) + 1) with hB
  have hMi : ∀ i, 0 ≤ slvMet P0 (E7.e i) (E7.e i) := fun i => by
    unfold slvMet; exact real_inner_self_nonneg
  have hBi : ∀ i, slvMet P0 (E7.e i) (E7.e i) + 1 ≤ B := fun i =>
    Finset.single_le_sum (f := fun i => slvMet P0 (E7.e i) (E7.e i) + 1)
      (fun j _ => by linarith [hMi j]) (Finset.mem_univ i)
  have hev : ∀ᶠ w in 𝓝 P0, IsPositive w ∧ ∀ i, slvMet w (E7.e i) (E7.e i) <
      slvMet P0 (E7.e i) (E7.e i) + 1 := by
    refine (isOpen_setOf_isPositive.eventually_mem hpos).and ?_
    rw [Filter.eventually_all]
    intro i
    exact (hc i).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨7 * Real.sqrt B, by positivity, η, hη, fun w hw => ?_⟩
  obtain ⟨hwp, hwm⟩ := hηP (by rwa [dist_eq_norm])
  refine ⟨hwp, fun v => ?_⟩
  have hFe : ∀ i, ‖frame w (E7.e i)‖ ≤ Real.sqrt B := fun i => by
    have h1 : ‖frame w (E7.e i)‖ ^ 2 ≤ B := by
      have := hwm i
      have e : slvMet w (E7.e i) (E7.e i) = ‖(frame w : E7 ≃L[ℝ] E7) (E7.e i)‖ ^ 2 := by
        unfold slvMet; exact real_inner_self_eq_norm_sq _
      linarith [hBi i]
    exact Real.le_sqrt_of_sq_le h1
  have hv : frame w v = ∑ i, E7.coord i v • frame w (E7.e i) := by
    conv_lhs => rw [E7.eq_sum_e v]
    simp [map_sum, map_smul]
  rw [hv]
  refine (norm_sum_le _ _).trans ?_
  have hcoord : ∀ i, |E7.coord i v| ≤ ‖v‖ := fun i => by
    rw [← E7.inner_e_left]
    have := abs_real_inner_le_norm (E7.e i) v
    rwa [be_norm_e, one_mul] at this
  calc ∑ i, ‖E7.coord i v • frame w (E7.e i)‖ ≤ ∑ _i : Fin 7, ‖v‖ * Real.sqrt B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hcoord i) (hFe i) (norm_nonneg _) (norm_nonneg _)
    _ = 7 * Real.sqrt B * ‖v‖ := by simp; ring

set_option maxHeartbeats 800000 in
/-- `be_zero_step` with the centre `P0` of the background in place of `stdPhi` (same proof). -/
theorem bcs4b_zero_step (M : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas M c₀ C₀ α)
    (hc₀ : 0 < c₀) {δ : ℝ} (hδ : δ ≤ 0) (x : M.M) (P0 : Alt 3) {Φ : E7 → M.M}
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {V : Set E7} (hV : IsOpen V) {y : E7} (hy : y ∈ V)
    (hinv : ∀ p ∈ V, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hup : ∀ v, ‖frame ((M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ y) v‖ ≤ Λ * ‖v‖)
    (ζ : TauCeti.RoughForm 𝓘₇ M.M ℝ 3) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ)
    {E : ℝ≥0∞} (hE : E ≠ ⊤)
    (hP : A.weightedNorm 0 δ 1 (M.P ζ) ≤ E)
    (hdT : A.weightedNorm 0 δ 1 (M.dThetaPrime ζ) ≤ E)
    (hg : A.weightedNorm 0 δ 1 (M.gaugeT ζ) ≤ E)
    (h3 : A.weightedNorm 1 δ 0 ζ ≤ 1) {dm : ℝ} (hdm : 0 < dm)
    (hd : dm ≤ M.ρ (Φ y) / M.ρ x) {CG : ℝ} (hCG0 : 0 ≤ CG) {r : ℝ}
    (hCG : ∀ a b : Alt 3, ‖a - P0‖ ≤ r →
      ‖b‖ ≤ Λ ^ 3 * C₀ ^ ((3 : ℝ) / 2) * dm ^ δ → ‖(fderiv ℝ Theta a b : Alt 4)‖ ≤ CG)
    (hb : ‖(M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ y - P0‖ ≤ r) :
    ‖((M.w δ x)⁻¹ • dTComponents (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
        (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ q) y).1‖ ≤
      Λ ^ (3 + 1) * C₀ ^ (((3 + 1 : ℕ) : ℝ) / 2) * (dm ^ δ * dm⁻¹ * E.toReal) +
        |M.τ₀| * M.ρ x * CG ∧
    ‖((M.w δ x)⁻¹ • dTComponents (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
        (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ q) y).2.1‖ ≤
      Λ ^ (4 + 1) * C₀ ^ (((4 + 1 : ℕ) : ℝ) / 2) * (dm ^ δ * dm⁻¹ * E.toReal) ∧
    ‖((M.w δ x)⁻¹ • dTComponents (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
        (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ q) y).2.2‖ ≤
      Λ ^ (0 + 1) * C₀ ^ (((0 + 1 : ℕ) : ℝ) / 2) * (dm ^ δ * dm⁻¹ * E.toReal) := by
  have hs := M.ρ_pos x
  have hnat := be_dT_natural_map M hΦ hV hinv hs ζ hζ y hy
  have hdT' := sub_eq_iff_eq_add.1 hnat.symm
  have hFl : (M.w δ x)⁻¹ • dTComponents (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
        (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ q) y =
      (M.w δ x)⁻¹ • ((((M.ρ x)⁻¹ ^ 3 • chartReading Φ (M.P ζ) y,
        (M.ρ x)⁻¹ ^ 4 • chartReading Φ (M.dThetaPrime ζ) y, chartReading Φ (M.gaugeT ζ) y)) +
      (((M.τ₀ * M.ρ x) • (fderiv ℝ Theta ((M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ y)
          ((M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ y) : Alt 4), 0, 0))) := by
    rw [← hdT']
  have b1 := be_shift_bound A hc₀ hδ x Φ y hΛ (hinv y hy) hup (k := 3) (j := 0) (M.P ζ) hP hE hdm hd
  have b2 := be_shift_bound A hc₀ hδ x Φ y hΛ (hinv y hy) hup (k := 4) (j := 0) (M.dThetaPrime ζ) hdT hE hdm hd
  have b3 := be_shift_bound A hc₀ hδ x Φ y hΛ (hinv y hy) hup (k := 0) (j := 0) (M.gaugeT ζ) hg hE hdm hd
  have b4 := be_comp_bound A hc₀ δ x Φ y hΛ (hinv y hy) hup (k := 3) (j := 1) 0 ζ (N := 1) h3
    ENNReal.one_ne_top
  have hLb : 0 < M.Lb := M.gs_pos.trans (M.gs_lt.trans M.LT_lt)
  have hwx : 0 < M.w δ x := Real.rpow_pos_of_pos (div_pos hs hLb) _
  have hρ3 : ‖(M.w δ x)⁻¹ • ((M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ y)‖ ≤
      Λ ^ 3 * C₀ ^ ((3 : ℝ) / 2) * dm ^ δ := by
    refine b4.trans ?_
    rw [be_w_ratio]
    have h1 : (M.ρ (Φ y) / M.ρ x) ^ δ ≤ dm ^ δ := Real.rpow_le_rpow_of_nonpos hdm hd hδ
    have hC : 0 ≤ C₀ ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (A.C₀_pos hc₀ x).le _
    simp only [neg_zero, Real.rpow_zero, mul_one, ENNReal.toReal_one]
    norm_num
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (pow_nonneg hΛ _) hC)
  have hp0 : (M.ρ x)⁻¹ ^ 0 • chartReading Φ (M.gaugeT ζ) y = chartReading Φ (M.gaugeT ζ) y := by
    rw [pow_zero, one_smul]
  rw [hp0] at b3
  rw [hFl]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prod.smul_fst, Prod.fst_add, smul_add]
    refine (norm_add_le _ _).trans (add_le_add b1 ?_)
    have e : (M.w δ x)⁻¹ • ((M.τ₀ * M.ρ x) • (fderiv ℝ Theta ((M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ y)
        ((M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ y) : Alt 4)) =
        (M.τ₀ * M.ρ x) • (fderiv ℝ Theta ((M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ y)
        ((M.w δ x)⁻¹ • ((M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ y)) : Alt 4) := by
      rw [smul_comm, ← map_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (hCG _ _ hb hρ3) (by positivity)
  · simpa using b2
  · simpa using b3

end Existence
end EinsteinSmallDiameter
