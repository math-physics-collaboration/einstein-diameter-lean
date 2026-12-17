import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvDef
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvAlg
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvModel

open scoped ContDiff ComplexConjugate Matrix

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-!
# `coordRm_bound` from the model bound and the closeness of the Riemann components (helper file for `curv_le_of_end`)

`coordRm_bound_of`: from `coordRm_model` (statement as hypothesis) and `coordRiem_close` (statement as hypothesis), via
`pointwise_bound` (AuxCurvAlg), `QG_lower` (AuxCurvModel) and the entry bounds `entry_bounds` (`metric_close` at order 0).
-/

variable (AH : AtiyahHitchinData)

/-- `t^(-3)` squared. -/
theorem rpow_neg_three_sq (t : ℝ) (ht : 0 < t) : (t ^ (-3 : ℝ)) ^ 2 = (t ^ 6)⁻¹ := by
  rw [Real.rpow_neg ht.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [inv_pow, ← pow_mul]

/-- Entry bounds on the model metric and its distance to `P`, uniform in the entries. -/
theorem entry_bounds (T0 : ℝ) (hT0 : 3 ≤ T0) (hR : AH.R₁ ≤ T0) :
    ∃ (C0 : ℝ) (N0 : ℕ) (CG : ℝ) (NG : ℕ), 0 ≤ C0 ∧ 0 ≤ CG ∧ ∀ z : C2, T0 < sqNorm z →
      (∑ a : Fin 4, ∑ b : Fin 4, |pullMetric AH.endMap z a b - GTN z a b|) ≤
          C0 * (2 * sqNorm z) ^ N0 * Real.exp (-AH.c * sqNorm z) ∧
      (∑ a : Fin 4, ∑ b : Fin 4, |GTN z a b|) ≤ CG * (2 * sqNorm z) ^ NG := by
  have hT1 : (1:ℝ) ≤ T0 := by linarith
  obtain ⟨-, hE0, -⟩ := metric_close_entries AH T0 hT0 hR
  have heE : ExpS AH.c T0 (fun z => ∑ a : Fin 4, ∑ b : Fin 4, |pullMetric AH.endMap z a b - GTN z a b|) :=
    ExpS.sum hT1 _ fun a _ => ExpS.sum hT1 _ fun b _ => (hE0 a b).abs
  have hgP : PolyB T0 (fun z => ∑ a : Fin 4, ∑ b : Fin 4, |GTN z a b|) :=
    PolyB.sum hT1 _ fun a _ => PolyB.sum hT1 _ fun b _ => (DPoly.gtn hT0 a b).poly.abs
  obtain ⟨C0, N0, h0⟩ := heE
  obtain ⟨CG, NG, hG⟩ := hgP
  refine ⟨|C0|, N0, |CG|, NG, abs_nonneg _, abs_nonneg _, fun z hz => ⟨?_, ?_⟩⟩
  · have := h0 z hz
    have h1 : abs (∑ a : Fin 4, ∑ b : Fin 4, |pullMetric AH.endMap z a b - GTN z a b|) =
        ∑ a : Fin 4, ∑ b : Fin 4, |pullMetric AH.endMap z a b - GTN z a b| :=
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hp : 0 ≤ (2 * sqNorm z) ^ N0 * Real.exp (-AH.c * sqNorm z) := by
      have := sqNorm_nonneg' z; positivity
    simp only [h1] at this
    calc _ ≤ C0 * (2 * sqNorm z) ^ N0 * Real.exp (-AH.c * sqNorm z) := this
      _ ≤ |C0| * (2 * sqNorm z) ^ N0 * Real.exp (-AH.c * sqNorm z) := by
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hp
  · have := hG z hz
    have h1 : abs (∑ a : Fin 4, ∑ b : Fin 4, |GTN z a b|) = ∑ a : Fin 4, ∑ b : Fin 4, |GTN z a b| :=
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hp : 0 ≤ (2 * sqNorm z) ^ NG := by have := sqNorm_nonneg' z; positivity
    simp only [h1] at this
    calc _ ≤ CG * (2 * sqNorm z) ^ NG := this
      _ ≤ |CG| * (2 * sqNorm z) ^ NG := mul_le_mul_of_nonneg_right (le_abs_self _) hp

/-- `P` is positive semidefinite near the model. -/
theorem QF_P_nonneg (G P : Fin 4 → Fin 4 → ℝ) (t : ℝ) (ht : 4 ≤ t)
    (hGlow : ∀ x, 8 / t * eNorm x ≤ QF G x) (ε : ℝ) (hε : ∀ a b, |P a b - G a b| ≤ ε) (hεt : ε * t ≤ 1)
    (v : Fin 4 → ℝ) : 0 ≤ QF P v := by
  have tpos : 0 < t := by linarith
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 0)
  have hQ : 0 ≤ QF G v := le_trans (mul_nonneg (by positivity) (eNorm_nonneg v)) (hGlow v)
  have hE : eNorm v ≤ t / 8 * QF G v := by
    have := mul_le_mul_of_nonneg_left (hGlow v) (show 0 ≤ t / 8 by positivity)
    have e : t / 8 * (8 / t * eNorm v) = eNorm v := by field_simp
    linarith
  have hd := QF_diff_le P G ε hε v
  have h1 : ε * (4 * eNorm v) ≤ QF G v / 2 := by
    have := mul_le_mul_of_nonneg_left hE (show 0 ≤ ε * 4 by positivity)
    have h2 : ε * 4 * (t / 8 * QF G v) = (ε * t) * (QF G v / 2) := by ring
    have h3 : (ε * t) * (QF G v / 2) ≤ 1 * (QF G v / 2) :=
      mul_le_mul_of_nonneg_right hεt (by linarith)
    nlinarith
  have h4 := abs_le.1 (hd.trans h1)
  nlinarith

set_option maxHeartbeats 800000 in
/-- **C4 from C2 and C3.** -/
theorem coordRm_bound_of
    (hmodel : ∃ C : ℝ, ∀ z : C2, 4 ≤ sqNorm z → ∀ x y w : Fin 4 → ℝ,
      Real.sqrt (normSqP GTN z (coordRm GTN z x y w)) ≤
        C * sqNorm z ^ (-3 : ℝ) * Real.sqrt (normSqP GTN z x) * Real.sqrt (normSqP GTN z y) *
          Real.sqrt (normSqP GTN z w))
    (hclose : ∃ (C : ℝ) (N : ℕ) (T : ℝ), AH.R₁ < T ∧ 4 ≤ T ∧ ∀ z : C2, T < sqNorm z → ∀ l k i j,
      |coordRiem (pullMetric AH.endMap) z l k i j - coordRiem GTN z l k i j| ≤
        C * (2 * sqNorm z) ^ N * Real.exp (-AH.c * sqNorm z)) :
    ∃ R₀ Crm : ℝ, ∀ z : C2, R₀ ≤ sqNorm z → ∀ x y w : Fin 4 → ℝ,
      Real.sqrt (normSqP (pullMetric AH.endMap) z (coordRm (pullMetric AH.endMap) z x y w)) ≤
        Crm * sqNorm z ^ (-3 : ℝ) * Real.sqrt (normSqP (pullMetric AH.endMap) z x) *
          Real.sqrt (normSqP (pullMetric AH.endMap) z y) * Real.sqrt (normSqP (pullMetric AH.endMap) z w) := by
  obtain ⟨C2, hC2⟩ := hmodel
  obtain ⟨C, N, T, hTR, hT4, hcl⟩ := hclose
  have hT03 : (3 : ℝ) ≤ max 4 AH.R₁ := by have := le_max_left 4 AH.R₁; linarith
  have hR : AH.R₁ ≤ max 4 AH.R₁ := le_max_right _ _
  obtain ⟨C0, N0, CG, NG, hC0, hCG, hb⟩ := entry_bounds AH (max 4 AH.R₁) hT03 hR
  obtain ⟨T2, hT2, h2⟩ := pe_small AH.c C0 1 (N0 + 1) AH.c_pos one_pos
  obtain ⟨T3, hT3, h3⟩ := pe_small (2 * AH.c) (CG * C ^ 2) 1 (NG + 2 * N + 9) (by linarith [AH.c_pos]) one_pos
  refine ⟨max (max T (max 4 AH.R₁)) (max T2 T3) + 1, Real.sqrt (32 * (C2 ^ 2 + 2)), fun z hz x y w => ?_⟩
  have hz1 : max T (max 4 AH.R₁) < sqNorm z := by
    have := le_max_left (max T (max 4 AH.R₁)) (max T2 T3); linarith
  have hz2 : max T2 T3 < sqNorm z := by
    have := le_max_right (max T (max 4 AH.R₁)) (max T2 T3); linarith
  have hzT : T < sqNorm z := lt_of_le_of_lt (le_max_left _ _) hz1
  have hzT0 : max 4 AH.R₁ < sqNorm z := lt_of_le_of_lt (le_max_right _ _) hz1
  have hzT2 : T2 < sqNorm z := lt_of_le_of_lt (le_max_left _ _) hz2
  have hzT3 : T3 < sqNorm z := lt_of_le_of_lt (le_max_right _ _) hz2
  have ht4 : 4 ≤ sqNorm z := by have := le_max_left 4 AH.R₁; linarith
  set t := sqNorm z with ht
  have tpos : 0 < t := by linarith
  obtain ⟨hεb, hKb⟩ := hb z hzT0
  set ε := ∑ a : Fin 4, ∑ b : Fin 4, |pullMetric AH.endMap z a b - GTN z a b| with hεdef
  set K := ∑ a : Fin 4, ∑ b : Fin 4, |GTN z a b| with hKdef
  have hε : ∀ a b, |pullMetric AH.endMap z a b - GTN z a b| ≤ ε := fun a b =>
    entry_le_sum (fun a b => pullMetric AH.endMap z a b - GTN z a b) a b
  have hK : ∀ a b, |GTN z a b| ≤ K := fun a b => entry_le_sum (fun a b => GTN z a b) a b
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 0)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0)
  have hexp0 : 0 < Real.exp (-AH.c * t) := Real.exp_pos _
  have hεt : ε * t ≤ 1 := by
    have h1 : ε * t ≤ (C0 * (2 * t) ^ N0 * Real.exp (-AH.c * t)) * (2 * t) :=
      mul_le_mul hεb (by linarith) tpos.le (by positivity)
    have h4 := h2 t hzT2
    calc ε * t ≤ _ := h1
      _ = C0 * (2 * t) ^ (N0 + 1) * Real.exp (-AH.c * t) := by ring
      _ ≤ 1 := h4
  set δ := C * (2 * t) ^ N * Real.exp (-AH.c * t) with hδdef
  have hKδ : K * δ ^ 2 * t ^ 9 ≤ 1 := by
    have h5 : K * δ ^ 2 * t ^ 9 ≤ (CG * (2 * t) ^ NG) * δ ^ 2 * (2 * t) ^ 9 := by
      have ht9 : t ^ 9 ≤ (2 * t) ^ 9 := pow_le_pow_left₀ tpos.le (by linarith) 9
      exact mul_le_mul (mul_le_mul_of_nonneg_right hKb (sq_nonneg _)) ht9 (by positivity)
        (mul_nonneg (by positivity) (sq_nonneg _))
    have h6 := h3 t hzT3
    refine h5.trans (le_trans (le_of_eq ?_) h6)
    have hexp : Real.exp (-AH.c * t) ^ 2 = Real.exp (-(2 * AH.c) * t) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    simp only [hδdef, mul_pow, hexp]
    rw [pow_add, pow_add, ← pow_mul]
    ring
  have hGlow : ∀ v, 8 / t * eNorm v ≤ QF (GTN z) v := fun v => QG_lower z ht4 v
  have hQGnn : ∀ v, 0 ≤ QF (GTN z) v := fun v =>
    le_trans (mul_nonneg (by positivity) (eNorm_nonneg v)) (hGlow v)
  have hQP := QF_P_nonneg (GTN z) (pullMetric AH.endMap z) t ht4 hGlow ε hε hεt
  have hmodel' : ∀ x y w, QF (GTN z) (rmv (fun l k i j => coordRiem GTN z l k i j) x y w) ≤
      C2 ^ 2 * (t ^ 6)⁻¹ * (QF (GTN z) x * QF (GTN z) y * QF (GTN z) w) := by
    intro x y w
    have h := hC2 z ht4 x y w
    rw [Real.sqrt_le_iff] at h
    refine h.2.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, rpow_neg_three_sq t tpos]
    have e1 : Real.sqrt (normSqP GTN z x) ^ 2 = QF (GTN z) x := Real.sq_sqrt (hQGnn x)
    have e2 : Real.sqrt (normSqP GTN z y) ^ 2 = QF (GTN z) y := Real.sq_sqrt (hQGnn y)
    have e3 : Real.sqrt (normSqP GTN z w) ^ 2 = QF (GTN z) w := Real.sq_sqrt (hQGnn w)
    rw [e1, e2, e3]
    ring
  have hfin := pointwise_bound (GTN z) (pullMetric AH.endMap z) t ht4 hGlow K ε δ C2 hK hε hεt
    (fun l k i j => coordRiem GTN z l k i j) (fun l k i j => coordRiem (pullMetric AH.endMap) z l k i j)
    (fun l k i j => hcl z hzT l k i j) hmodel' hKδ x y w
  have hnn : 0 ≤ 32 * (C2 ^ 2 + 2) * (t ^ 6)⁻¹ * (QF (pullMetric AH.endMap z) x *
      QF (pullMetric AH.endMap z) y * QF (pullMetric AH.endMap z) w) := by
    have := hQP x; have := hQP y; have := hQP w
    positivity
  have hsq : 32 * (C2 ^ 2 + 2) * (t ^ 6)⁻¹ * (QF (pullMetric AH.endMap z) x *
      QF (pullMetric AH.endMap z) y * QF (pullMetric AH.endMap z) w) =
      (Real.sqrt (32 * (C2 ^ 2 + 2)) * t ^ (-3 : ℝ) * Real.sqrt (QF (pullMetric AH.endMap z) x) *
        Real.sqrt (QF (pullMetric AH.endMap z) y) * Real.sqrt (QF (pullMetric AH.endMap z) w)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, rpow_neg_three_sq t tpos,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (hQP x), Real.sq_sqrt (hQP y), Real.sq_sqrt (hQP w)]
    ring
  calc Real.sqrt (normSqP (pullMetric AH.endMap) z (coordRm (pullMetric AH.endMap) z x y w))
      ≤ Real.sqrt (32 * (C2 ^ 2 + 2) * (t ^ 6)⁻¹ * (QF (pullMetric AH.endMap z) x *
        QF (pullMetric AH.endMap z) y * QF (pullMetric AH.endMap z) w)) := Real.sqrt_le_sqrt hfin
    _ = _ := by
      rw [hsq, Real.sqrt_sq (by positivity)]
      rfl

end EinsteinSmallDiameter.Construction.AHEndAux
