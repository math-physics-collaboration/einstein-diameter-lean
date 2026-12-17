import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux9
import EinsteinSmallDiameter.Approx.AtlasBulkJet3Aux6
import EinsteinSmallDiameter.Approx.AtlasBulkJet3Aux8

/-!
# Third frame derivatives of the curvature components `FF` and of `c`; jets of order 3 of `FF` along the bulk chart
(companions of `cn_FF_jets2`, `cn_c6_jets`, `abx_FF_chart_jets`).
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace Jet3

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

/-- Frame derivatives of any positive order of `FF`: `E_l FF = E_l β − Σ_F ⋆_F E_l u_F` on `{r_min > 0}`. -/
theorem DIter_FF_gen (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3)
    (l : List (Fin 6)) (hl : l ≠ []) (z : E6) (hz : z ∈ posSet I.P) :
    DIter I.P l (FF I) z = DIter I.P l (fun w => betaStd I (toE6.symm w)) z -
      ∑ F : Fin 4, starC F (DIter I.P l (uvec I.P F) z) := by
  have hU := isOpen_posSet I.P
  have hβ : ∀ w ∈ posSet I.P, ContDiffAt ℝ ∞ (fun w : E6 => betaStd I (toE6.symm w)) w :=
    fun w hw => betaStd_smooth I hF h23 w hw
  have hu : ∀ F : Fin 4, ∀ w ∈ posSet I.P, ContDiffAt ℝ ∞ (fun w => starC F (uvec I.P F w)) w := fun F w hw =>
    (starC F).contDiff.contDiffAt.comp w (uvec_smooth I.P h23 F w hw)
  set S : E6 → Alt 2 := fun w => ∑ F : Fin 4, starC F (uvec I.P F w) with hS
  have hSs : ∀ w ∈ posSet I.P, ContDiffAt ℝ ∞ S w := fun w hw => ContDiffAt.sum fun F _ => hu F w hw
  have e : FF I = fun w => (((fun w : E6 => betaStd I (toE6.symm w)) w + (-1 : ℝ) • S w) + F0s (Scales.mt I.P)) := by
    funext w
    simp only [FF, hS, neg_smul, one_smul]
    rw [sub_eq_add_neg, add_comm (F0s (Scales.mt I.P)) (betaStd I (toE6.symm w)), add_right_comm]
    congr 2
    exact (neg_one_smul ℝ _).symm
  have h1 := congrFun (DIter_add_const I.P (fun w => (fun w : E6 => betaStd I (toE6.symm w)) w + (-1 : ℝ) • S w)
    (F0s (Scales.mt I.P)) l hl) z
  rw [e, h1]
  rw [DIter_add I.P hU _ _ hβ (fun w hw => (hSs w hw).const_smul (-1 : ℝ)) l z hz,
    DIter_smul I.P hU S (-1 : ℝ) hSs l z hz, hS, DIter_sum I.P hU Finset.univ (fun F w => starC F (uvec I.P F w)) hu l z hz]
  have hc : ∀ F : Fin 4, DIter I.P l (fun w => starC F (uvec I.P F w)) z = starC F (DIter I.P l (uvec I.P F) z) :=
    fun F => DIter_clm I.P hU (uvec I.P F) (starC F) (fun w hw => uvec_smooth I.P h23 F w hw) l z hz
  simp only [hc, neg_smul, one_smul, sub_eq_add_neg]

/-- Norm of the frame derivatives of `u_F = (h_F frame derivatives)` from the frame derivatives of `h_F` one order higher. -/
theorem DIter_uvec_norm (P : Params) (h23 : P.L2 = P.L3) (F : Fin 4) (l : List (Fin 6)) (y : H)
    (hz : toE6 y ∈ posSet P) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ a : Fin 6, |efdIter P (l ++ [a]) (hFi P F) y| ≤ B) :
    ‖DIter P l (uvec P F) (toE6 y)‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun a => ?_
  have hsm : ∀ w ∈ posSet P, ContDiffAt ℝ ∞ (uvec P F) w := fun w hw => uvec_smooth P h23 F w hw
  have h1 := DIter_clm P (isOpen_posSet P) (uvec P F) (ContinuousLinearMap.proj a) hsm l (toE6 y) hz
  simp only [ContinuousLinearMap.proj_apply] at h1
  rw [← h1]
  have e2 : (fun w => uvec P F w a) = DIter P [a] (hFi P F ∘ toE6.symm) := by
    funext w
    exact efdIter_eq_DIter P [a] (hFi P F) w
  rw [e2, ← DIter_append]
  have h3 : DIter P (l ++ [a]) (hFi P F ∘ toE6.symm) (toE6 y) = efdIter P (l ++ [a]) (hFi P F) y :=
    (efdIter_eq_DIter' P (l ++ [a]) (hFi P F) y).symm
  rw [h3, Real.norm_eq_abs]
  exact h a

/-- **Third frame derivatives of the curvature components** (order `3`; companion of `cn_FF_jets2`). -/
theorem cn_FF_jets3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), 0 ≤ C ∧ ∀ (N : ℕ), N₀ ≤ N → ∀ y : H,
    (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
    ∀ i j k : Fin 6, ‖DIter (Is N).P [k] (DIter (Is N).P [j] (DIter (Is N).P [i] (FF (Is N)))) (toE6 y)‖ ≤
      C * (Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * (varrho (Is N).P y)⁻¹ ^ 3 +
        Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * (varrho (Is N).P y)⁻¹ ^ 4) := by
  obtain ⟨Cb, Nb, hb⟩ := bt_beta_bound3 hI hF
  obtain ⟨Ch, hCh0, hh⟩ := cn_hF_dbound4 hI
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  set Cs : ℝ := ∑ F : Fin 4, ‖starC F‖ with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨|Cb| + Cs * Ch, max Nb Ne, by positivity, fun N hN y hy i j k => ?_⟩
  have hNb : Nb ≤ N := (le_max_left _ _).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
  set P := (Is N).P with hP
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hE
  set m := Scales.mt P with hm
  set ϱ := varrho P y with hϱ
  have hm0 : 0 < m := cn_mt_pos P
  have hLT := P.LT_pos
  have hϱpos : 0 < ϱ := lt_of_lt_of_le (by positivity) (cn_varrho_ge P y hy)
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  have hz : toE6 y ∈ posSet P := by
    show 0 < rmin _ _ _ (toE6.symm (toE6 y))
    rw [Equiv.symm_apply_apply]
    exact lt_of_lt_of_le (by positivity) hy
  have h23 := hI.L2_eq_L3 N
  have e1 := DIter_FF_gen (Is N) (hF N) h23 [k, j, i] (by simp) (toE6 y) hz
  show ‖DIter P [k, j, i] (FF (Is N)) (toE6 y)‖ ≤ _
  rw [e1]
  have hb3 : ‖DIter P [k, j, i] (fun w => betaStd (Is N) (toE6.symm w)) (toE6 y)‖ ≤ Cb * m * E * ϱ⁻¹ ^ 3 := by
    have e3 : DIter P [k, j, i] (fun w => betaStd (Is N) (toE6.symm w)) (toE6 y) =
        efdIter P [k, j, i] (betaStd (Is N)) y := by
      rw [efdIter_eq_DIter']
    rw [e3]
    have := hb N hNb y hy [k, j, i] (by simp)
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at this
    exact this
  have hu4 : ∀ F : Fin 4, ‖DIter P [k, j, i] (uvec P F) (toE6 y)‖ ≤ Ch * E * ϱ⁻¹ ^ 4 := fun F => by
    refine DIter_uvec_norm P h23 F [k, j, i] y hz _ (by positivity) (fun a => ?_)
    have := hh N F y ([k, j, i] ++ [a]) (by simp) hy
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at this
    exact this
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add hb3 (norm_sum_le _ _ |>.trans (Finset.sum_le_sum fun F _ =>
    ((starC F).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu4 F) (norm_nonneg _))))).trans ?_
  have hCsum : ∑ F : Fin 4, ‖starC F‖ * (Ch * E * ϱ⁻¹ ^ 4) = Cs * (Ch * E * ϱ⁻¹ ^ 4) := by
    rw [hCs, Finset.sum_mul]
  rw [hCsum]
  have hb0 : Cb * m * E * ϱ⁻¹ ^ 3 ≤ |Cb| * (m * E * ϱ⁻¹ ^ 3) := by
    calc Cb * m * E * ϱ⁻¹ ^ 3 = Cb * (m * E * ϱ⁻¹ ^ 3) := by ring
      _ ≤ |Cb| * (m * E * ϱ⁻¹ ^ 3) := by gcongr; exact le_abs_self _
  have hpos1 : 0 ≤ m * E * ϱ⁻¹ ^ 3 := by positivity
  have hpos2 : 0 ≤ E * ϱ⁻¹ ^ 4 := by positivity
  have e : (|Cb| + Cs * Ch) * (m * E * ϱ⁻¹ ^ 3 + E * ϱ⁻¹ ^ 4) -
      (|Cb| * (m * E * ϱ⁻¹ ^ 3) + Cs * (Ch * E * ϱ⁻¹ ^ 4)) =
      Cs * Ch * (m * E * ϱ⁻¹ ^ 3) + |Cb| * (E * ϱ⁻¹ ^ 4) := by ring
  have e' : 0 ≤ Cs * Ch * (m * E * ϱ⁻¹ ^ 3) + |Cb| * (E * ϱ⁻¹ ^ 4) := by positivity
  linarith [hb0, e, e']

/-- **Frame derivatives of `c` on `ℝ⁶`, orders `1, 2, 3`** (companion of `cn_c6_jets`). -/
theorem cn_c6_jets3 (hI : FamilyScales Is) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (y : H),
    (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
    ∀ i j k : Fin 6, ‖DIter (Is N).P [k] (DIter (Is N).P [j] (DIter (Is N).P [i] (c6 (Is N).P))) (toE6 y)‖ ≤
      C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * (varrho (Is N).P y)⁻¹ ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := cn_cF_dbound hI
  refine ⟨C, hC0, fun N y hy i j k => ?_⟩
  have hLT := (Is N).P.LT_pos
  have hz : toE6 y ∈ posSet (Is N).P := by
    show 0 < rmin _ _ _ (toE6.symm (toE6 y))
    rw [Equiv.symm_apply_apply]
    exact lt_of_lt_of_le (by positivity) hy
  have hsm := c6_smooth (Is N).P (hI.L2_eq_L3 N)
  show ‖DIter (Is N).P [k, j, i] (c6 (Is N).P) (toE6 y)‖ ≤ _
  have hnn : 0 ≤ C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * (varrho (Is N).P y)⁻¹ ^ 3 := by
    have h0 := (norm_nonneg _).trans (hC N 0 y [] (by simp) hy)
    simp only [List.length_nil, pow_zero, mul_one] at h0
    exact mul_nonneg h0 (pow_nonneg (inv_nonneg.2 (lt_of_lt_of_le (by positivity)
      (cn_varrho_ge (Is N).P y hy)).le) 3)
  refine (pi_norm_le_iff_of_nonneg hnn).2 fun F => ?_
  have h1 := DIter_clm (Is N).P (isOpen_posSet (Is N).P) (c6 (Is N).P) (ContinuousLinearMap.proj F) hsm [k, j, i]
    (toE6 y) hz
  simp only [ContinuousLinearMap.proj_apply] at h1
  rw [← h1]
  have h2 : DIter (Is N).P [k, j, i] (fun w => c6 (Is N).P w F) (toE6 y) =
      efdIter (Is N).P [k, j, i] (fun y => cF (Is N).P (famOf F) y - 1 + 1) y := by
    rw [efdIter_eq_DIter']
    congr 1
    funext w
    simp [c6, cvec]
  rw [h2]
  have h3 := cn_efdIter_add_const (Is N).P [k, j, i] (by simp) (fun y => cF (Is N).P (famOf F) y - 1) 1 y
  rw [h3, Real.norm_eq_abs]
  have := hC N F y [k, j, i] (by simp) hy
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Real.norm_eq_abs] at this
  exact this

/-- **Order-3 jets of the curvature components along the bulk chart** (companion of `abx_FF_chart_jets`, whose orders
`0, 1, 2` remain valid): on an open set `U` of the chart ball where `L_T/64 ≤ r_min ∘ Y` and `ϱ ≥ ϱ₀`,
`‖D³(v ↦ FF (abxBase v))‖ ≤ 216 Ls³ M₃ + 432 (m̃ s²) Ls M₂` with `M₂ = C(m̃ E ϱ₀⁻² + E ϱ₀⁻³)`,
`M₃ = C(m̃ E ϱ₀⁻³ + E ϱ₀⁻⁴)`, `E = ε log(1/ε)`, `Ls = |s|(1 + 4m̃|s|r)`. -/
theorem abx_FF_chart_jets3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), 0 ≤ C ∧ ∀ (N : ℕ), N₀ ≤ N → ∀ (s : ℝ) (u : E6) {U : Set E7} (hU : IsOpen U) {r : ℝ}
      (hr : ∀ q ∈ U, ‖q‖ ≤ r) {ϱ₀ : ℝ} (hϱ₀ : 0 < ϱ₀)
      (hrm : ∀ q ∈ U, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
        (toE6.symm (abxBase (Is N).P s u q)))
      (hϱ : ∀ q ∈ U, ϱ₀ ≤ varrho (Is N).P (toE6.symm (abxBase (Is N).P s u q))),
      ∀ q ∈ U, ‖iteratedFDeriv ℝ 3 (fun q => FF (Is N) (abxBase (Is N).P s u q)) q‖ ≤
        216 * (|s| * (1 + 4 * Scales.mt (Is N).P * |s| * r)) ^ 3 *
          (C * (Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * ϱ₀⁻¹ ^ 3 +
            Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * ϱ₀⁻¹ ^ 4)) +
        432 * (Scales.mt (Is N).P * s ^ 2) * (|s| * (1 + 4 * Scales.mt (Is N).P * |s| * r)) *
          (C * (Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * ϱ₀⁻¹ ^ 2 +
            Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * ϱ₀⁻¹ ^ 3)) := by
  obtain ⟨C2, N2, hC2, h2⟩ := cn_FF_jets2 hI hF
  obtain ⟨C3, N3, hC3, h3⟩ := cn_FF_jets3 hI hF
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  refine ⟨max C2 C3, max (max N2 N3) Ne, le_max_of_le_left hC2, fun N hN s u U hU r hr ϱ₀ hϱ₀ hrm hϱ q hq => ?_⟩
  have hN2 : N2 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN3 : N3 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
  set P := (Is N).P with hP
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hE
  set m := Scales.mt P with hm
  have hm0 : 0 ≤ m := (cn_mt_pos P).le
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  have hLT := P.LT_pos
  have h23 := hI.L2_eq_L3 N
  have hi0 : 0 ≤ ϱ₀⁻¹ := inv_nonneg.2 hϱ₀.le
  have hinv : ∀ q ∈ U, (varrho P (toE6.symm (abxBase P s u q)))⁻¹ ≤ ϱ₀⁻¹ := fun q hq =>
    inv_anti₀ hϱ₀ (hϱ q hq)
  have hposq : ∀ q ∈ U, 0 < varrho P (toE6.symm (abxBase P s u q)) := fun q hq => hϱ₀.trans_le (hϱ q hq)
  have hpos : ∀ q ∈ U, abxBase P s u q ∈ posSet P := fun q hq => by
    show 0 < rmin _ _ _ (toE6.symm (abxBase P s u q))
    exact lt_of_lt_of_le (by positivity) (hrm q hq)
  have hg : ∀ q ∈ U, ContDiffAt ℝ ∞ (FF (Is N)) (abxBase P s u q) := fun q hq =>
    FF_smooth (Is N) (hF N) h23 _ (hpos q hq)
  have e0 : ∀ q ∈ U, toE6 (toE6.symm (abxBase P s u q)) = abxBase P s u q := fun q _ => by simp
  have hM2 : ∀ q ∈ U, ∀ i j : Fin 6, ‖DIter P [j] (DIter P [i] (FF (Is N))) (abxBase P s u q)‖ ≤
      max C2 C3 * (m * E * ϱ₀⁻¹ ^ 2 + E * ϱ₀⁻¹ ^ 3) := by
    intro q hq i j
    have := h2 N hN2 (toE6.symm (abxBase P s u q)) (hrm q hq) i j
    rw [e0 q hq] at this
    refine this.trans ?_
    have hv := hinv q hq
    have hv0 := inv_nonneg.2 (hposq q hq).le
    calc _ ≤ C2 * (m * E * ϱ₀⁻¹ ^ 2 + E * ϱ₀⁻¹ ^ 3) := by gcongr
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have hM3 : ∀ q ∈ U, ∀ i j k : Fin 6, ‖DIter P [k] (DIter P [j] (DIter P [i] (FF (Is N)))) (abxBase P s u q)‖ ≤
      max C2 C3 * (m * E * ϱ₀⁻¹ ^ 3 + E * ϱ₀⁻¹ ^ 4) := by
    intro q hq i j k
    have := h3 N hN3 (toE6.symm (abxBase P s u q)) (hrm q hq) i j k
    rw [e0 q hq] at this
    refine this.trans ?_
    have hv := hinv q hq
    have hv0 := inv_nonneg.2 (hposq q hq).le
    calc _ ≤ C3 * (m * E * ϱ₀⁻¹ ^ 3 + E * ϱ₀⁻¹ ^ 4) := by gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _
  exact abx_comp_jets3 P s u (FF (Is N)) hU hr hg hM2 hM3 q hq

end Jet3
end Approx
end EinsteinSmallDiameter
