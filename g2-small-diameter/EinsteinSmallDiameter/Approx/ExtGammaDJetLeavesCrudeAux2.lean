import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesCrudeAux1

/-!
# `crudeD_jets` helper 2 (DJ-8): the coframe at scale `1/(4m̃)`, jets of `dĴ₀`, `dV̂_F` of size `m̃`
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace CrudeAux

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX GaugeExtX.JFAux
open EinsteinSmallDiameter.Approx.ExtJet

theorem k_eq' (P : Params) : P.LT / (P.L2 * P.L3) = 2 * Scales.mt P := by
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  unfold Scales.mt
  field_simp

/-- The slope of the coframe is `4 m̃`. -/
theorem cfQ_norm_le (P : Params) (a : Fin 6) (ξ : NX) : ‖cfQ P a ξ‖ ≤ 4 * Scales.mt P * ‖ξ‖ := by
  have hmt := BulkTorsion.mt_pos P
  have hξ := norm_nonneg ξ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [Real.norm_eq_abs]
  have hv := norm_nonneg v
  have c1 : ∀ j, |v.1 j| ≤ ‖v‖ := fun j => abs_fst_le v j
  have c2 : ∀ j, |v.2 j| ≤ ‖v‖ := fun j => abs_snd_le v j
  have d1 : ∀ j, |ξ.1 j| ≤ ‖ξ‖ := fun j => abs_fst_le ξ j
  have d2 : ∀ j, |ξ.2 j| ≤ ‖ξ‖ := fun j => abs_snd_le ξ j
  have m1 : ∀ (x y : ℝ), |x| ≤ ‖ξ‖ → |y| ≤ ‖v‖ → |2 * Scales.mt P * x * y| ≤ 2 * Scales.mt P * (‖ξ‖ * ‖v‖) := by
    intro x y hx hy
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
    calc 2 * Scales.mt P * |x| * |y| ≤ 2 * Scales.mt P * ‖ξ‖ * ‖v‖ := by gcongr
      _ = _ := by ring
  fin_cases a
  · show |cfQ P 0 ξ v| ≤ _
    rw [cfQ_apply0, k_eq']
    have t1 := m1 (ξ.1 1) (v.1 2) (d1 1) (c1 2)
    have t2 := m1 (ξ.2 0) (v.2 1) (d2 0) (c2 1)
    have t3 := abs_sub (-(2 * Scales.mt P * ξ.1 1 * v.1 2)) (2 * Scales.mt P * ξ.2 0 * v.2 1)
    rw [abs_neg] at t3
    nlinarith
  · show |(cfQ P 1 ξ) v| ≤ _
    have : cfQ P 1 ξ = 0 := rfl
    rw [this]; simp; positivity
  · show |(cfQ P 2 ξ) v| ≤ _
    have : cfQ P 2 ξ = 0 := rfl
    rw [this]; simp; positivity
  · show |(cfQ P 3 ξ) v| ≤ _
    have : cfQ P 3 ξ = 0 := rfl
    rw [this]; simp; positivity
  · show |(cfQ P 4 ξ) v| ≤ _
    have : cfQ P 4 ξ = 0 := rfl
    rw [this]; simp; positivity
  · show |cfQ P 5 ξ v| ≤ _
    rw [cfQ_apply5]
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
    have t3 := abs_add_le (ξ.2 1 * v.1 1) (ξ.2 0 * v.1 2)
    have t4 : |ξ.2 1 * v.1 1| ≤ ‖ξ‖ * ‖v‖ := by rw [abs_mul]; exact mul_le_mul (d2 1) (c1 1) (abs_nonneg _) hξ
    have t5 : |ξ.2 0 * v.1 2| ≤ ‖ξ‖ * ‖v‖ := by rw [abs_mul]; exact mul_le_mul (d2 0) (c1 2) (abs_nonneg _) hξ
    have : |ξ.2 1 * v.1 1 + ξ.2 0 * v.1 2| ≤ 2 * (‖ξ‖ * ‖v‖) := by linarith
    have h6 := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)
    nlinarith


/-- The coframe at the scale `L' = 1/(4m̃)`. -/
theorem alphaF_JB' (P : Params) (Fm : Fam) (n₀ : E3) (k : ℕ) {U : Set NX} {ξ : NX} (hU : IsOpen U) (hξU : ξ ∈ U) (hξ : ‖ξ‖ ≤ P.LT) (i : Fin 6) :
    JB k U ξ (1 / (4 * Scales.mt P)) 2 (alphaF P Fm n₀ i) := by
  have hmt := BulkTorsion.mt_pos P
  have hT := P.LT_pos
  have hm32 := Gauge8.mt_mul_LT_le P
  set σ := BulkTorsion.psiSign Fm i with hσ
  set π := BulkTorsion.psiPerm Fm i with hπ
  have hσ1 : |σ| = 1 := BulkTorsion.abs_psiSign Fm i
  have hq : 0 ≤ 4 * Scales.mt P := by positivity
  have hf : ∀ ξ, chartCoframe P Fm n₀ i ξ = σ • cfA π + (σ • cfQ P π) ξ := by
    intro ξ
    refine ContinuousLinearMap.ext (fun v => ?_)
    rw [chartCoframe_apply]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
    have h := cf_eq P π ξ v
    rw [ContinuousLinearMap.add_apply] at h
    rw [← mul_add, h]
  have hQ : ∀ η, ‖(σ • cfQ P π) η‖ ≤ 4 * Scales.mt P * ‖η‖ := by
    intro η
    rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, hσ1, one_mul]
    exact cfQ_norm_le P π η
  have ha : ‖σ • cfA π‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, hσ1, one_mul]; exact norm_cfA_le π
  have h0 : JB k U ξ (1 / (4 * Scales.mt P)) 2 (chartCoframe P Fm n₀ i) := by
    refine JB.affine (by positivity) (σ • cfA π) (σ • cfQ P π) _ (4 * Scales.mt P) 2 hq hQ hf ?_ ?_
    · have : 4 * Scales.mt P * ‖ξ‖ ≤ 4 * Scales.mt P * P.LT := by gcongr
      nlinarith
    · rw [one_div, inv_inv]; nlinarith
  exact JB.comp_lie hU hξU (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toLinearIsometry h0

theorem Jp_eq (P : Params) (Fm : Fam) (n₀ : E3) : Jp P Fm n₀ = Jhat (alphaF P Fm n₀) := by
  funext η
  unfold Jp
  rw [framed_pullJ0]
  rfl

theorem Vp_eq (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) :
    ∃ a b c : Fin 6, Vp P Fm n₀ F = Vhat (alphaF P Fm n₀) a b c := by
  have key : ∀ a b c : Fin 6, nxFramed P n₀ (nxPullB P Fm (baseE3 P a b c)) = Vhat (alphaF P Fm n₀) a b c := by
    intro a b c
    funext η
    rw [framed_pull3]
    rfl
  cases F
  · exact ⟨0, 1, 2, funext fun η => congrFun (key 0 1 2) η⟩
  · exact ⟨0, 3, 4, funext fun η => congrFun (key 0 3 4) η⟩
  · exact ⟨2, 3, 5, funext fun η => congrFun (key 2 3 5) η⟩
  · exact ⟨1, 4, 5, funext fun η => congrFun (key 1 4 5) η⟩

theorem wedgeC11_JB' (P : Params) (Fm : Fam) (n₀ : E3) (k : ℕ) {U : Set NX} {ξ : NX} (hU : IsOpen U) (hξU : ξ ∈ U)
    (hξ : ‖ξ‖ ≤ P.LT) (i j : Fin 6) :
    JB k U ξ (1 / (4 * Scales.mt P)) (2 * 2 * 2 * 2 ^ k) (fun y => wedgeC 1 1 (alphaF P Fm n₀ i y) (alphaF P Fm n₀ j y)) := by
  have hmt := BulkTorsion.mt_pos P
  exact JB.bil hU hξU (by positivity) (wedgeC 1 1) (β := 2) (by norm_num) ExtJet.norm_wedgeC11_le
    (alphaF_JB' P Fm n₀ k hU hξU hξ i) (alphaF_JB' P Fm n₀ k hU hξU hξ j)

/-- `dĴ₀` has jets of size `m̃` (at scale `L_T`). -/
theorem dJp_JB (P : Params) (Fm : Fam) (n₀ : E3) {U : Set NX} {ξ : NX} (hU : IsOpen U) (hξU : ξ ∈ U)
    (hξ : ‖ξ‖ ≤ P.LT) :
    JB 3 U ξ P.LT (4608 * Scales.mt P) (fun y => (extDeriv (Jp P Fm n₀) y : NX [⋀^Fin (2 + 1)]→L[ℝ] ℝ)) := by
  have hmt := BulkTorsion.mt_pos P
  have hT := P.LT_pos
  have hm32 := Gauge8.mt_mul_LT_le P
  have hL' : 0 < 1 / (4 * Scales.mt P) := by positivity
  have hW := wedgeC11_JB' P Fm n₀ 4 hU hξU hξ
  have hJ : JB 4 U ξ (1 / (4 * Scales.mt P)) (2 * 2 * 2 * 2 ^ 4 + 2 * 2 * 2 * 2 ^ 4 + 2 * 2 * 2 * 2 ^ 4) (Jhat (alphaF P Fm n₀)) := by
    unfold Jhat
    exact (((hW 0 5).neg).sub hU hξU (hW 1 3)).add hU hξU (hW 2 4)
  rw [← Jp_eq] at hJ
  have h1 := JB_extDeriv hU hξU hL' hJ
  refine JB_rescale hT (by rw [le_div_iff₀ (by positivity)]; nlinarith) (JB.mono h1 hL' (le_of_eq ?_))
  field_simp
  norm_num

theorem dVp_JB (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) {U : Set NX} {ξ : NX} (hU : IsOpen U) (hξU : ξ ∈ U)
    (hξ : ‖ξ‖ ≤ P.LT) :
    JB 3 U ξ P.LT (196608 * Scales.mt P) (fun y => (extDeriv (Vp P Fm n₀ F) y : NX [⋀^Fin (3 + 1)]→L[ℝ] ℝ)) := by
  have hmt := BulkTorsion.mt_pos P
  have hT := P.LT_pos
  have hm32 := Gauge8.mt_mul_LT_le P
  have hL' : 0 < 1 / (4 * Scales.mt P) := by positivity
  obtain ⟨a, b, c, hV⟩ := Vp_eq P Fm n₀ F
  have hW := wedgeC11_JB' P Fm n₀ 4 hU hξU hξ
  have hV' : JB 4 U ξ (1 / (4 * Scales.mt P)) (3 * 2 * (2 * 2 * 2 * 2 ^ 4) * 2 ^ 4) (Vhat (alphaF P Fm n₀) a b c) := by
    unfold Vhat
    exact JB.bil hU hξU hL' (wedgeC 1 2) (β := 3) (by norm_num) ExtJet.norm_wedgeC12_le
      (alphaF_JB' P Fm n₀ 4 hU hξU hξ a) (hW b c)
  rw [← hV] at hV'
  have h1 := JB_extDeriv hU hξU hL' hV'
  refine JB_rescale hT (by rw [le_div_iff₀ (by positivity)]; nlinarith) (JB.mono h1 hL' (le_of_eq ?_))
  field_simp
  norm_num

end CrudeAux
end DJet
end Approx
end EinsteinSmallDiameter
