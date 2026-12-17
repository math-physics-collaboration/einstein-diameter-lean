import EinsteinSmallDiameter.Approx.Gauge8ExtDefs

/-!
# JC0 helper: `baseC` is constant along the chart

`F₀` and `ω` have constant frame components (`F₀ = m̃(5e¹⁶ − 3e²⁴ + 3e³⁵)`, `proj_k E_i = δ_{ki}/L_k`), so
`ξ ↦ baseC P a b i j (Ψ̂ξ)` is constant, of size `≤ 24 m̃`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux1

open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM
open EinsteinSmallDiameter.Approx.BulkTorsion

/-- Same body as `GaugeExtX.baseCoef` (defined in `Gauge8ExtLeavesCoef.lean`, which imports this file). -/
noncomputable def baseC (P : Params) (a b : ℝ) (i j : Fin 6) (z : E6) : ℝ :=
  (F0 P (toE6.symm z) - omegaAB P a b) ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z]

theorem proj_frame_indep (P : Params) (y y' : H) (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) (i : Fin 6) :
    EuclideanSpace.proj k (frameVec P y i) = EuclideanSpace.proj k (frameVec P y' i) := by
  have hLT := P.LT_pos
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hL : (![P.LT, P.L2, P.L3, P.L2, P.L3, P.LT] k) ≠ 0 := by
    rcases hk with rfl | rfl | rfl | rfl <;> simp <;> positivity
  have e1 := eLin_eq_proj P y k hk (frameVec P y i)
  have e2 := eLin_eq_proj P y' k hk (frameVec P y' i)
  rw [eLin_frameVec] at e1 e2
  exact mul_left_cancel₀ hL (e1.symm.trans e2)

theorem baseC_const (P : Params) (a b : ℝ) (i j : Fin 6) (z z' : E6) :
    baseC P a b i j z = baseC P a b i j z' := by
  unfold baseC
  have hp : ∀ k : Fin 6, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) → ∀ l : Fin 6,
      EuclideanSpace.proj k (BulkTorsion.Xf P l z) = EuclideanSpace.proj k (BulkTorsion.Xf P l z') :=
    fun k hk l => proj_frame_indep P _ _ k hk l
  simp only [ContinuousAlternatingMap.sub_apply]
  have e0 : ∀ w : E6, F0 P (toE6.symm w) ![BulkTorsion.Xf P i w, BulkTorsion.Xf P j w] =
      Scales.mt P * (5 * evp 0 5 i j - 3 * evp 1 3 i j + 3 * evp 2 4 i j) := by
    intro w
    show F0 P (toE6.symm w) ![frameVec P (toE6.symm w) i, frameVec P (toE6.symm w) j] = _
    unfold F0
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, e2_eval, smul_eq_mul]
  rw [e0 z, e0 z']
  unfold omegaAB
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, CD.wedge2_apply, smul_eq_mul]
  rw [hp 1 (by simp) i, hp 1 (by simp) j, hp 3 (by simp) i, hp 3 (by simp) j,
    hp 2 (by simp) i, hp 2 (by simp) j, hp 4 (by simp) i, hp 4 (by simp) j]

theorem baseC_abs_le (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi)
    (a b : ℝ) (ha : |a| ≤ 1 / 8) (hb : |b| ≤ 1 / 8) (i j : Fin 6) (z : E6) :
    |baseC P a b i j z| ≤ 24 * Scales.mt P := by
  unfold baseC
  have hmt : 0 < Scales.mt P := mt_pos P
  have h1 : |F0 P (toE6.symm z) ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z]| ≤ 11 * Scales.mt P :=
    F0_frame_comps P (toE6.symm z) i j
  have h2 : |omegaAB P a b ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z]| ≤ 13 * Scales.mt P := by
    have := omega_part_bound P h23 hgs (toE6.symm z) a b ha hb (BulkTorsion.Xf P i z) (BulkTorsion.Xf P j z) 1 1
      (fun c => by
        show |eLin P (toE6.symm z) c (frameVec P (toE6.symm z) i)| ≤ 1
        rw [eLin_frameVec]; split_ifs <;> norm_num)
      (fun c => by
        show |eLin P (toE6.symm z) c (frameVec P (toE6.symm z) j)| ≤ 1
        rw [eLin_frameVec]; split_ifs <;> norm_num)
    unfold omegaAB
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, CD.wedge2_apply, smul_eq_mul]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    congr 1
    ring
  simp only [ContinuousAlternatingMap.sub_apply]
  refine (abs_sub _ _).trans ?_
  linarith

/-- **JC0 core**: the statement of `baseC_jets`. -/
theorem baseC_jets_aux : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : ℝ), |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
    ∀ (Fm : Fam) (n₀ : E3) (i j : Fin 6),
    ContDiff ℝ ∞ (fun ξ ↦ baseC P a b i j (psiHat P Fm n₀ ξ)) ∧
    ∀ k ≤ 5, ∀ ξ : NX, ‖iteratedFDeriv ℝ k (fun ξ ↦ baseC P a b i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
      C * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
  refine ⟨24, by norm_num, fun P h23 hgs a b ha hb Fm n₀ i j => ?_⟩
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hconst : (fun ξ : NX ↦ baseC P a b i j (psiHat P Fm n₀ ξ)) =
      fun _ ↦ baseC P a b i j (psiHat P Fm n₀ 0) :=
    funext fun ξ => baseC_const P a b i j _ _
  rw [hconst]
  refine ⟨contDiff_const, fun k hk ξ => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [norm_iteratedFDeriv_zero]
    simp only [zpow_zero, Nat.cast_zero, neg_zero, mul_one]
    rw [Real.norm_eq_abs]
    exact baseC_abs_le P h23 hgs a b ha hb i j _
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply, norm_zero]
    positivity

end CoefAux1
end GaugeExtX
end Approx
end EinsteinSmallDiameter
