import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux1
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux6

/-!
# `ExtGammaAssemblyAux1`: generic algebra of `EndReadU` (monotone, negation) and the scale arithmetic of the family

`endReadU_mono_X6`, `endReadU_neg_X6`; `scale_X6`: `m̃ r_c = πε/40`, `m̃ L_T = πε/5`, `m̃ g_s = πε²/5`; `one_le_log_X6`.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace X6

open Construction Existence Nil AHEndModel Models
open EndDefs

theorem endReadU_mono_X6 (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (fo : EndRough k)
    (j : ℕ) (e e' : ℝ) (h : EndReadU P n₀ north x₀ ψ₀ s fo j e) (hee : e ≤ e') :
    EndReadU P n₀ north x₀ ψ₀ s fo j e' :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hee)⟩

theorem endReadU_neg_X6 (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (fo : EndRough k)
    (j : ℕ) (e : ℝ) (h : EndReadU P n₀ north x₀ ψ₀ s fo j e) :
    EndReadU P n₀ north x₀ ψ₀ s (fun w ↦ -fo w) j e := by
  have hg : ghReadW P n₀ north x₀ ψ₀ s (fun w ↦ -fo w) = (-1 : ℝ) • ghReadW P n₀ north x₀ ψ₀ s fo := by
    funext v
    have hc : ∀ (a : EndForm k) (L : E7 →L[ℝ] W), (-a).compContinuousLinearMap L = -a.compContinuousLinearMap L := by
      intro a L; ext x; simp
    simp only [ghReadW, Pi.smul_apply, hc, smul_neg]
    exact (neg_one_smul ℝ _).symm
  rw [EndReadU, hg]
  refine ⟨(h.1.const_smul (-1 : ℝ) : ContDiffOn ℝ j (fun y ↦ (-1 : ℝ) • ghReadW P n₀ north x₀ ψ₀ s fo y) _), ?_⟩
  rw [holderENormOn_smul_of j 0 (Metric.ball 0 1) (-1) _ (fun i _ x _ ↦ by
    rw [show (-1 : ℝ) • ghReadW P n₀ north x₀ ψ₀ s fo = -ghReadW P n₀ north x₀ ψ₀ s fo from neg_one_smul ℝ (ghReadW P n₀ north x₀ ψ₀ s fo),
      iteratedFDeriv_neg_apply, neg_one_smul])]
  simpa using h.2

theorem scale_X6 (P : Params) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) :
    Scales.mt P * Scales.rc P = Real.pi / 40 * Scales.ε P ∧ Scales.mt P * P.LT = Real.pi / 5 * Scales.ε P ∧
      Scales.mt P * P.gs = Real.pi / 5 * Scales.ε P ^ 2 := by
  have hpi := Real.pi_pos
  have hLT := P.LT_pos
  have hε : Scales.ε P = 5 * Scales.mt P * P.LT / Real.pi := by
    unfold Scales.ε
    rw [hgs]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · unfold Scales.rc; rw [hε]; field_simp; ring
  · rw [hε]; field_simp
  · rw [hε, hgs]; field_simp

theorem one_le_log_X6 {e : ℝ} (h0 : 0 < e) (h1 : e ≤ 1 / 3) : 1 ≤ Real.log (1 / e) := by
  have h3 : (3 : ℝ) ≤ 1 / e := by rw [le_div_iff₀ h0]; linarith
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have : 1 < Real.log (1 / e) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith
  exact this.le

end X6
end Approx
end EinsteinSmallDiameter
