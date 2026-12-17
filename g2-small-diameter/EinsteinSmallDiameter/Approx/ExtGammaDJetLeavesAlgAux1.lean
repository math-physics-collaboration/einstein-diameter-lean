import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux4

/-!
# DJ-4 helpers, part 1: `cfE (v0 p) = e_p`, the dual frame (`coframe_dual`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace AlgAux1

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX GaugeExtX.JFAux

theorem mt_def (P : Params) : Scales.mt P = P.LT / (2 * P.L2 * P.L3) := rfl

theorem cfE_v0 (P : Params) (ξ : NX) (p q : Fin 6) : cfE P ξ (v0 P ξ p) q = if q = p then 1 else 0 := by
  have hL2 := P.L2_pos.ne'
  have hL3 := P.L3_pos.ne'
  have hT := P.LT_pos.ne'
  fin_cases p <;> fin_cases q <;>
    simp [cfE, v0, mt_def]
  all_goals first | done | (field_simp; done) | (field_simp; ring) | ring

theorem cfE_smul (P : Params) (ξ : NX) (c : ℝ) (v : NX) (q : Fin 6) :
    cfE P ξ (c • v) q = c * cfE P ξ v q := by
  fin_cases q <;> simp [cfE] <;> ring

theorem v0_sum (P : Params) (ξ x : NX) : ∑ p : Fin 6, cfE P ξ x p • v0 P ξ p = x := by
  have hL2 := P.L2_pos.ne'
  have hL3 := P.L3_pos.ne'
  have hT := P.LT_pos.ne'
  refine Prod.ext ?_ ?_
  · ext j
    fin_cases j <;> simp [Fin.sum_univ_six, cfE, v0, mt_def] <;> field_simp <;> ring
  · ext j
    fin_cases j <;> simp [Fin.sum_univ_six, cfE, v0, mt_def] <;> field_simp <;> ring

theorem coframe_dual_aux (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) :
    (∀ a b : Fin 6, chartCoframe P Fm n₀ a ξ (vD P Fm ξ b) = if a = b then 1 else 0) ∧
      ∀ x : NX, ∑ c : Fin 6, chartCoframe P Fm n₀ c ξ x • vD P Fm ξ c = x := by
  constructor
  · intro a b
    rw [chartCoframe_apply, vD, cfE_smul, cfE_v0]
    by_cases h : a = b
    · subst h
      simp only [ite_true]
      have := BulkTorsion.psiSign_mul_self Fm a
      linear_combination this
    · have h' : BulkTorsion.psiPerm Fm a ≠ BulkTorsion.psiPerm Fm b := fun e => h (BulkTorsion.psiPerm_inj Fm e)
      simp [h, h']
  · intro x
    have h1 : ∀ c : Fin 6, chartCoframe P Fm n₀ c ξ x • vD P Fm ξ c =
        cfE P ξ x (BulkTorsion.psiPerm Fm c) • v0 P ξ (BulkTorsion.psiPerm Fm c) := by
      intro c
      rw [chartCoframe_apply, vD, smul_smul]
      have := BulkTorsion.psiSign_mul_self Fm c
      rw [show BulkTorsion.psiSign Fm c * cfE P ξ x (BulkTorsion.psiPerm Fm c) * BulkTorsion.psiSign Fm c =
        cfE P ξ x (BulkTorsion.psiPerm Fm c) by linear_combination (cfE P ξ x (BulkTorsion.psiPerm Fm c)) * this]
    simp only [h1]
    have hsum := Equiv.sum_comp (Equiv.ofBijective _ (BulkTorsion.psiPerm_bij Fm))
      (fun p : Fin 6 => cfE P ξ x p • v0 P ξ p)
    simp only [Equiv.ofBijective_apply] at hsum
    rw [hsum]
    exact v0_sum P ξ x

end AlgAux1
end DJet
end Approx
end EinsteinSmallDiameter
