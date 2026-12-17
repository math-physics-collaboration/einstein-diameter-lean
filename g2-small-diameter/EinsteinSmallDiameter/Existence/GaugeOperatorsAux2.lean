import EinsteinSmallDiameter.Existence.G2Projections
import EinsteinSmallDiameter.Existence.Operators

/-!
# `D_M ψ₀` on basis tuples (auxiliary for `GaugeOperators.lean`)

`derivAct_matMap_psi_e`: the coefficients of `D_Mψ₀`. (Kept in its own file: in a larger file the
kernel check of this lemma ran out of memory.)
-/

namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

/-- Updating the first slot of a 4-tuple. -/
theorem upd_a (x y z w v : E7) : Function.update (![x, y, z, w] : Fin 4 → E7) 0 v = ![v, y, z, w] := by
  funext i; fin_cases i <;> rfl
theorem upd_b (x y z w v : E7) : Function.update (![x, y, z, w] : Fin 4 → E7) 1 v = ![x, v, z, w] := by
  funext i; fin_cases i <;> rfl
theorem upd_c (x y z w v : E7) : Function.update (![x, y, z, w] : Fin 4 → E7) 2 v = ![x, y, v, w] := by
  funext i; fin_cases i <;> rfl
theorem upd_d (x y z w v : E7) : Function.update (![x, y, z, w] : Fin 4 → E7) 3 v = ![x, y, z, v] := by
  funext i; fin_cases i <;> rfl

theorem psi0_e1 (u : E7) (j k l : Fin 7) :
    psi0 ![u, e j, e k, e l] = ∑ m, (psiC m j k l : ℝ) * coord m u := by
  rw [psi0_apply]; simp
theorem psi0_e2 (u : E7) (i k l : Fin 7) :
    psi0 ![e i, u, e k, e l] = ∑ m, (psiC i m k l : ℝ) * coord m u := by
  rw [psi0_apply]; simp
theorem psi0_e3 (u : E7) (i j l : Fin 7) :
    psi0 ![e i, e j, u, e l] = ∑ m, (psiC i j m l : ℝ) * coord m u := by
  rw [psi0_apply]; simp
theorem psi0_e4 (u : E7) (i j k : Fin 7) :
    psi0 ![e i, e j, e k, u] = ∑ m, (psiC i j k m : ℝ) * coord m u := by
  rw [psi0_apply]; simp

theorem derivAct_matMap_psi_e (M : Fin 7 → Fin 7 → ℝ) (a b c d : Fin 7) :
    derivAct (matMap M) psi0 ![e a, e b, e c, e d] =
      ∑ m, (M m a * psiC m b c d + M m b * psiC a m c d + M m c * psiC a b m d +
        M m d * psiC a b c m) := by
  rw [derivAct_apply, Fin.sum_univ_four]
  have h0 : Function.update (![e a, e b, e c, e d] : Fin 4 → E7) 0
      (matMap M (![e a, e b, e c, e d] 0)) = ![matMap M (e a), e b, e c, e d] := upd_a _ _ _ _ _
  have h1 : Function.update (![e a, e b, e c, e d] : Fin 4 → E7) 1
      (matMap M (![e a, e b, e c, e d] 1)) = ![e a, matMap M (e b), e c, e d] := upd_b _ _ _ _ _
  have h2 : Function.update (![e a, e b, e c, e d] : Fin 4 → E7) 2
      (matMap M (![e a, e b, e c, e d] 2)) = ![e a, e b, matMap M (e c), e d] := upd_c _ _ _ _ _
  have h3 : Function.update (![e a, e b, e c, e d] : Fin 4 → E7) 3
      (matMap M (![e a, e b, e c, e d] 3)) = ![e a, e b, e c, matMap M (e d)] := upd_d _ _ _ _ _
  rw [h0, h1, h2, h3, psi0_e1, psi0_e2, psi0_e3, psi0_e4, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp only [coord_matMap_e]
  ring
end Existence
end EinsteinSmallDiameter
