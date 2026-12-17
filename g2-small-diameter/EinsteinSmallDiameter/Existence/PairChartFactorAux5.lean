import EinsteinSmallDiameter.Existence.PairChartFactorAux4

/-!
# Pair factor, part 2: the pull-back `T_F` in coordinates and the naturality of the symbol

`pbTM F` is the matrix of `x ↦ (F^*x₁, F^*x₂)` in the coordinates `pcCoord`; `pb_symA_nat`:
`A_w(j) ∘ T_F = T_F ∘ A₀(c^j)` for `w = F^*φ₀`, `c^j_l = (F⁻¹)_{jl}`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

local notation "V8" => EuclideanSpace ℝ (Fin 8)

/-- `F_{ab} = (F e_b)_a`. -/
noncomputable def pbFm (F : E7 ≃L[ℝ] E7) (a b : Fin 7) : ℝ := E7.coord a (F (E7.e b))

/-- `(F⁻¹)_{ab}`. -/
noncomputable def pbFi (F : E7 ≃L[ℝ] E7) (a b : Fin 7) : ℝ := E7.coord a (F.symm (E7.e b))

/-- The matrix of `(v, f) ↦ (F^*v, F^*f)` in the coordinates `pcCoord`. -/
noncomputable def pbTM (F : E7 ≃L[ℝ] E7) (m n : Fin 8) : ℝ :=
  if hm : m.val < 7 then (if hn : n.val < 7 then pbFm F ⟨n.val, hn⟩ ⟨m.val, hm⟩ else 0)
  else (if n.val < 7 then 0 else 1)

noncomputable def pbT (F : E7 ≃L[ℝ] E7) : V8 →L[ℝ] V8 := pbMat (pbTM F)

theorem pb_alt1_lin (v : Alt 1) (z : E7) : v ![z] = ∑ b : Fin 7, E7.coord b z * v ![E7.e b] := by
  obtain ⟨L, rfl⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).surjective v
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]
  conv_lhs => rw [E7.eq_sum_e z]
  simp [map_sum, map_smul, mul_comm]

theorem pbTM_cc (F : E7 ≃L[ℝ] E7) (a b : Fin 7) :
    pbTM F (Fin.castSucc a) (Fin.castSucc b) = pbFm F b a := by simp [pbTM]
theorem pbTM_cl (F : E7 ≃L[ℝ] E7) (a : Fin 7) : pbTM F (Fin.castSucc a) (Fin.last 7) = 0 := by
  simp [pbTM]
theorem pbTM_lc (F : E7 ≃L[ℝ] E7) (b : Fin 7) : pbTM F (Fin.last 7) (Fin.castSucc b) = 0 := by
  simp [pbTM]
theorem pbTM_ll (F : E7 ≃L[ℝ] E7) : pbTM F (Fin.last 7) (Fin.last 7) = 1 := by simp [pbTM]

theorem pb_pc_pull (F : E7 ≃L[ℝ] E7) (y : Alt 1 × Alt 0) (m : Fin 8) :
    pcCoord (pullAlt (F : E7 →L[ℝ] E7) y.1, pullAlt (F : E7 →L[ℝ] E7) y.2) m =
      ∑ n, pbTM F m n * pcCoord y n := by
  rw [Fin.sum_univ_castSucc]
  have hc : ∀ b : Fin 7, pcCoord y (Fin.castSucc b) = y.1 ![E7.e b] := by
    intro b; rw [pcCoord_apply]; simp
  have hl : pcCoord y (Fin.last 7) = y.2 ![] := by rw [pcCoord_apply]; simp
  simp only [hc, hl]
  by_cases hm : m.val < 7
  · set m' : Fin 7 := ⟨m.val, hm⟩
    have hmm : m = Fin.castSucc m' := Fin.ext rfl
    rw [hmm]
    have h1 : pcCoord (pullAlt (F : E7 →L[ℝ] E7) y.1, pullAlt (F : E7 →L[ℝ] E7) y.2) (Fin.castSucc m') =
        y.1 ![F (E7.e m')] := by
      rw [pcCoord_apply]
      simp only [Fin.val_castSucc, m'.isLt, dif_pos, Fin.eta]
      rw [pullAlt_apply]
      congr 1
      funext i
      fin_cases i
      rfl
    rw [h1, pb_alt1_lin]
    simp only [pbTM_cc, pbTM_cl, zero_mul, add_zero, pbFm]
  · have hmm : m = Fin.last 7 := Fin.ext (by have := m.isLt; simp; omega)
    subst hmm
    have h1 : pcCoord (pullAlt (F : E7 →L[ℝ] E7) y.1, pullAlt (F : E7 →L[ℝ] E7) y.2) (Fin.last 7) =
        y.2 ![] := by
      rw [pcCoord_apply]
      simp only [Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
      rw [pullAlt_apply]
      congr 1
      funext i
      exact Fin.elim0 i
    rw [h1]
    simp only [pbTM_lc, pbTM_ll, zero_mul, Finset.sum_const_zero, zero_add, one_mul]

end Existence
end EinsteinSmallDiameter
