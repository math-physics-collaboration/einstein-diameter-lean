import EinsteinSmallDiameter.Approx.AtlasModelsTransHiAlg

/-! Helpers for D1–D3 (`AtlasModelsTransHiGroup`): the deck elements `L_c ∘ Q_k` on the base. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace TrhGroupAux

/-- Class of `Ix` in the order of `sgnV` (`1, g₃, g₂, g₁, g_σ, g_σg₃, g_σg₂, g_σg₁`). -/
def ixF : Ix → Fin 8
  | .i0 => 0 | .i1 => 3 | .i2 => 2 | .i3 => 1 | .i4 => 4 | .i5 => 7 | .i6 => 6 | .i7 => 5

theorem sgn_tab (k : Ix) (j : Fin 7) : GroupAux.sgn (sgnV (ixF k)) j =
    (match k with
    | .i0 => ![1,1,1,1,1,1,1] | .i1 => ![1,-1,-1,1,-1,1,-1] | .i2 => ![1,-1,1,-1,1,-1,-1] | .i3 => ![1,1,-1,-1,-1,-1,1]
    | .i4 => ![-1,1,1,1,-1,-1,-1] | .i5 => ![-1,-1,-1,1,1,-1,1] | .i6 => ![-1,-1,1,-1,-1,1,1] | .i7 => ![-1,1,-1,-1,1,1,-1]) j := by
  cases k <;> fin_cases j <;> simp [GroupAux.sgn, sgnV, signVecs, ixF]

theorem toE6_0 (y : H) : toE6 y 0 = y.y1 := rfl
theorem toE6_1 (y : H) : toE6 y 1 = y.y2 := rfl
theorem toE6_2 (y : H) : toE6 y 2 = y.y3 := rfl
theorem toE6_3 (y : H) : toE6 y 3 = y.y4 := rfl
theorem toE6_4 (y : H) : toE6 y 4 = y.y5 := rfl
theorem toE6_5 (y : H) : toE6 y 5 = y.y6 := rfl
theorem toE6_symm (z : E6) : toE6.symm z = ⟨z 0, z 1, z 2, z 3, z 4, z 5⟩ := rfl

/-- Part 1 of `TrhSign` for `L_c ∘ Q_k`, every class and every `c`. -/
theorem sign_cf (P : Params) (c : H) (k : Ix) (W u : E6) :
    toE6 ((L c * Q k) (toE6.symm (abxCFt P W u 1))) =
      abxCFt P (trhSgn6 (sgnV (ixF k)) W) (toE6 ((L c * Q k) (toE6.symm u))) 1 := by
  ext i
  have h2 := P.L2_pos.ne'
  cases k <;> fin_cases i <;>
    simp only [sgn_tab, trhSgn6, Q, sv, gA, abxCFt, Equiv.Perm.mul_apply, L_apply, toE6_0, toE6_1, toE6_2,
      toE6_3, toE6_4, toE6_5, toE6_symm] <;> simp [sv1, sv2, sv3] <;> ring

theorem LQ_mem_Pi_iff {c : H} (hc : c ∈ Gamma) (k : Ix) : (L c * Q k ∈ Pi) ↔ k.low = true := by
  constructor
  · intro h
    obtain ⟨γ', hγ', k', hk', e⟩ := Pi_subset_AsetPi h
    rw [LQ_eq_index e]; exact hk'
  · intro h; exact AsetPi_subset_Pi ⟨c, hc, k, h, rfl⟩

open Classical in
/-- `TrhSign` for `h = L_c ∘ Q_k`. -/
theorem trhSign_of_eq (P : Params) (h : Pihat) {c : H} (hc : c ∈ Gamma) (k : Ix) (he : h.1 = L c * Q k) :
    TrhSign P h (sgnV (ixF k)) := by
  refine ⟨fun W u => ?_, ?_⟩
  · rw [he]; exact sign_cf P c k W u
  · have : (wPihat h : ℤˣ) = if h.1 ∈ Pi then 1 else -1 := rfl
    rw [this, he]
    have := LQ_mem_Pi_iff hc k
    cases k <;> simp_all [Ix.low, sgn_tab]

theorem sgnR_eq (k : Fin 8) (i : Fin 7) : sgnR k i = GroupAux.sgn (sgnV k) i := rfl

theorem hY_b (y : H) : hY y (bIdx 0) = y.y2 ∧ hY y (bIdx 1) = y.y3 ∧ hY y (bIdx 2) = y.y4 ∧ hY y (bIdx 3) = y.y5 := by
  simp [hY, bIdx]

/-- Base action of `L_c ∘ Q_k` for `c = gam u v m n p r` (`γ = (m, p, n, r)`). -/
theorem base_action (u v m n p r : ℤ) (k : Ix) (y : H) (i : Fin 4) :
    hY ((L (gam u v m n p r) * Q k) y) (bIdx i) =
      sgnR (ixF k) (bIdx i) * hY y (bIdx i) + (2 * (![m, p, n, r] i : ℤ) + sK (ixF k) i) := by
  rw [sgnR_eq]
  cases k <;> fin_cases i <;> simp only [sgn_tab] <;>
    simp [hY, bIdx, Q, sv, gA, gam, sv1, sv2, sv3, sK, ixF] <;> ring

end TrhGroupAux
end Approx
end EinsteinSmallDiameter
