import EinsteinSmallDiameter.Approx.BulkTorsionSmooth
import EinsteinSmallDiameter.Approx.ShellSplitAux3

/-!
# `ACoreSmoothAux`: smoothness of `h_F`, `c_F` off the planes

`hF_smooth_of_rPlane` (`h_F` is smooth at a point on no plane of the family `F`, axes allowed), `rPlane_base_pos`
(the base plane of `F` meets no plane of another family; `tubes_disjoint`), `cF_base_smooth` (`n ↦ c_F(Φ_F(n,0))` is smooth
on all of `ℝ³`). Used by `bt_hF_smooth`, `ShellSplit.aCore_smooth`, `AtlasPartsAux6.apa6_aCore_smooth`; this file imports
neither `ShellSplit`, `BulkTorsion` nor `AtlasParts`.
-/

open scoped ContDiff Manifold Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Nil Assembly.Potentials Curv Curv.CS Curv.CD

/-- `h_{F'}` is smooth at `y` as soon as `y` is on no plane of the family `F'`. -/
theorem hF_smooth_of_rPlane (P : Params) (h23 : P.L2 = P.L3) (F' : Fam) (y : H)
    (hy : ∀ (a b c : ℤ) (hp : Fam.F0.par a b c), 0 < rPlane P.L2 P.L3 P.LT ⟨F', a, b, c, hp⟩ y) :
    ContDiffAt ℝ ∞ (hF P F' ∘ toE6.symm) (toE6 y) := by
  have hfun : (hF P F' ∘ toE6.symm) = (fun w : E6 => hσ P (toE6.symm w)) ∘ psiE F' := by
    funext w
    simp [hF, psiE]
  rw [hfun]
  have hpsi : psiE F' (toE6 y) = toE6 ((Phi F')⁻¹ y) := by simp [psiE]
  have hz : ∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      0 < Real.sqrt ((P.L2 * (toE6.symm (psiE F' (toE6 y))).y4 - P.L2 * a) ^ 2 +
        (P.L3 * (toE6.symm (psiE F' (toE6 y))).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm (psiE F' (toE6 y))).y6 - c - (toE6.symm (psiE F' (toE6 y))).y2 *
          ((toE6.symm (psiE F' (toE6 y))).y5 - b) -
          (toE6.symm (psiE F' (toE6 y))).y3 * ((toE6.symm (psiE F' (toE6 y))).y4 - a))) ^ 2) := by
    intro a b c ha hb hc
    have hp : Fam.F0.par a b c := ⟨ha, hb, hc⟩
    have := hy a b c hp
    unfold rPlane at this
    rw [Xpl_fst, Xpl_snd, Xpl_thd] at this
    rw [hpsi, Equiv.symm_apply_apply]
    exact this
  exact (bt_hσ_smooth_planeFree P h23 _ hz).comp (toE6 y)
    (((contDiff_psiE F').of_le (by simp)).contDiffAt)

/-- The base plane of `F` meets no plane of another family. -/
theorem rPlane_base_pos (P : Params) (F F' : Fam) (hne : F' ≠ F) (n : Construction.E3)
    (a b c : ℤ) (hp : Fam.F0.par a b c) :
    0 < rPlane P.L2 P.L3 P.LT ⟨F', a, b, c, hp⟩ (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩) := by
  refine lt_of_le_of_ne (rPlane_nonneg _ _ _ _ _) (fun h0 => ?_)
  have hq : rPlane P.L2 P.L3 P.LT ⟨F, 0, 0, 0, by simp [Fam.par]⟩ (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩) = 0 :=
    (rPlane_eq_zero_iff P.L2_pos P.L3_pos P.LT_pos _ _).2 ⟨_, ⟨rfl, rfl, rfl⟩, rfl⟩
  have hLT := P.LT_pos
  refine tubes_disjoint P.LT_pos P.L2_ge P.L3_ge (p := ⟨F', a, b, c, hp⟩) (q := ⟨F, 0, 0, 0, by simp [Fam.par]⟩)
    (fun h => hne (congrArg PlaneIdx.F h)) (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩) ?_ ?_
  · rw [← h0]; linarith
  · rw [hq]; linarith

/-- `n ↦ c_F(Φ_F(n,0))` is smooth on all of `ℝ³` (the base plane of `F` avoids the other planes). -/
theorem cF_base_smooth (P : Params) (h23 : P.L2 = P.L3) (F : Fam) :
    ContDiff ℝ ∞ (fun n : Construction.E3 => cF P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩)) := by
  rw [contDiff_iff_contDiffAt]
  intro n
  unfold cF
  refine contDiffAt_const.add (ContDiffAt.sum fun F' hF' => ?_)
  have hne : F' ≠ F := (Finset.mem_erase.1 hF').1
  have h1 := hF_smooth_of_rPlane P h23 F' (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩)
    (fun a b c hp => rPlane_base_pos P F F' hne n a b c hp)
  have hg0 : ContDiff ℝ ∞ (fun n' : Construction.E3 => toE6 (Phi F ⟨n' 0, n' 1, n' 2, 0, 0, 0⟩)) := by
    have := (ShellS3.contDiff_phiE F).comp ShellS3.contDiff_embE3
    convert this using 1
    funext n'
    simp
  have h2 := ContDiffAt.comp (g := hF P F' ∘ toE6.symm) n (by simpa using h1) hg0.contDiffAt
  convert h2 using 1
  funext n'
  simp

end BulkTorsion
end Approx
end EinsteinSmallDiameter
