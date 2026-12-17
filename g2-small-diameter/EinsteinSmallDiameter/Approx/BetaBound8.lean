import EinsteinSmallDiameter.Approx.BetaBound3
import EinsteinSmallDiameter.Approx.BetaBound4
import EinsteinSmallDiameter.Approx.BetaBound7

/-!
# `bt_beta_bound`, part 8: the neighbourhood of validity of the explicit formula for `Rc`

`Rc_local`: near `z` (at positive distance from the planes of `σ`) either `Rc = 2m̃h̄^rκ + (blkMain + blkTail)∘X_{b₀}` on an open
neighbourhood `N` of `z`, with `X_{b₀}(w)` never a charge (case A), or `Rc = 2m̃h̄^rκ` on `N` (case B).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

theorem Rc_local (P : Params) (h23 : P.L2 = P.L3) (z : E6) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : ∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm z).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm z).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm z).y6 - c - (toE6.symm z).y2 * ((toE6.symm z).y5 - b) -
          (toE6.symm z).y3 * ((toE6.symm z).y4 - a))) ^ 2)) :
    (∃ (mn0 : ℤ × ℤ) (N : Set E6), IsOpen N ∧ z ∈ N ∧ ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 3 / 8 ∧
      ∀ w ∈ N, (1 / P.LT) • Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w) ∉ charges ∧ ∀ i j : Fin 6,
        Rc P i j w = 2 * Scales.mt P * hbarReg P (toE6.symm w) * (evp 1 3 i j - evp 2 4 i j) +
          (blkMain P i j (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)) +
            blkTail P i j (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)))) ∨
    (∃ N : Set E6, IsOpen N ∧ z ∈ N ∧ (∀ mn : ℤ × ℤ, 3 / 8 ≤ ‖baseUnit P (toE6.symm z) - latPt mn‖) ∧
      ∀ w ∈ N, ∀ i j : Fin 6,
        Rc P i j w = 2 * Scales.mt P * hbarReg P (toE6.symm w) * (evp 1 3 i j - evp 2 4 i j)) := by
  have hLT := P.LT_pos
  obtain ⟨hA, hB⟩ := gσ_eq_local P h23 z
  set x0 := baseUnit P (toE6.symm z) with hx0
  let N2 : Set E6 := {w | ‖baseUnit P (toE6.symm w) - x0‖ < 1 / 8}
  have hN2o : IsOpen N2 :=
    isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const
  have hzN2 : z ∈ N2 := by simp [N2, hx0]
  by_cases hAc : ∃ mn0 : ℤ × ℤ, ‖x0 - latPt mn0‖ < 3 / 8
  · left
    obtain ⟨mn0, hmn0⟩ := hAc
    obtain ⟨N1, hN1o, hzN1, hN1⟩ := hA mn0 hmn0
    have hdist : ∀ j : ℤ, 0 < ‖Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖ := by
      intro j
      have h := hz (2 * mn0.1) (2 * mn0.2) (2 * j) (by omega) (by omega) (by omega)
      have e := norm_Xarr_sub P (2 * mn0.1) (2 * mn0.2) (2 * j) (toE6.symm z)
      push_cast at e h
      rw [e]
      exact lt_of_lt_of_le hρ h
    set Vnc : Set E6 := {w | (1 / P.LT) • Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w) ∉ charges} with hVnc
    have hVo : IsOpen Vnc := by
      have hc : Continuous (fun w : E6 => (1 / P.LT) • Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)) :=
        (continuous_const_smul (1 / P.LT)).comp (contDiff_Xarr P _ _).continuous
      exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
    have hzV : z ∈ Vnc := notCharge_of_pos P _ hdist
    have hfarz : ∀ mn : ℤ × ℤ, mn ≠ mn0 → 3 / 8 ≤ ‖x0 - latPt mn‖ := by
      intro mn hne
      have := latPt_far mn0 mn hne x0
      linarith
    refine ⟨mn0, N1 ∩ N2 ∩ Vnc, (hN1o.inter hN2o).inter hVo, ⟨⟨hzN1, hzN2⟩, hzV⟩, hmn0, fun w hw => ⟨hw.2, fun i j => ?_⟩⟩
    have hev : gσ P =ᶠ[nhds (toE6 (toE6.symm w))] fun w' => Hb P (baseUnit P (toE6.symm w')) +
        Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w')) := by
      rw [Equiv.apply_symm_apply]
      exact Filter.eventually_of_mem (hN1o.mem_nhds hw.1.1) (fun w' hw' => hN1 w' hw')
    have hfar : ∀ mn : ℤ × ℤ, mn ≠ mn0 → CS.GTerm P mn (toE6.symm w) = 0 := fun mn hne =>
      GTerm_eq_zero_far P h23 mn z w (hfarz mn hne) hw.1.2
    have := Rc_caseA P mn0 (toE6.symm w) hev hfar hw.2 i j
    rwa [Equiv.apply_symm_apply] at this
  · right
    push_neg at hAc
    obtain ⟨N1, hN1o, hzN1, hN1⟩ := hB hAc
    refine ⟨N1 ∩ N2, hN1o.inter hN2o, ⟨hzN1, hzN2⟩, hAc, fun w hw i j => ?_⟩
    have hev : gσ P =ᶠ[nhds (toE6 (toE6.symm w))] fun w' => Hb P (baseUnit P (toE6.symm w')) := by
      rw [Equiv.apply_symm_apply]
      exact Filter.eventually_of_mem (hN1o.mem_nhds hw.1) (fun w' hw' => hN1 w' hw')
    have hfar : ∀ mn : ℤ × ℤ, CS.GTerm P mn (toE6.symm w) = 0 := fun mn =>
      GTerm_eq_zero_far P h23 mn z w (hAc mn) hw.2
    have := Rc_caseB P (toE6.symm w) hev hfar i j
    rwa [Equiv.apply_symm_apply] at this

end EinsteinSmallDiameter.Approx.BulkTorsion
