import EinsteinSmallDiameter.Approx.ParBoundAux1

/-!
# The parallel gradients of `h_σ`: frame derivatives of `E_a h_σ`, `a ∈ {1,2,3}` (helper of `bt_par_bound`)

`par_sigma_dbound`: `|D_{l ++ [a]} h_σ| ≤ C m̃ ε ρ^{-|l|}` for `|l| ≤ 2`, `a ∈ {0,1,2}` (0-based frame index; `E_a h_σ` is differentiated
FIRST), on the set at distance `≥ ρ ≥ L_T/64` from all planes of `σ` (`ρ ≤ L_b`). The base part is killed by `E_{1,2,3}`, the array
part is `c_a χ ε ∂_z arrayPot/L_T` (no logarithm).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

theorem DIter_base_par (P : Params) (a : Fin 6) (ha : a.val < 3) :
    DIter P [a] (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) = fun _ => 0 := by
  funext w
  have hΛ0 : ContDiff ℝ ∞ (fun w : E6 => baseUnit P (toE6.symm w)) := contDiff_baseUnit P
  have hd1 : DifferentiableAt ℝ (fun w : E6 => baseUnit P (toE6.symm w)) w :=
    (hΛ0.differentiable (by simp)) w
  have hd2 : DifferentiableAt ℝ (Hb P) (baseUnit P (toE6.symm w)) :=
    ((Hb_contDiffAt P _).differentiableAt (by simp))
  show fderiv ℝ (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) w (Xf P a w) = 0
  have hc : (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) = Hb P ∘ (fun w : E6 => baseUnit P (toE6.symm w)) := rfl
  rw [hc, fderiv_comp w hd2 hd1, ContinuousLinearMap.comp_apply, fderiv_base_frame]
  have hw : wBase P a (baseUnit P (toE6.symm w)) = 0 := by
    fin_cases a <;> simp [wBase] at ha ⊢
  rw [hw, map_zero]

theorem par_sigma_dbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (z : E6) (l : List (Fin 6)), l.length ≤ 2 →
    ∀ a : Fin 6, a.val < 3 → ∀ ρ : ℝ, P.LT / 64 ≤ ρ → ρ ≤ Scales.Lb P →
    (∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm z).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm z).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm z).y6 - c - (toE6.symm z).y2 * ((toE6.symm z).y5 - b) -
          (toE6.symm z).y3 * ((toE6.symm z).y4 - a))) ^ 2)) →
    |DIter P (l ++ [a]) (gσ P) z| ≤ C * Scales.mt P * Scales.ε P * ρ⁻¹ ^ l.length := by
  obtain ⟨CG, hCG0, hCG⟩ := Ga_bound
  refine ⟨9 * CG, by positivity, fun P h23 hgs z l hl a ha ρ hρ hρLb hz => ?_⟩
  have hLT := P.LT_pos
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hmt : 0 < Scales.mt P := by unfold Scales.mt; have := P.L3_pos; have := P.L2_pos; positivity
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hnn : 0 ≤ Scales.mt P * Scales.ε P * ρ⁻¹ ^ l.length :=
    by positivity
  obtain ⟨hA, hB⟩ := gσ_eq_local P h23 z
  have hΛ0 : ContDiff ℝ ∞ (fun w : E6 => baseUnit P (toE6.symm w)) := contDiff_baseUnit P
  have hbaseF : ∀ w : E6, ContDiffAt ℝ ∞ (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) w := fun w =>
    ContDiffAt.comp (g := Hb P) (f := fun w : E6 => baseUnit P (toE6.symm w)) w (Hb_contDiffAt P _)
      hΛ0.contDiffAt
  have hbase0 : DIter P (l ++ [a]) (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) =
      fun _ => 0 := by
    rw [DIter_append, DIter_base_par P a ha, DIter_zero]
  by_cases hAc : ∃ mn0 : ℤ × ℤ, ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 3 / 8
  · obtain ⟨mn0, hmn0⟩ := hAc
    obtain ⟨N, hNo, hzN, hN⟩ := hA mn0 hmn0
    set a' : ℤ := 2 * mn0.1 with ha'
    set b' : ℤ := 2 * mn0.2 with hb'
    have hdist : ∀ j : ℤ, ρ ≤ ‖Xarr P a' b' (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖ := by
      intro j
      have h := hz a' b' (2 * j) (by omega) (by omega) (by omega)
      have e := norm_Xarr_sub P a' b' (2 * j) (toE6.symm z)
      push_cast at e
      rw [e]
      push_cast at h
      exact h
    have hrb : rhoAx (Xarr P a' b' (toE6.symm z)) ≤ 3 * P.L2 / 4 := by
      have e : rhoAx (Xarr P a' b' (toE6.symm z)) = 2 * P.L2 * ‖baseUnit P (toE6.symm z) - latPt mn0‖ := by
        have := rhoB_eq P h23 mn0 (toE6.symm z)
        exact this
      rw [e]
      have := P.L2_pos
      nlinarith
    have hVo : IsOpen {w : E6 | (1 / P.LT) • Xarr P a' b' (toE6.symm w) ∉ charges} := by
      have hc : Continuous (fun w : E6 => (1 / P.LT) • Xarr P a' b' (toE6.symm w)) :=
        (continuous_const_smul (1 / P.LT)).comp (contDiff_Xarr P a' b').continuous
      exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
    have hzV : z ∈ {w : E6 | (1 / P.LT) • Xarr P a' b' (toE6.symm w) ∉ charges} :=
      notCharge_of_dist P _ (fun j => hρ.trans (hdist j))
    have hU : IsOpen (N ∩ {w : E6 | (1 / P.LT) • Xarr P a' b' (toE6.symm w) ∉ charges}) := hNo.inter hVo
    have hzU : z ∈ N ∩ {w : E6 | (1 / P.LT) • Xarr P a' b' (toE6.symm w) ∉ charges} := ⟨hzN, hzV⟩
    have hT : ∀ w ∈ N ∩ {w : E6 | (1 / P.LT) • Xarr P a' b' (toE6.symm w) ∉ charges},
        ContDiffAt ℝ ∞ (fun w : E6 => Tarr P (Xarr P a' b' (toE6.symm w))) w := fun w hw =>
      ContDiffAt.comp (g := Tarr P) (f := fun w : E6 => Xarr P a' b' (toE6.symm w)) w
        (contDiffAt_Tarr P _ hw.2) (contDiff_Xarr P a' b').contDiffAt
    have h1 : DIter P (l ++ [a]) (gσ P) z = DIter P (l ++ [a]) (fun w : E6 => Hb P (baseUnit P (toE6.symm w)) +
        Tarr P (Xarr P a' b' (toE6.symm w))) z :=
      DIter_congr_open P hNo _ _ hN (l ++ [a]) z hzN
    have h2 := DIter_add P hU (fun w : E6 => Hb P (baseUnit P (toE6.symm w)))
      (fun w : E6 => Tarr P (Xarr P a' b' (toE6.symm w))) (fun w _ => hbaseF w) hT (l ++ [a]) z hzU
    rw [h1, h2]
    have hz0 : DIter P (l ++ [a]) (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) z = 0 := by
      rw [hbase0]
    rw [hz0, zero_add]
    -- the array part
    set X := Xarr P a' b' (toE6.symm z) with hX
    have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
    set σ := P.LT + rhoAx X with hσ
    have hσ0 : 0 < σ := by positivity
    have hσL : σ ≤ P.L2 := by have := P.L2_ge; linarith
    have hρσ : ρ ≤ σ := by
      obtain ⟨j, hj⟩ := dist_charge_le P.LT hLT X
      have := hdist j
      linarith
    have hL2' := P.L2_pos
    have hmtL : 2 * Scales.mt P * P.L2 = P.LT / P.L3 := by unfold Scales.mt; field_simp
    have hL3 : 4 * P.LT ≤ P.L3 := P.L3_ge
    have h2mt : 2 * Scales.mt P * P.L2 ≤ 1 := by
      rw [hmtL, div_le_one P.L3_pos]; linarith
    have h2mtσ : 2 * Scales.mt P ≤ σ⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hσ0, inv_eq_one_div, le_div_iff₀ (by positivity)]
      · nlinarith [mul_le_mul_of_nonneg_left hσL (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)]
    have hmtρ : 2 * Scales.mt P * rhoAx X ≤ 1 := by
      have : rhoAx X ≤ P.L2 := by linarith [P.L2_ge]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)]
    have hdist' : ∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖ := fun j => hρ.trans (hdist j)
    have hnc := notCharge_of_dist P X hdist'
    set V : Set Assembly.Potentials.E3 := {X | (1 / P.LT) • X ∉ charges} with hV
    have hVo' : IsOpen V := by
      have hc : Continuous (fun X : Assembly.Potentials.E3 => (1 / P.LT) • X) := continuous_const_smul _
      exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
    have hW : ∀ a, ContDiff ℝ ∞ (wArr P a) := fun a => by
      obtain ⟨L, c, hc, -⟩ := wArr_affine P a; rw [hc]; exact (L.contDiff).add contDiff_const
    have key : DIter P (l ++ [a]) ((Tarr P) ∘ fun w : E6 => Xarr P a' b' (toE6.symm w)) z =
        Dop (wArr P) (l ++ [a]) (Tarr P) X :=
      DIter_comp_intertwine P (wArr P) hW _ (contDiff_Xarr P a' b') (fun i z => fderiv_Xarr_frame P a' b' i z)
        hVo' (Tarr P) (fun c hc => contDiffAt_Tarr P c hc) (l ++ [a]) z (show Xarr P a' b' (toE6.symm z) ∈ V from hnc)
    have hGa : Dop (wArr P) [a] (Tarr P) = Ga P a := rfl
    have h0 : ∀ a, ‖wArr P a X‖ ≤ 1 := fun a => wArr_norm_le P a X hmtρ
    have h1' : ∀ a, ‖iteratedFDeriv ℝ 1 (wArr P a) X‖ ≤ 1 * σ⁻¹ := fun a => by
      obtain ⟨L, c, hc, hLn⟩ := wArr_affine P a
      rw [hc]
      exact ((aff_iter L c X).1.trans hLn).trans (by linarith)
    have h2' : ∀ a (k : ℕ), iteratedFDeriv ℝ (k + 2) (wArr P a) X = 0 := fun a k => by
      obtain ⟨L, c, hc, -⟩ := wArr_affine P a
      rw [hc]; exact (aff_iter L c X).2 k
    have hGc : ContDiffAt ℝ ∞ (Ga P a) X := by
      rw [← hGa]
      exact Dop_contDiffAt (U := V) (wArr P) hW (Tarr P) (fun c hc => contDiffAt_Tarr P c hc) [a] X (show X ∈ V from hnc)
    obtain ⟨hGb⟩ : Nonempty (∀ j ≤ 2, ‖iteratedFDeriv ℝ j (Ga P a) X‖ ≤
        CG * Scales.mt P * Scales.ε P * σ⁻¹ ^ j) := ⟨fun j hj => hCG P X hdist' hrb a ha j hj⟩
    set B : ℝ := CG * Scales.mt P * Scales.ε P with hB
    have hB0 : 0 ≤ B := by positivity
    have hdop := cfb_dop_bound (wArr P) X σ 1 hσ0 zero_le_one hW h0 h1' h2' l (Ga P a) 0 0 B
      hGc hB0 (by omega) (fun j hj => by
        have := hGb j (by omega)
        simpa [hB] using this) 0 le_rfl
    have hkey : DIter P (l ++ [a]) (fun w => Tarr P (Xarr P a' b' (toE6.symm w))) z = Dop (wArr P) l (Ga P a) X := by
      have e : (fun w => Tarr P (Xarr P a' b' (toE6.symm w))) = (Tarr P) ∘ fun w : E6 => Xarr P a' b' (toE6.symm w) := rfl
      rw [e, key, Dop_append, hGa]
    rw [hkey]
    simp only [norm_iteratedFDeriv_zero, mul_one, one_pow, zero_add, add_zero] at hdop
    rw [← Real.norm_eq_abs]
    refine hdop.trans ?_
    have hσρ : σ⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρpos hρσ
    set m := l.length with hm
    have hm3 : (3 : ℝ) ^ m ≤ 9 := by
      calc (3 : ℝ) ^ m ≤ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) hl
        _ = 9 := by norm_num
    have hρp : 0 ≤ ρ⁻¹ ^ m := pow_nonneg (inv_nonneg.2 hρpos.le) m
    calc (3 : ℝ) ^ m * B * σ⁻¹ ^ m ≤ 9 * B * ρ⁻¹ ^ m := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hm3 hB0)
            (pow_le_pow_left₀ (inv_nonneg.2 hσ0.le) hσρ m) (pow_nonneg (inv_nonneg.2 hσ0.le) m) (by positivity)
      _ = 9 * CG * Scales.mt P * Scales.ε P * ρ⁻¹ ^ m := by rw [hB]; ring
  · push_neg at hAc
    obtain ⟨N, hNo, hzN, hN⟩ := hB hAc
    have h1 : DIter P (l ++ [a]) (gσ P) z =
        DIter P (l ++ [a]) (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) z :=
      DIter_congr_open P hNo _ _ hN (l ++ [a]) z hzN
    rw [h1, hbase0]
    simp only [abs_zero]
    positivity

end EinsteinSmallDiameter.Approx.BulkTorsion
