import EinsteinSmallDiameter.Approx.BetaBound5
import EinsteinSmallDiameter.Approx.BetaBound8

/-!
# `bt_beta_bound`, part 9: `RcBoundStmt` from the `σ`-bounds of the block

`GoodTailStmt` is the remaining analytic lemma: `blkTail` (`H^ch⋆_⊥dχ − dχ∧(𝖺+𝖻)`, supported where `dχ ≠ 0`, i.e. `ρ_X ≥ L₂/4`) is `σ`-good with bound
`C m̃ ε log(1/ε)`. `rcBound_of_tail : GoodTailStmt → RcBoundStmt`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

/-- **Lemma (tail of the block).** -/
def GoodTailStmt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
    ∀ (X : E3a) (σ : ℝ), σ = P.LT + rhoAx X → rhoAx X ≤ 3 * P.L2 / 4 →
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ i j : Fin 6,
    GoodAt (blkTail P i j) X (C * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)))) σ

theorem abs_kappa_le (i j : Fin 6) : |evp 1 3 i j - evp 2 4 i j| ≤ 2 := by
  have h1 := abs_evp_le 1 3 i j
  have h2 := abs_evp_le 2 4 i j
  calc |evp 1 3 i j - evp 2 4 i j| ≤ |evp 1 3 i j| + |evp 2 4 i j| := abs_sub _ _
    _ ≤ 2 := by linarith

theorem rcBound_of_tail (htail : GoodTailStmt) : RcBoundStmt := by
  obtain ⟨Cb, hCb0, hCb⟩ := cfb_base_dbound
  obtain ⟨Cm, hCm0, hCm⟩ := good_main
  obtain ⟨Ct, hCt0, hCt⟩ := htail
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨4 * Cb + 9 * (Cm / Real.log 2 + Ct), by positivity, fun P h23 hgs z l hl ρ hρ hρLb hz i j => ?_⟩
  have hLT := P.LT_pos
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hmt : 0 < Scales.mt P := mt_pos P
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  obtain ⟨hf1, -, -, -⟩ := eps_log_facts P h23 hgs
  have hlogε : 0 ≤ Real.log (1 / Scales.ε P) := by linarith
  have hρl : 0 ≤ ρ⁻¹ ^ l.length := by have := inv_pos.2 hρpos; positivity
  have hbase := hCb P h23 hgs z l (by omega) ρ hρpos hρLb
  have hbase_nn : 0 ≤ Cb * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by positivity
  rcases Rc_local P h23 z ρ hρpos hz with ⟨mn0, N, hNo, hzN, hx0, hN⟩ | ⟨N, hNo, hzN, -, hN⟩
  · -- case A
    set a : ℤ := 2 * mn0.1 with ha
    set b : ℤ := 2 * mn0.2 with hb
    set Xz := Xarr P a b (toE6.symm z) with hXz
    have hdist : ∀ j : ℤ, ρ ≤ ‖Xz - ((2 * j : ℝ) * P.LT) • ez‖ := by
      intro j
      have h := hz a b (2 * j) (by omega) (by omega) (by omega)
      have e := norm_Xarr_sub P a b (2 * j) (toE6.symm z)
      push_cast at e h
      rw [e]; exact h
    have hdist' : ∀ j : ℤ, P.LT / 64 ≤ ‖Xz - ((2 * j : ℝ) * P.LT) • ez‖ := fun j => hρ.trans (hdist j)
    have hrb : rhoAx Xz ≤ 3 * P.L2 / 4 := by
      have e : rhoAx Xz = 2 * P.L2 * ‖baseUnit P (toE6.symm z) - latPt mn0‖ := rhoB_eq P h23 mn0 (toE6.symm z)
      rw [e]
      have := P.L2_pos
      nlinarith
    have hρ0 : 0 ≤ rhoAx Xz := Real.sqrt_nonneg _
    have hσL : P.LT + rhoAx Xz ≤ P.L2 := by have := P.L2_ge; linarith
    have hρσ : ρ ≤ P.LT + rhoAx Xz := by
      obtain ⟨j, hj⟩ := dist_charge_le P.LT hLT Xz
      have := hdist j
      linarith
    have hσ0 : 0 < P.LT + rhoAx Xz := by positivity
    have hσρ : (P.LT + rhoAx Xz)⁻¹ ^ l.length ≤ ρ⁻¹ ^ l.length :=
      pow_le_pow_left₀ (inv_nonneg.2 hσ0.le) (inv_anti₀ hρpos hρσ) _
    have hM := hCm P Xz (P.LT + rhoAx Xz) rfl hσL hdist' i j
    have hT := hCt P h23 hgs Xz (P.LT + rhoAx Xz) rfl hrb hdist' i j
    obtain ⟨⟨UM, hUMo, hXUM, hUMs⟩, hMb⟩ := hM
    obtain ⟨⟨UT, hUTo, hXUT, hUTs⟩, hTb⟩ := hT
    have hBM : 0 ≤ Cm * (Scales.mt P * Scales.ε P) := by positivity
    have hBT : 0 ≤ Ct * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P))) := by positivity
    have hXc : Continuous (fun w : E6 => Xarr P a b (toE6.symm w)) := (contDiff_Xarr P a b).continuous
    obtain ⟨hNA, hNB⟩ : (∀ w ∈ N, _) ∧ True := ⟨hN, trivial⟩
    set V : Set E6 := N ∩ (fun w : E6 => Xarr P a b (toE6.symm w)) ⁻¹' UM ∩
      (fun w : E6 => Xarr P a b (toE6.symm w)) ⁻¹' UT with hV
    have hVo : IsOpen V := (hNo.inter (hUMo.preimage hXc)).inter (hUTo.preimage hXc)
    have hzV : z ∈ V := ⟨⟨hzN, hXUM⟩, hXUT⟩
    set c : ℝ := 2 * Scales.mt P * (evp 1 3 i j - evp 2 4 i j) with hc
    set f : E6 → ℝ := fun w => c * hbarReg P (toE6.symm w) +
      (blkMain P i j (Xarr P a b (toE6.symm w)) + blkTail P i j (Xarr P a b (toE6.symm w))) with hf
    have hRf : ∀ w ∈ N, Rc P i j w = f w := fun w hw => by
      rw [(hN w hw).2 i j]; simp only [hf, hc]; ring
    have hMs : ∀ w ∈ V, ContDiffAt ℝ ∞ (fun w : E6 => blkMain P i j (Xarr P a b (toE6.symm w))) w := fun w hw =>
      ContDiffAt.comp (g := blkMain P i j) (f := fun w : E6 => Xarr P a b (toE6.symm w)) w
        ((hUMs _ hw.1.2).contDiffAt (hUMo.mem_nhds hw.1.2)) (contDiff_Xarr P a b).contDiffAt
    have hTs : ∀ w ∈ V, ContDiffAt ℝ ∞ (fun w : E6 => blkTail P i j (Xarr P a b (toE6.symm w))) w := fun w hw =>
      ContDiffAt.comp (g := blkTail P i j) (f := fun w : E6 => Xarr P a b (toE6.symm w)) w
        ((hUTs _ hw.2).contDiffAt (hUTo.mem_nhds hw.2)) (contDiff_Xarr P a b).contDiffAt
    have hbs : ∀ w ∈ V, ContDiffAt ℝ ∞ (fun w : E6 => hbarReg P (toE6.symm w)) w :=
      fun w _ => (hbarReg_contDiff P).contDiffAt
    have hfs : ∀ w ∈ V, ContDiffAt ℝ ∞ f w := fun w hw =>
      (contDiffAt_const.mul (hbs w hw)).add ((hMs w hw).add (hTs w hw))
    refine ⟨V, hVo, hzV, fun w hw => ?_, ?_⟩
    · have hev : Rc P i j =ᶠ[nhds w] f :=
        Filter.eventually_of_mem (hNo.mem_nhds hw.1.1) (fun w' hw' => hRf w' hw')
      exact ContDiffAt.congr_of_eventuallyEq (hfs w hw) hev
    · have hcong := DIter_congr_open P hVo (Rc P i j) f (fun w hw => hRf w hw.1.1) l z hzV
      rw [hcong]
      have hsum := DIter_add P hVo (fun w => c * hbarReg P (toE6.symm w))
        (fun w => blkMain P i j (Xarr P a b (toE6.symm w)) + blkTail P i j (Xarr P a b (toE6.symm w)))
        (fun w hw => contDiffAt_const.mul (hbs w hw)) (fun w hw => (hMs w hw).add (hTs w hw)) l z hzV
      have hsum2 := DIter_add P hVo (fun w => blkMain P i j (Xarr P a b (toE6.symm w)))
        (fun w => blkTail P i j (Xarr P a b (toE6.symm w))) hMs hTs l z hzV
      have hsc := DIter_smul P hVo (fun w => hbarReg P (toE6.symm w)) c hbs l z hzV
      have e : (fun w => c * hbarReg P (toE6.symm w)) = fun w => c • hbarReg P (toE6.symm w) := by
        funext w; simp
      have e2 : f = fun w => (fun w => c * hbarReg P (toE6.symm w)) w +
          (fun w => blkMain P i j (Xarr P a b (toE6.symm w)) + blkTail P i j (Xarr P a b (toE6.symm w))) w := rfl
      rw [e2, hsum, hsum2, e, hsc, smul_eq_mul]
      have h1 : |DIter P l (fun w => blkMain P i j (Xarr P a b (toE6.symm w))) z| ≤
          9 * (Cm * (Scales.mt P * Scales.ε P)) * (P.LT + rhoAx Xz)⁻¹ ^ l.length :=
        arr_dbound_good P a b z (blkMain P i j) UM hUMo hXUM (fun c hc => (hUMs c hc).contDiffAt (hUMo.mem_nhds hc))
          _ hBM hrb hMb l hl
      have h2 : |DIter P l (fun w => blkTail P i j (Xarr P a b (toE6.symm w))) z| ≤
          9 * (Ct * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)))) * (P.LT + rhoAx Xz)⁻¹ ^ l.length :=
        arr_dbound_good P a b z (blkTail P i j) UT hUTo hXUT (fun c hc => (hUTs c hc).contDiffAt (hUTo.mem_nhds hc))
          _ hBT hrb hTb l hl
      have hk := abs_kappa_le i j
      have hcb : |c| ≤ 4 * Scales.mt P := by
        rw [hc, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
        nlinarith
      have hεlog : Scales.ε P ≤ Scales.ε P * Real.log (1 / Scales.ε P) / Real.log 2 := by
        rw [le_div_iff₀ hl2]
        exact mul_le_mul_of_nonneg_left hf1 hε.le
      have t1 : |c| * |DIter P l (fun w => hbarReg P (toE6.symm w)) z| ≤
          (4 * Scales.mt P) * (Cb * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length) :=
        mul_le_mul hcb hbase (abs_nonneg _) (by positivity)
      have t2 : 9 * (Cm * (Scales.mt P * Scales.ε P)) * (P.LT + rhoAx Xz)⁻¹ ^ l.length ≤
          9 * (Cm / Real.log 2) * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P))) * ρ⁻¹ ^ l.length := by
        have : Scales.mt P * Scales.ε P ≤ Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hεlog hmt.le
        calc 9 * (Cm * (Scales.mt P * Scales.ε P)) * (P.LT + rhoAx Xz)⁻¹ ^ l.length
            ≤ 9 * (Cm * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P) / Real.log 2))) * ρ⁻¹ ^ l.length := by
              apply mul_le_mul _ hσρ (by positivity) (by positivity)
              have := mul_le_mul_of_nonneg_left this hCm0
              linarith
          _ = _ := by field_simp
      have t3 : 9 * (Ct * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)))) * (P.LT + rhoAx Xz)⁻¹ ^ l.length ≤
          9 * Ct * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P))) * ρ⁻¹ ^ l.length := by
        have := mul_le_mul_of_nonneg_left hσρ (by positivity : 0 ≤ 9 * (Ct * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)))))
        linarith
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      refine (add_le_add t1 ((abs_add_le _ _).trans (add_le_add h1 h2))).trans ?_
      nlinarith [t2, t3]
  · -- case B
    refine ⟨N, hNo, hzN, fun w hw => ?_, ?_⟩
    · have hev : Rc P i j =ᶠ[nhds w] fun w' => (2 * Scales.mt P * (evp 1 3 i j - evp 2 4 i j)) *
          hbarReg P (toE6.symm w') :=
        Filter.eventually_of_mem (hNo.mem_nhds hw) (fun w' hw' => by rw [hN w' hw' i j]; ring)
      exact ContDiffAt.congr_of_eventuallyEq (contDiffAt_const.mul (hbarReg_contDiff P).contDiffAt) hev
    · have hcong := DIter_congr_open P hNo (Rc P i j) (fun w' => (2 * Scales.mt P * (evp 1 3 i j - evp 2 4 i j)) *
          hbarReg P (toE6.symm w')) (fun w' hw' => by rw [hN w' hw' i j]; ring) l z hzN
      have hsm : ∀ w ∈ N, ContDiffAt ℝ ∞ (fun w' => hbarReg P (toE6.symm w')) w :=
        fun w _ => (hbarReg_contDiff P).contDiffAt
      have hsc := DIter_smul P hNo (fun w' => hbarReg P (toE6.symm w'))
        (2 * Scales.mt P * (evp 1 3 i j - evp 2 4 i j)) hsm l z hzN
      have e : (fun w' => (2 * Scales.mt P * (evp 1 3 i j - evp 2 4 i j)) * hbarReg P (toE6.symm w')) =
          fun w' => (2 * Scales.mt P * (evp 1 3 i j - evp 2 4 i j)) • hbarReg P (toE6.symm w') := by
        funext w'; simp
      rw [hcong, e, hsc, smul_eq_mul, abs_mul]
      have hk := abs_kappa_le i j
      have hc : |2 * Scales.mt P * (evp 1 3 i j - evp 2 4 i j)| ≤ 4 * Scales.mt P := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
        nlinarith
      calc |2 * Scales.mt P * (evp 1 3 i j - evp 2 4 i j)| * |DIter P l (fun w => hbarReg P (toE6.symm w)) z|
          ≤ (4 * Scales.mt P) * (Cb * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length) :=
            mul_le_mul hc hbase (abs_nonneg _) (by positivity)
        _ ≤ (4 * Cb + 9 * (Cm / Real.log 2 + Ct)) * Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)) *
              ρ⁻¹ ^ l.length := by
            have : 0 ≤ Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by positivity
            have h9 : 0 ≤ 9 * (Cm / Real.log 2 + Ct) := by positivity
            nlinarith [mul_nonneg h9 this]

end EinsteinSmallDiameter.Approx.BulkTorsion
