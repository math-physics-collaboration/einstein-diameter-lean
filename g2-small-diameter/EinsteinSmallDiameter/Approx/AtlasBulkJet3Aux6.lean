import EinsteinSmallDiameter.Approx.AtlasBulkJet3Aux5
import EinsteinSmallDiameter.Approx.ChartNormBounds

/-!
# `bt_beta_bound3`, `cn_hF_dbound4`: order-extended curvature bounds (copies of `BetaBound7/9`, `ChartNormBounds`)
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.Jet3
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CE Assembly.Potentials
open EinsteinSmallDiameter.Approx.BulkTorsion

/-- Order-3 version of `RcBoundStmt`. -/
def RcBoundStmt3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
    ∀ (z : E6) (l : List (Fin 6)), l.length ≤ 3 → ∀ ρ : ℝ, P.LT / 64 ≤ ρ → ρ ≤ Scales.Lb P →
    (∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm z).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm z).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm z).y6 - c - (toE6.symm z).y2 * ((toE6.symm z).y5 - b) -
          (toE6.symm z).y3 * ((toE6.symm z).y4 - a))) ^ 2)) →
    ∀ i j : Fin 6, ∃ V : Set E6, IsOpen V ∧ z ∈ V ∧ (∀ c ∈ V, ContDiffAt ℝ ∞ (Rc P i j) c) ∧
      |DIter P l (Rc P i j) z| ≤ C * Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length


/-- Order-3 version of `BetaBoundStmt`. -/
def BetaBoundStmt3 (Is : ℕ → ConstructionInput) : Prop :=
    ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ∀ l : List (Fin 6), l.length ≤ 3 →
        ‖efdIter (Is N).P l (betaStd (Is N)) y‖ ≤
          C * Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) *
            (varrho (Is N).P y)⁻¹ ^ l.length

theorem rcBound_of_tail3 (htail : GoodTailStmt3) : RcBoundStmt3 := by
  obtain ⟨Cb, hCb0, hCb⟩ := cfb_base_dbound_j3
  obtain ⟨Cm, hCm0, hCm⟩ := good_main3
  obtain ⟨Ct, hCt0, hCt⟩ := htail
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨4 * Cb + 64 * (Cm / Real.log 2 + Ct), by positivity, fun P h23 hgs z l hl ρ hρ hρLb hz i j => ?_⟩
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
          64 * (Cm * (Scales.mt P * Scales.ε P)) * (P.LT + rhoAx Xz)⁻¹ ^ l.length :=
        arr_dbound_good3 P a b z (blkMain P i j) UM hUMo hXUM (fun c hc => (hUMs c hc).contDiffAt (hUMo.mem_nhds hc))
          _ hBM hrb hMb l hl
      have h2 : |DIter P l (fun w => blkTail P i j (Xarr P a b (toE6.symm w))) z| ≤
          64 * (Ct * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)))) * (P.LT + rhoAx Xz)⁻¹ ^ l.length :=
        arr_dbound_good3 P a b z (blkTail P i j) UT hUTo hXUT (fun c hc => (hUTs c hc).contDiffAt (hUTo.mem_nhds hc))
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
      have t2 : 64 * (Cm * (Scales.mt P * Scales.ε P)) * (P.LT + rhoAx Xz)⁻¹ ^ l.length ≤
          64 * (Cm / Real.log 2) * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P))) * ρ⁻¹ ^ l.length := by
        have : Scales.mt P * Scales.ε P ≤ Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hεlog hmt.le
        calc 64 * (Cm * (Scales.mt P * Scales.ε P)) * (P.LT + rhoAx Xz)⁻¹ ^ l.length
            ≤ 64 * (Cm * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P) / Real.log 2))) * ρ⁻¹ ^ l.length := by
              apply mul_le_mul _ hσρ (by positivity) (by positivity)
              have := mul_le_mul_of_nonneg_left this hCm0
              linarith
          _ = _ := by field_simp
      have t3 : 64 * (Ct * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)))) * (P.LT + rhoAx Xz)⁻¹ ^ l.length ≤
          64 * Ct * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P))) * ρ⁻¹ ^ l.length := by
        have := mul_le_mul_of_nonneg_left hσρ (by positivity : 0 ≤ 64 * (Ct * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)))))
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
        _ ≤ (4 * Cb + 64 * (Cm / Real.log 2 + Ct)) * Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)) *
              ρ⁻¹ ^ l.length := by
            have : 0 ≤ Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by positivity
            have h9 : 0 ≤ 64 * (Cm / Real.log 2 + Ct) := by positivity
            nlinarith [mul_nonneg h9 this]


/-- **`BetaBoundStmt` from the frame derivatives of `Rc`.** -/
theorem bt_beta_of_Rc3 (hR : RcBoundStmt3) {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) : BetaBoundStmt3 Is := by
  obtain ⟨CR, hCR0, hCR⟩ := hR
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpi := Real.pi_pos
  set K : ℝ := ∑ a : Fin 7, ∑ b : Fin 7, ‖e2s a b‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => norm_nonneg _))
  have heK : ∀ a b : Fin 7, ‖e2s a b‖ ≤ K := fun a b =>
    (Finset.single_le_sum (f := fun b : Fin 7 => ‖e2s a b‖) (fun b _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a : Fin 7 => ∑ b : Fin 7, ‖e2s a b‖)
        (fun a _ => Finset.sum_nonneg (fun b _ => norm_nonneg _)) (Finset.mem_univ a))
  set Cb : ℝ := 4 * CR + 2 * Real.pi / Real.log 2 with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  refine ⟨36 * K * Cb, 0, fun N _ y hy l hl => ?_⟩
  set I := Is N with hIdef
  set P := I.P with hP
  have h23 : P.L2 = P.L3 := hI.L2_eq_L3 N
  have hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi := hI.gs_eq N
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  obtain ⟨hf1, -, -, -⟩ := eps_log_facts P h23 hgs
  have hv : P.LT / 64 ≤ varrho P y := by
    unfold varrho
    refine le_min hy ?_
    have := lb_ge_LT P
    linarith
  have hρpos : 0 < varrho P y := lt_of_lt_of_le (by positivity) hv
  have hρLb : varrho P y ≤ Scales.Lb P := min_le_right _ _
  have hrmin : 0 < rmin P.L2 P.L3 P.LT y := lt_of_lt_of_le (by positivity) hy
  have hplF : ∀ F : Fam, ∀ p : PlaneIdx, p.F = F → varrho P y ≤ rPlane P.L2 P.L3 P.LT p y := fun F p _ =>
    (min_le_left _ _).trans (rmin_le_rPlane _ _ _ p y)
  obtain ⟨a', b', ha', hb', hcomp⟩ := betaAt_comp I (hF N) h23
  set ρ := varrho P y with hρ
  set Bd : ℝ := Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length with hBd
  have hlogε : 0 ≤ Real.log (1 / Scales.ε P) := by linarith
  have hBd0 : 0 ≤ Bd := by
    have := inv_pos.2 hρpos
    positivity
  -- the component bound
  have hcomp_bd : ∀ a b : Fin 6, |DIter P l (bcf I a b) (toE6 y)| ≤ Cb * Bd := by
    intro a b
    have hch := fun F : Fin 4 => hCR P h23 hgs (psiE (famOf F) (toE6 y)) (l.map (psiPerm (famOf F)))
      (by simpa using hl) ρ hv hρLb (hz_transport P (famOf F) y ρ (hplF (famOf F)))
      (psiPerm (famOf F) a) (psiPerm (famOf F) b)
    choose V hVo hzV hVs hVb using hch
    set U : Set E6 := {w | 0 < rmin P.L2 P.L3 P.LT (toE6.symm w)} ∩ ⋂ F : Fin 4, psiE (famOf F) ⁻¹' V F with hU
    have hUo : IsOpen U := (isOpen_rminPos P).inter
      (isOpen_iInter_of_finite fun F => (hVo F).preimage (contDiff_psiE (famOf F)).continuous)
    have hzU : toE6 y ∈ U := by
      refine ⟨by simpa using hrmin, ?_⟩
      simp only [Set.mem_iInter]
      exact fun F => hzV F
    set ωc : ℝ := 2 * ((2 * Real.pi * P.gs * a') * (P.L2⁻¹ * P.L2⁻¹ * evp 1 3 a b) +
          (2 * Real.pi * P.gs * b') * (P.L3⁻¹ * P.L3⁻¹ * evp 2 4 a b)) with hωc
    have heq : ∀ w ∈ U, bcf I a b w =
        (∑ F : Fin 4, (psiSign (famOf F) a * psiSign (famOf F) b) •
          Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b) (psiE (famOf F) w)) + (-ωc) := by
      intro w hw
      have hw0 : 0 < rmin P.L2 P.L3 P.LT (toE6.symm w) := hw.1
      have := hcomp (toE6.symm w) hw0 a b
      have e : bcf I a b w = betaAt I (toE6.symm w) ![frameVec P (toE6.symm w) a, frameVec P (toE6.symm w) b] := rfl
      rw [e, this]
      simp only [Equiv.apply_symm_apply, smul_eq_mul]
      ring
    have hsm : ∀ F : Fin 4, ∀ w ∈ U, ContDiffAt ℝ ∞ (fun w => (psiSign (famOf F) a * psiSign (famOf F) b) •
        Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b) (psiE (famOf F) w)) w := by
      intro F w hw
      have hwV : psiE (famOf F) w ∈ V F := by
        have := hw.2; simp only [Set.mem_iInter] at this; exact this F
      exact (ContDiffAt.comp (g := Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b)) (f := psiE (famOf F)) w (hVs F _ hwV) (contDiff_psiE (famOf F)).contDiffAt).const_smul _
    have h1 : DIter P l (bcf I a b) (toE6 y) = DIter P l (fun w => (∑ F : Fin 4, (psiSign (famOf F) a *
        psiSign (famOf F) b) • Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b) (psiE (famOf F) w)) + (-ωc))
        (toE6 y) := DIter_congr_open P hUo _ _ heq l (toE6 y) hzU
    rw [h1, DIter_add P hUo _ (fun _ => -ωc) (fun w hw => ContDiffAt.sum fun F _ => hsm F w hw)
      (fun w _ => contDiffAt_const) l (toE6 y) hzU,
      DIter_sum P hUo Finset.univ _ hsm l (toE6 y) hzU]
    have hterm : ∀ F : Fin 4, |DIter P l (fun w => (psiSign (famOf F) a * psiSign (famOf F) b) •
        Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b) (psiE (famOf F) w)) (toE6 y)| ≤
        CR * Bd := by
      intro F
      rw [DIter_smul P hUo (fun w => Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b) (psiE (famOf F) w))
        (psiSign (famOf F) a * psiSign (famOf F) b) (fun w hw => by
          have hwV : psiE (famOf F) w ∈ V F := by
            have := hw.2; simp only [Set.mem_iInter] at this; exact this F
          exact ContDiffAt.comp (g := Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b)) (f := psiE (famOf F)) w (hVs F _ hwV) (contDiff_psiE (famOf F)).contDiffAt) l (toE6 y) hzU]
      rw [smul_eq_mul, abs_mul, abs_mul, abs_psiSign, abs_psiSign, one_mul, one_mul]
      have := family_term_bound P (famOf F) (toE6 y)
        (Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b)) (V F) (hVo F) (hzV F) (hVs F) l _ (hVb F)
      refine this.trans (le_of_eq ?_)
      rw [hBd, List.length_map]; ring
    refine (abs_add_le _ _).trans ?_
    have hsum : |∑ F : Fin 4, DIter P l (fun w => (psiSign (famOf F) a * psiSign (famOf F) b) •
        Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b) (psiE (famOf F) w)) (toE6 y)| ≤ 4 * (CR * Bd) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (fun F _ => hterm F)).trans ?_
      simp
    have hconst := DIter_const_abs P (-ωc) l (toE6 y)
    have hω := omega_const_bound P h23 a' b' ha' hb' a b
    have hεlog : Scales.ε P ≤ Scales.ε P * Real.log (1 / Scales.ε P) / Real.log 2 := by
      rw [le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hf1 hε.le
    have hCbB : Cb * Bd = 4 * (CR * Bd) + 2 * Real.pi / Real.log 2 * Bd := by rw [hCb]; ring
    by_cases hl0 : l = []
    · have hconst' : |DIter P l (fun _ : E6 => -ωc) (toE6 y)| ≤ |ωc| := by
        have := hconst; rw [if_pos hl0, abs_neg] at this; exact this
      have hconst := hconst'
      have hBd1 : Bd = Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)) := by simp [hBd, hl0]
      have h2 : |ωc| ≤ 2 * Real.pi / Real.log 2 * Bd := by
        refine hω.trans ?_
        rw [hBd1]
        calc 2 * Real.pi * (Scales.mt P * Scales.ε P)
            ≤ 2 * Real.pi * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P) / Real.log 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left hεlog hmt.le
          _ = _ := by field_simp
      linarith [hsum, hconst, h2, hCbB]
    · simp only [hl0, if_false] at hconst
      linarith [hsum, hconst, mul_nonneg hCR0 hBd0, mul_nonneg (by positivity : 0 ≤ 2 * Real.pi / Real.log 2) hBd0, hCbB]
  -- sum over the components
  rw [efdIter_beta I (hF N) h23 l y hrmin]
  refine (norm_sum_le _ _).trans ?_
  have hrow : ∀ a ∈ (Finset.univ : Finset (Fin 6)),
      ‖∑ b : Fin 6, clmB2c a b (DIter P l (bcf I a b) (toE6 y))‖ ≤ 6 * (K * (Cb * Bd)) := by
    intro a _
    refine (norm_sum_le _ _).trans ?_
    have : ∀ b ∈ (Finset.univ : Finset (Fin 6)), ‖clmB2c a b (DIter P l (bcf I a b) (toE6 y))‖ ≤ K * (Cb * Bd) :=
      fun b _ => (clmB2c_norm a b K heK _).trans (mul_le_mul_of_nonneg_left (hcomp_bd a b) hK0)
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    simp
  refine (Finset.sum_le_card_nsmul _ _ _ hrow).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have : Bd = Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := rfl
  rw [this]
  nlinarith


/-- **`bt_beta_bound` for `|l| ≤ 3`** (the order-3 extension of `BulkTorsion.bt_beta_bound`). -/
theorem bt_beta_bound3 {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ∀ l : List (Fin 6), l.length ≤ 3 →
        ‖efdIter (Is N).P l (betaStd (Is N)) y‖ ≤
          C * Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) *
            (varrho (Is N).P y)⁻¹ ^ l.length :=
  bt_beta_of_Rc3 (rcBound_of_tail3 goodTail3) hI hF

/-- **`cn_hF_dbound` for `|l| ≤ 4`** (copy of `ChartNorm.cn_hF_dbound`, via `cfb_hF_dbound_j3`). -/
theorem cn_hF_dbound4 {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (F : Fin 4) (y : H)
    (l : List (Fin 6)), l.length ≤ 4 → (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
    |efdIter (Is N).P l (hFi (Is N).P F) y| ≤
      C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * (varrho (Is N).P y)⁻¹ ^ l.length := by
  obtain ⟨C, hC0, hC⟩ := cfb_hF_dbound_j3
  refine ⟨C, hC0, fun N F y l hl hy => ?_⟩
  refine hC (Is N).P (hI.L2_eq_L3 N) (hI.gs_eq N) (famOf F) y l hl (varrho (Is N).P y)
    (ChartNorm.cn_varrho_ge _ y hy) (min_le_right _ _) (fun p _ => ?_)
  exact (min_le_left _ _).trans (rmin_le_rPlane _ _ _ p y)

end EinsteinSmallDiameter.Approx.Jet3
