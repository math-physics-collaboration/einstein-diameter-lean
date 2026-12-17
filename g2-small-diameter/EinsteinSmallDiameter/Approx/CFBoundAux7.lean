import EinsteinSmallDiameter.Approx.CFBoundAux6
import EinsteinSmallDiameter.Approx.CFBoundAux2

/-!
# Frame derivatives of the potentials `h_σ`, `h_F` (helper of `CFBound.lean`)

`gσ P` is `h_σ` in the chart `toE6`. `gσ_eq_local`: near any point `h_σ` is `h̄^r∘x` plus at most one array term (`hσ_eq_reg_all`, local
finiteness). `cfb_sigma_dbound`: `|E_l h_σ| ≤ C ε log(1/ε) ρ^{-|l|}` for `|l| ≤ 3`, `L_T/64 ≤ ρ ≤ L_b`, `ρ ≤` the distance to all planes of `σ`.
`cfb_hF_dbound`: the same for `h_F = h_σ∘Φ_F⁻¹` (transport `DIter_psi`), `hF_openSmooth`: smoothness of `h_F` near such points.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

theorem DIter_congr_open (P : Params) {U : Set E6} (hU : IsOpen U) (f g : E6 → ℝ)
    (h : ∀ w ∈ U, f w = g w) : ∀ (l : List (Fin 6)), ∀ z ∈ U, DIter P l f z = DIter P l g z := by
  intro l
  induction l with
  | nil => intro z hz; exact h z hz
  | cons a l ih =>
    intro z hz
    have hev : DIter P l f =ᶠ[nhds z] DIter P l g :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => ih w hw)
    show fderiv ℝ (DIter P l f) z (Xf P a z) = fderiv ℝ (DIter P l g) z (Xf P a z)
    rw [hev.fderiv_eq]

/-- `h_σ` in the chart. -/
noncomputable def gσ (P : Params) (w : E6) : ℝ := hσ P (toE6.symm w)

theorem gσ_eq_local (P : Params) (h23 : P.L2 = P.L3) (z : E6) :
    (∀ mn0 : ℤ × ℤ, ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 3 / 8 →
      ∃ N : Set E6, IsOpen N ∧ z ∈ N ∧ ∀ w ∈ N,
        gσ P w = Hb P (baseUnit P (toE6.symm w)) + Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w))) ∧
    ((∀ mn : ℤ × ℤ, 3 / 8 ≤ ‖baseUnit P (toE6.symm z) - latPt mn‖) →
      ∃ N : Set E6, IsOpen N ∧ z ∈ N ∧ ∀ w ∈ N, gσ P w = Hb P (baseUnit P (toE6.symm w))) := by
  set x0 := baseUnit P (toE6.symm z) with hx0
  let N : Set E6 := {w | ‖baseUnit P (toE6.symm w) - x0‖ < 1 / 8}
  have hNo : IsOpen N :=
    isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const
  have hzN : z ∈ N := by simp [N, hx0]
  have hc : ∀ (w : E6) (mn : ℤ × ℤ), w ∈ N → 3 / 8 ≤ ‖x0 - latPt mn‖ →
      chiB P mn (toE6.symm w) = 0 := by
    intro w mn hw hmn
    rw [chiB_eq P h23]
    apply cutoff_of_ge
    have h1 : ‖baseUnit P (toE6.symm w) - x0‖ < 1 / 8 := hw
    have := norm_sub_norm_le (x0 - latPt mn) (x0 - baseUnit P (toE6.symm w))
    rw [show x0 - latPt mn - (x0 - baseUnit P (toE6.symm w)) = baseUnit P (toE6.symm w) - latPt mn by abel,
      norm_sub_rev x0 (baseUnit P (toE6.symm w))] at this
    linarith
  have hsum : ∀ w : E6, hσ P (toE6.symm w) = Hb P (baseUnit P (toE6.symm w)) +
      ∑' mn : ℤ × ℤ, Tarr P (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) := fun w => by
    rw [hσ_eq_reg_all P h23]
    rfl
  refine ⟨fun mn0 hmn0 => ⟨N, hNo, hzN, fun w hw => ?_⟩, fun hB => ⟨N, hNo, hzN, fun w hw => ?_⟩⟩
  · show hσ P (toE6.symm w) = _
    rw [hsum w, tsum_eq_single mn0]
    intro mn hne
    have h1 : 3 / 8 ≤ ‖x0 - latPt mn‖ := by
      have := latPt_far mn0 mn hne x0
      linarith
    have := hc w mn hw h1
    unfold Tarr
    have e : cutoff (rhoAx (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) / (P.L2 / 4)) = 0 := this
    rw [e, zero_mul]
  · show hσ P (toE6.symm w) = _
    have hz : ∀ mn : ℤ × ℤ, Tarr P (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) = 0 := fun mn => by
      have := hc w mn hw (hB mn)
      unfold Tarr
      have e : cutoff (rhoAx (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) / (P.L2 / 4)) = 0 := this
      rw [e, zero_mul]
    rw [hsum w]
    simp [hz]

/-- Distance of `X_b(y)` to the charge `(0,0,cL_T)` in terms of the plane expression. -/
theorem norm_Xarr_sub (P : Params) (a b c : ℤ) (y : H) :
    ‖Xarr P a b y - ((c : ℝ) * P.LT) • ez‖ = Real.sqrt ((P.L2 * y.y4 - P.L2 * a) ^ 2 + (P.L3 * y.y5 - P.L3 * b) ^ 2 +
      (P.LT * (y.y6 - c - y.y2 * (y.y5 - b) - y.y3 * (y.y4 - a))) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have c0 : (Xarr P a b y - ((c : ℝ) * P.LT) • ez) 0 = P.L2 * (y.y4 - a) := by simp [ez, fa_Xarr0]
  have c1 : (Xarr P a b y - ((c : ℝ) * P.LT) • ez) 1 = P.L3 * (y.y5 - b) := by simp [ez, fa_Xarr1]
  have c2 : (Xarr P a b y - ((c : ℝ) * P.LT) • ez) 2 = P.LT * (y.y6 - c - y.y2 * (y.y5 - b) - y.y3 * (y.y4 - a)) := by
    simp [ez, fa_Xarr2]; ring
  rw [c0, c1, c2]
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1; ring

theorem cfb_sigma_dbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (z : E6) (l : List (Fin 6)), l.length ≤ 3 →
    ∀ ρ : ℝ, P.LT / 64 ≤ ρ → ρ ≤ Scales.Lb P →
    (∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm z).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm z).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm z).y6 - c - (toE6.symm z).y2 * ((toE6.symm z).y5 - b) -
          (toE6.symm z).y3 * ((toE6.symm z).y4 - a))) ^ 2)) →
    |DIter P l (gσ P) z| ≤ C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by
  obtain ⟨Cb, hCb0, hCb⟩ := cfb_base_dbound
  obtain ⟨Ca, hCa0, hCa⟩ := cfb_arr_dbound
  refine ⟨Cb + Ca, by positivity, fun P h23 hgs z l hl ρ hρ hρLb hz => ?_⟩
  have hLT := P.LT_pos
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hbase := hCb P h23 hgs z l hl ρ hρpos hρLb
  obtain ⟨hA, hB⟩ := gσ_eq_local P h23 z
  have hΛ0 : ContDiff ℝ ∞ (fun w : E6 => baseUnit P (toE6.symm w)) := contDiff_baseUnit P
  have hbaseF : ∀ w : E6, ContDiffAt ℝ ∞ (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) w := fun w =>
    ContDiffAt.comp (g := Hb P) (f := fun w : E6 => baseUnit P (toE6.symm w)) w (Hb_contDiffAt P _)
      hΛ0.contDiffAt
  have hbk : DIter P l (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) z =
      DIter P l (fun w => hbarReg P (toE6.symm w)) z := rfl
  by_cases hAc : ∃ mn0 : ℤ × ℤ, ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 3 / 8
  · obtain ⟨mn0, hmn0⟩ := hAc
    obtain ⟨N, hNo, hzN, hN⟩ := hA mn0 hmn0
    set a : ℤ := 2 * mn0.1 with ha
    set b : ℤ := 2 * mn0.2 with hb
    have hdist : ∀ j : ℤ, ρ ≤ ‖Xarr P a b (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖ := by
      intro j
      have h := hz a b (2 * j) (by omega) (by omega) (by omega)
      have e := norm_Xarr_sub P a b (2 * j) (toE6.symm z)
      push_cast at e
      rw [e]
      push_cast at h
      exact h
    have hrb : rhoAx (Xarr P a b (toE6.symm z)) ≤ 3 * P.L2 / 4 := by
      have e : rhoAx (Xarr P a b (toE6.symm z)) = 2 * P.L2 * ‖baseUnit P (toE6.symm z) - latPt mn0‖ := by
        have := rhoB_eq P h23 mn0 (toE6.symm z)
        exact this
      rw [e]
      have := P.L2_pos
      nlinarith
    have hVo : IsOpen {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges} := by
      have hc : Continuous (fun w : E6 => (1 / P.LT) • Xarr P a b (toE6.symm w)) :=
        (continuous_const_smul (1 / P.LT)).comp (contDiff_Xarr P a b).continuous
      exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
    have hzV : z ∈ {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges} :=
      notCharge_of_dist P _ (fun j => hρ.trans (hdist j))
    have hU : IsOpen (N ∩ {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges}) := hNo.inter hVo
    have hzU : z ∈ N ∩ {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges} := ⟨hzN, hzV⟩
    have hT : ∀ w ∈ N ∩ {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges},
        ContDiffAt ℝ ∞ (fun w : E6 => Tarr P (Xarr P a b (toE6.symm w))) w := fun w hw =>
      ContDiffAt.comp (g := Tarr P) (f := fun w : E6 => Xarr P a b (toE6.symm w)) w
        (contDiffAt_Tarr P _ hw.2) (contDiff_Xarr P a b).contDiffAt
    have h1 : DIter P l (gσ P) z = DIter P l (fun w : E6 => Hb P (baseUnit P (toE6.symm w)) +
        Tarr P (Xarr P a b (toE6.symm w))) z :=
      DIter_congr_open P hNo _ _ hN l z hzN
    have h2 := DIter_add P hU (fun w : E6 => Hb P (baseUnit P (toE6.symm w)))
      (fun w : E6 => Tarr P (Xarr P a b (toE6.symm w))) (fun w _ => hbaseF w) hT l z hzU
    rw [h1, h2]
    have harr := hCa P h23 hgs a b z l hl ρ hρ hρLb hdist hrb
    refine (abs_add_le _ _).trans ?_
    rw [hbk]
    have := add_le_add hbase harr
    refine this.trans (le_of_eq ?_)
    ring
  · push_neg at hAc
    obtain ⟨N, hNo, hzN, hN⟩ := hB hAc
    have h1 : DIter P l (gσ P) z = DIter P l (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) z :=
      DIter_congr_open P hNo _ _ hN l z hzN
    rw [h1, hbk]
    refine hbase.trans ?_
    have : 0 ≤ Scales.ε P * Real.log (1 / Scales.ε P) * ρ⁻¹ ^ l.length := by
      have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
      obtain ⟨hf1, -⟩ := eps_log_facts P h23 hgs
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      exact mul_nonneg (mul_nonneg hε.le (by linarith)) (pow_nonneg (inv_nonneg.2 hρpos.le) _)
    nlinarith

theorem notCharge_of_pos (P : Params) (X : Assembly.Potentials.E3)
    (hd : ∀ j : ℤ, 0 < ‖X - ((2 * j : ℝ) * P.LT) • ez‖) : (1 / P.LT) • X ∉ charges := by
  rintro ⟨j, hj⟩
  have hLT := P.LT_pos
  have hX : X = ((2 * j : ℝ) * P.LT) • ez := by
    have h2 : X = P.LT • ((1 / P.LT) • X) := by rw [smul_smul]; field_simp; simp
    rw [h2, hj, smul_smul]; congr 1; ring
  have h := hd j
  rw [← hX, sub_self, norm_zero] at h
  exact lt_irrefl _ h

/-- `h_σ` is smooth on a neighbourhood of a point at positive distance from all planes of `σ`. -/
theorem gσ_openSmooth (P : Params) (h23 : P.L2 = P.L3) (z : E6) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : ∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm z).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm z).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm z).y6 - c - (toE6.symm z).y2 * ((toE6.symm z).y5 - b) -
          (toE6.symm z).y3 * ((toE6.symm z).y4 - a))) ^ 2)) :
    ∃ V : Set E6, IsOpen V ∧ z ∈ V ∧ ∀ c ∈ V, ContDiffAt ℝ ∞ (gσ P) c := by
  obtain ⟨hA, hB⟩ := gσ_eq_local P h23 z
  have hΛ0 : ContDiff ℝ ∞ (fun w : E6 => baseUnit P (toE6.symm w)) := contDiff_baseUnit P
  have hbaseF : ∀ w : E6, ContDiffAt ℝ ∞ (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) w := fun w =>
    ContDiffAt.comp (g := Hb P) (f := fun w : E6 => baseUnit P (toE6.symm w)) w (Hb_contDiffAt P _)
      hΛ0.contDiffAt
  by_cases hAc : ∃ mn0 : ℤ × ℤ, ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 3 / 8
  · obtain ⟨mn0, hmn0⟩ := hAc
    obtain ⟨N, hNo, hzN, hN⟩ := hA mn0 hmn0
    set a : ℤ := 2 * mn0.1 with ha
    set b : ℤ := 2 * mn0.2 with hb
    have hdist : ∀ j : ℤ, ρ ≤ ‖Xarr P a b (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖ := by
      intro j
      have h := hz a b (2 * j) (by omega) (by omega) (by omega)
      have e := norm_Xarr_sub P a b (2 * j) (toE6.symm z)
      push_cast at e
      rw [e]
      push_cast at h
      exact h
    have hVo : IsOpen {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges} := by
      have hc : Continuous (fun w : E6 => (1 / P.LT) • Xarr P a b (toE6.symm w)) :=
        (continuous_const_smul (1 / P.LT)).comp (contDiff_Xarr P a b).continuous
      exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
    have hLT := P.LT_pos
    have hzV : z ∈ {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges} :=
      notCharge_of_pos P _ (fun j => lt_of_lt_of_le hρ (hdist j))
    refine ⟨N ∩ {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges}, hNo.inter hVo, ⟨hzN, hzV⟩,
      fun w hw => ?_⟩
    have hT : ContDiffAt ℝ ∞ (fun w : E6 => Tarr P (Xarr P a b (toE6.symm w))) w :=
      ContDiffAt.comp (g := Tarr P) (f := fun w : E6 => Xarr P a b (toE6.symm w)) w
        (contDiffAt_Tarr P _ hw.2) (contDiff_Xarr P a b).contDiffAt
    have hev : gσ P =ᶠ[nhds w] fun w : E6 => Hb P (baseUnit P (toE6.symm w)) + Tarr P (Xarr P a b (toE6.symm w)) :=
      Filter.eventually_of_mem (hNo.mem_nhds hw.1) (fun w' hw' => hN w' hw')
    exact ContDiffAt.congr_of_eventuallyEq ((hbaseF w).add hT) hev
  · push_neg at hAc
    obtain ⟨N, hNo, hzN, hN⟩ := hB hAc
    refine ⟨N, hNo, hzN, fun w hw => ?_⟩
    have hev : gσ P =ᶠ[nhds w] fun w : E6 => Hb P (baseUnit P (toE6.symm w)) :=
      Filter.eventually_of_mem (hNo.mem_nhds hw) (fun w' hw' => hN w' hw')
    exact ContDiffAt.congr_of_eventuallyEq (hbaseF w) hev

theorem abs_psiSign (F : Fam) (a : Fin 6) : |psiSign F a| = 1 := by
  cases F <;> fin_cases a <;> simp [psiSign]

theorem abs_prod_psiSign (F : Fam) (l : List (Fin 6)) : |(l.map (psiSign F)).prod| = 1 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, abs_mul, abs_psiSign, ih, one_mul]

theorem hF_chart_eq (P : Params) (F : Fam) :
    (fun w : E6 => hF P F (toE6.symm w)) = gσ P ∘ psiE F := by
  funext w; simp [hF, gσ, psiE]

/-- Frame derivatives of `h_F` (bound of the potentials lemma, (iii), for the planes of the family `F` at distance `≥ ρ`). -/
theorem cfb_hF_dbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (F : Fam) (y : H) (l : List (Fin 6)), l.length ≤ 3 →
    ∀ ρ : ℝ, P.LT / 64 ≤ ρ → ρ ≤ Scales.Lb P →
    (∀ p : PlaneIdx, p.F = F → ρ ≤ rPlane P.L2 P.L3 P.LT p y) →
    |efdIter P l (hF P F) y| ≤ C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by
  obtain ⟨C, hC0, hC⟩ := cfb_sigma_dbound
  refine ⟨C, hC0, fun P h23 hgs F y l hl ρ hρ hρLb hpl => ?_⟩
  have hLT := P.LT_pos
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  set w0 : E6 := psiE F (toE6 y) with hw0
  have hsymm : toE6.symm w0 = (Phi F)⁻¹ y := by simp [hw0, psiE]
  have hz : ∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm w0).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm w0).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm w0).y6 - c - (toE6.symm w0).y2 * ((toE6.symm w0).y5 - b) -
          (toE6.symm w0).y3 * ((toE6.symm w0).y4 - a))) ^ 2) := by
    intro a b c ha hb hc
    have hp : Fam.F0.par a b c := ⟨ha, hb, hc⟩
    have := hpl ⟨F, a, b, c, hp⟩ rfl
    unfold rPlane at this
    rw [Xpl_fst, Xpl_snd, Xpl_thd] at this
    rw [hsymm]
    exact this
  obtain ⟨V, hVo, hwV, hVs⟩ := gσ_openSmooth P h23 w0 ρ hρpos hz
  rw [efdIter_eq_DIter', hF_chart_eq, DIter_psi P F hVo (gσ P) hVs l (toE6 y) hwV, abs_mul,
    abs_prod_psiSign, one_mul]
  have := hC P h23 hgs w0 (l.map (psiPerm F)) (by simpa using hl) ρ hρ hρLb hz
  simpa using this

theorem hz_transport (P : Params) (F : Fam) (y : H) (ρ : ℝ)
    (hpl : ∀ p : PlaneIdx, p.F = F → ρ ≤ rPlane P.L2 P.L3 P.LT p y) :
    ∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm (psiE F (toE6 y))).y4 - P.L2 * a) ^ 2 +
        (P.L3 * (toE6.symm (psiE F (toE6 y))).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm (psiE F (toE6 y))).y6 - c - (toE6.symm (psiE F (toE6 y))).y2 *
          ((toE6.symm (psiE F (toE6 y))).y5 - b) -
          (toE6.symm (psiE F (toE6 y))).y3 * ((toE6.symm (psiE F (toE6 y))).y4 - a))) ^ 2) := by
  intro a b c ha hb hc
  have hsymm : toE6.symm (psiE F (toE6 y)) = (Phi F)⁻¹ y := by simp [psiE]
  have hp : Fam.F0.par a b c := ⟨ha, hb, hc⟩
  have := hpl ⟨F, a, b, c, hp⟩ rfl
  unfold rPlane at this
  rw [Xpl_fst, Xpl_snd, Xpl_thd] at this
  rw [hsymm]
  exact this

/-- `h_F` is smooth on a neighbourhood of `y` if `y` is at positive distance from all planes of `F`. -/
theorem hF_openSmooth (P : Params) (h23 : P.L2 = P.L3) (F : Fam) (y : H) (ρ : ℝ) (hρ : 0 < ρ)
    (hpl : ∀ p : PlaneIdx, p.F = F → ρ ≤ rPlane P.L2 P.L3 P.LT p y) :
    ∃ V : Set E6, IsOpen V ∧ toE6 y ∈ V ∧ ∀ w ∈ V, ContDiffAt ℝ ∞ (fun w : E6 => hF P F (toE6.symm w)) w := by
  obtain ⟨V, hVo, hwV, hVs⟩ := gσ_openSmooth P h23 (psiE F (toE6 y)) ρ hρ (hz_transport P F y ρ hpl)
  refine ⟨psiE F ⁻¹' V, hVo.preimage (contDiff_psiE F).continuous, hwV, fun w hw => ?_⟩
  rw [hF_chart_eq]
  exact ContDiffAt.comp (g := gσ P) (f := psiE F) w (hVs _ hw) (contDiff_psiE F).contDiffAt

end EinsteinSmallDiameter.Approx.BulkTorsion
