import EinsteinSmallDiameter.Approx.BetaBound6

/-!
# `bt_beta_bound`, part 7: assembly

`RcBoundStmt` is the analytic content (frame derivatives of the frame components of `R_σ = G_σ + ⋆_⊥dh_σ`, orders `≤ 2`);
`bt_beta_of_Rc : RcBoundStmt → BetaBoundStmt` (transport by `Φ_F⁻¹` with `DIter_psi`, constant `ω`, norm of the `e²` basis).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

/-- **The analytic input of `bt_beta_bound`**: for `z` at distance `≥ ρ ≥ L_T/64` from all planes of `σ`,
`|D_l Rc_{ij}(z)| ≤ C m̃ ε log(1/ε) ρ^{-|l|}` (`|l| ≤ 2`), and `Rc_{ij}` is smooth near `z`. -/
def RcBoundStmt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
    ∀ (z : E6) (l : List (Fin 6)), l.length ≤ 2 → ∀ ρ : ℝ, P.LT / 64 ≤ ρ → ρ ≤ Scales.Lb P →
    (∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm z).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm z).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm z).y6 - c - (toE6.symm z).y2 * ((toE6.symm z).y5 - b) -
          (toE6.symm z).y3 * ((toE6.symm z).y4 - a))) ^ 2)) →
    ∀ i j : Fin 6, ∃ V : Set E6, IsOpen V ∧ z ∈ V ∧ (∀ c ∈ V, ContDiffAt ℝ ∞ (Rc P i j) c) ∧
      |DIter P l (Rc P i j) z| ≤ C * Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length

theorem DIter_const_ne (P : Params) (c : ℝ) : ∀ l : List (Fin 6), l ≠ [] →
    DIter P l (fun _ : E6 => c) = fun _ => 0 := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _
    funext z
    cases l with
    | nil => show fderiv ℝ (fun _ : E6 => c) z (Xf P a z) = 0; simp
    | cons b l' =>
      show fderiv ℝ (DIter P (b :: l') (fun _ : E6 => c)) z (Xf P a z) = 0
      rw [ih (by simp)]; simp

theorem DIter_const_abs (P : Params) (c : ℝ) (l : List (Fin 6)) (z : E6) :
    |DIter P l (fun _ : E6 => c) z| ≤ if l = [] then |c| else 0 := by
  by_cases h : l = []
  · subst h; simp [DIter]
  · rw [DIter_const_ne P c l h]; simp [h]

/-- One family: the transported term has the bound of `Rc` at the transported point. -/
theorem family_term_bound (P : Params) (F : Fam) (z : E6) (g : E6 → ℝ) (V : Set E6) (hV : IsOpen V)
    (hzV : psiE F z ∈ V) (hg : ∀ c ∈ V, ContDiffAt ℝ ∞ g c) (l : List (Fin 6)) (B0 : ℝ)
    (hB : |DIter P (l.map (psiPerm F)) g (psiE F z)| ≤ B0) :
    |DIter P l (g ∘ psiE F) z| ≤ B0 := by
  rw [DIter_psi P F hV g hg l z hzV, abs_mul, abs_prod_psiSign, one_mul]
  exact hB

/-- `s ↦ s · e^{a+1,b+1}` for `a < b` (`0` otherwise), as a continuous linear map. -/
noncomputable def clmB2c (a b : Fin 6) : ℝ →L[ℝ] Alt 2 :=
  if a < b then (ContinuousLinearMap.id ℝ ℝ).smulRight (e2s a.succ b.succ) else 0

theorem clmB2c_apply (a b : Fin 6) (s : ℝ) : clmB2c a b s = if a < b then s • e2s a.succ b.succ else 0 := by
  unfold clmB2c; split_ifs <;> simp

/-- The frame component `β(E_a,E_b)` as a function on `ℝ⁶`. -/
noncomputable def bcf (I : ConstructionInput) (a b : Fin 6) (w : E6) : ℝ :=
  betaAt I (toE6.symm w) ![Xf I.P a w, Xf I.P b w]

theorem betaStd_comp_eq (I : ConstructionInput) (w : E6) :
    betaStd I (toE6.symm w) = ∑ a : Fin 6, ∑ b : Fin 6, clmB2c a b (bcf I a b w) := by
  unfold betaStd bcf
  simp only [clmB2c_apply]
  rfl

theorem bcf_smooth (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) (a b : Fin 6) (w : E6)
    (hw : 0 < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm w)) : ContDiffAt ℝ ∞ (bcf I a b) w :=
  contDiffAt_alt2_apply_gen (betaAt_smooth I hF h23 w hw) (contDiff_frameVec I.P a).contDiffAt
    (contDiff_frameVec I.P b).contDiffAt

theorem isOpen_rminPos (P : Params) : IsOpen {w : E6 | 0 < rmin P.L2 P.L3 P.LT (toE6.symm w)} :=
  isOpen_lt continuous_const
    ((continuous_rmin P.L2_pos P.L3_pos P.LT_pos).comp continuous_toE6_symm)

theorem efdIter_beta (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3)
    (l : List (Fin 6)) (y : H) (hy : 0 < rmin I.P.L2 I.P.L3 I.P.LT y) :
    efdIter I.P l (betaStd I) y =
      ∑ a : Fin 6, ∑ b : Fin 6, clmB2c a b (DIter I.P l (bcf I a b) (toE6 y)) := by
  rw [efdIter_eq_DIter']
  have hfun : (fun w : E6 => betaStd I (toE6.symm w)) =
      fun w => ∑ a : Fin 6, ∑ b : Fin 6, clmB2c a b (bcf I a b w) := funext (betaStd_comp_eq I)
  rw [hfun]
  have hU := isOpen_rminPos I.P
  have hyU : toE6 y ∈ {w : E6 | 0 < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm w)} := by simpa using hy
  have hs : ∀ a b : Fin 6, ∀ w ∈ {w : E6 | 0 < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm w)},
      ContDiffAt ℝ ∞ (fun w => clmB2c a b (bcf I a b w)) w := fun a b w hw =>
    (clmB2c a b).contDiff.contDiffAt.comp w (bcf_smooth I hF h23 a b w hw)
  rw [DIter_sum I.P hU Finset.univ (fun a w => ∑ b : Fin 6, clmB2c a b (bcf I a b w))
    (fun a w hw => ContDiffAt.sum fun b _ => hs a b w hw) l (toE6 y) hyU]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [DIter_sum I.P hU Finset.univ (fun b w => clmB2c a b (bcf I a b w)) (fun b w hw => hs a b w hw) l (toE6 y) hyU]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  exact DIter_clm I.P hU (bcf I a b) (clmB2c a b) (fun w hw => bcf_smooth I hF h23 a b w hw) l (toE6 y) hyU

theorem clmB2c_norm (a b : Fin 6) (K : ℝ) (heK : ∀ a b : Fin 7, ‖e2s a b‖ ≤ K) (s : ℝ) :
    ‖clmB2c a b s‖ ≤ K * |s| := by
  rw [clmB2c_apply]
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (heK _ _) (abs_nonneg _) |>.trans (le_of_eq (by ring))
  · simp; exact mul_nonneg ((norm_nonneg _).trans (heK 0 0)) (abs_nonneg _)

/-- Size of the constant frame components of `ω`. -/
theorem omega_const_bound (P : Params) (h23 : P.L2 = P.L3) (a' b' : ℝ) (ha : |a'| ≤ 1 / 8) (hb : |b'| ≤ 1 / 8)
    (a b : Fin 6) :
    |2 * ((2 * Real.pi * P.gs * a') * (P.L2⁻¹ * P.L2⁻¹ * evp 1 3 a b) +
        (2 * Real.pi * P.gs * b') * (P.L3⁻¹ * P.L3⁻¹ * evp 2 4 a b))| ≤ 2 * Real.pi * (Scales.mt P * Scales.ε P) := by
  have hL2 := P.L2_pos
  have hLT := P.LT_pos
  have hgs := P.gs_pos
  rw [← h23]
  have hq : P.gs * (P.L2⁻¹ * P.L2⁻¹) = 2 * (Scales.mt P * Scales.ε P) := by
    unfold Scales.mt Scales.ε
    rw [← h23]
    field_simp
  have e1 := abs_evp_le 1 3 a b
  have e2 := abs_evp_le 2 4 a b
  have hq0 : 0 ≤ P.gs * (P.L2⁻¹ * P.L2⁻¹) := by positivity
  have hpi := Real.pi_pos
  calc |2 * ((2 * Real.pi * P.gs * a') * (P.L2⁻¹ * P.L2⁻¹ * evp 1 3 a b) +
        (2 * Real.pi * P.gs * b') * (P.L2⁻¹ * P.L2⁻¹ * evp 2 4 a b))|
      = 2 * |(2 * Real.pi * (P.gs * (P.L2⁻¹ * P.L2⁻¹))) * (a' * evp 1 3 a b + b' * evp 2 4 a b)| := by
        rw [← abs_of_pos (two_pos : (0:ℝ) < 2), ← abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]
        congr 1; ring_nf
    _ = 2 * (2 * Real.pi * (P.gs * (P.L2⁻¹ * P.L2⁻¹))) * |a' * evp 1 3 a b + b' * evp 2 4 a b| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (P.gs * (P.L2⁻¹ * P.L2⁻¹)))]; ring
    _ ≤ 2 * (2 * Real.pi * (P.gs * (P.L2⁻¹ * P.L2⁻¹))) * (1 / 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        nlinarith [mul_le_mul ha e1 (abs_nonneg _) (by norm_num), mul_le_mul hb e2 (abs_nonneg _) (by norm_num)]
    _ = 2 * Real.pi * (Scales.mt P * Scales.ε P) := by rw [hq]; ring

/-- **`BetaBoundStmt` from the frame derivatives of `Rc`.** -/
theorem bt_beta_of_Rc (hR : RcBoundStmt) {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) : BetaBoundStmt Is := by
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

end EinsteinSmallDiameter.Approx.BulkTorsion
