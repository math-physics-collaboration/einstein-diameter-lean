import EinsteinSmallDiameter.Approx.ParBoundAux2
import EinsteinSmallDiameter.Approx.CFBound

/-!
# `bt_par_bound`: transport to `h_F` and assembly of `(dh_F)_∥`

* `par_hF_dbound`: `|D_{l ++ [a]} h_F| ≤ C m̃ ε ρ^{-|l|}` for `a` a frame index along the planes of `F` (`psiPerm F a ∈ {0,1,2}`);
* `par_comp`: `E_l (dh_F)_∥ = Σ_j (E_{l ++ [a_j]} h_F) e^{a_j+1}`;
* `bt_par_bound'`: the statement `ParBoundStmt` (lemma `bt_par_bound`).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

theorem par_hF_dbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (F : Fam) (y : H) (l : List (Fin 6)), l.length ≤ 2 →
    ∀ a : Fin 6, (psiPerm F a).val < 3 → ∀ ρ : ℝ, P.LT / 64 ≤ ρ → ρ ≤ Scales.Lb P →
    (∀ p : PlaneIdx, p.F = F → ρ ≤ rPlane P.L2 P.L3 P.LT p y) →
    |efdIter P (l ++ [a]) (hF P F) y| ≤ C * Scales.mt P * Scales.ε P * ρ⁻¹ ^ l.length := by
  obtain ⟨C, hC0, hC⟩ := par_sigma_dbound
  refine ⟨C, hC0, fun P h23 hgs F y l hl a ha ρ hρ hρLb hpl => ?_⟩
  have hLT := P.LT_pos
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  set w0 : E6 := psiE F (toE6 y) with hw0
  have hz := hz_transport P F y ρ hpl
  have hsymm : toE6.symm w0 = (Phi F)⁻¹ y := by simp [hw0, psiE]
  have hz' : ∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm w0).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm w0).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm w0).y6 - c - (toE6.symm w0).y2 * ((toE6.symm w0).y5 - b) -
          (toE6.symm w0).y3 * ((toE6.symm w0).y4 - a))) ^ 2) := hz
  obtain ⟨V, hVo, hwV, hVs⟩ := gσ_openSmooth P h23 w0 ρ hρpos hz'
  rw [efdIter_eq_DIter', hF_chart_eq, DIter_psi P F hVo (gσ P) hVs (l ++ [a]) (toE6 y) hwV, abs_mul,
    abs_prod_psiSign, one_mul]
  have h := hC P h23 hgs w0 (l.map (psiPerm F)) (by simpa using hl) (psiPerm F a) ha ρ hρ hρLb hz'
  have e : (l ++ [a]).map (psiPerm F) = l.map (psiPerm F) ++ [psiPerm F a] := by simp
  rw [e]
  simpa using h

/-- The coefficient `e⁽ᵃ⁺¹⁾` as a continuous linear map `ℝ → Λ¹`. -/
noncomputable def clmE1 (b : Fin 6) : ℝ →L[ℝ] Alt 1 := (ContinuousLinearMap.id ℝ ℝ).smulRight (e1s b.succ)

theorem clmE1_apply (b : Fin 6) (s : ℝ) : clmE1 b s = s • e1s b.succ := by
  simp [clmE1]

theorem par_comp (P : Params) (h23 : P.L2 = P.L3) (F : Fin 4) (y : H) (ρ : ℝ) (hρ : 0 < ρ)
    (hpl : ∀ p : PlaneIdx, p.F = famOf F → ρ ≤ rPlane P.L2 P.L3 P.LT p y) (l : List (Fin 6)) :
    efdIter P l (parStd P F) y =
      ∑ j : Fin 3, (efdIter P (l ++ [plI F j]) (hF P (famOf F)) y) • e1s (plI F j).succ := by
  obtain ⟨V, hVo, hyV, hVs⟩ := hF_openSmooth P h23 (famOf F) y ρ hρ hpl
  set g : E6 → ℝ := fun w => hF P (famOf F) (toE6.symm w) with hg
  have hcj : ∀ j : Fin 3, DIter P [plI F j] g =
      fun w => dH (hFi P F) (toE6.symm w) (Xf P (plI F j) w) := by
    intro j
    funext w
    simp [DIter, Xf, dH, hFi, hg, Function.comp_def]
  have hsm : ∀ j : Fin 3, ∀ w ∈ V, ContDiffAt ℝ ∞ (DIter P [plI F j] g) w := fun j w hw =>
    DIter_contDiffAt P g hVs [plI F j] w hw
  have hfun : (fun w : E6 => parStd P F (toE6.symm w)) =
      fun w => ∑ j : Fin 3, clmE1 (plI F j) (DIter P [plI F j] g w) := by
    funext w
    unfold parStd
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [clmE1_apply, hcj j]
    rfl
  rw [efdIter_eq_DIter', hfun,
    DIter_sum P hVo Finset.univ (fun j w => clmE1 (plI F j) (DIter P [plI F j] g w))
      (fun j z hz => (clmE1 (plI F j)).contDiff.contDiffAt.comp z (hsm j z hz)) l (toE6 y) hyV]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [DIter_clm P hVo (DIter P [plI F j] g) (clmE1 (plI F j)) (hsm j) l (toE6 y) hyV, clmE1_apply,
    ← DIter_append, efdIter_eq_DIter']

theorem plI_perm_lt (F : Fin 4) (j : Fin 3) : (psiPerm (famOf F) (plI F j)).val < 3 := by
  fin_cases F <;> fin_cases j <;> simp [psiPerm, plI, famOf]

/-- **`bt_par_bound`**: `‖E_l (dh_F)_∥‖ ≤ C m̃ ε ϱ^{-|l|}` for `|l| ≤ 2` on `{r ≥ L_T/64}`. -/
theorem bt_par_bound' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) : ParBoundStmt Is := by
  obtain ⟨C, hC0, hC⟩ := par_hF_dbound
  set K : ℝ := ∑ b : Fin 7, ‖e1s b‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun b _ => norm_nonneg _)
  have heK : ∀ b : Fin 7, ‖e1s b‖ ≤ K := fun b =>
    Finset.single_le_sum (f := fun b : Fin 7 => ‖e1s b‖) (fun b _ => norm_nonneg _) (Finset.mem_univ b)
  refine ⟨3 * K * C, 0, fun N _ y hy F l hl => ?_⟩
  set P := (Is N).P with hP
  have hLT := P.LT_pos
  have hv : P.LT / 64 ≤ varrho P y := by
    unfold varrho
    refine le_min hy ?_
    have := lb_ge_LT P
    linarith
  have hρpos : 0 < varrho P y := lt_of_lt_of_le (by positivity) hv
  have hpl : ∀ p : PlaneIdx, p.F = famOf F → varrho P y ≤ rPlane P.L2 P.L3 P.LT p y := fun p _ =>
    (min_le_left _ _).trans (rmin_le_rPlane _ _ _ p y)
  rw [hP, par_comp (Is N).P (hI.L2_eq_L3 N) F y (varrho (Is N).P y) hρpos hpl l]
  have hmt : 0 < Scales.mt P := by unfold Scales.mt; have := P.L3_pos; have := P.L2_pos; positivity
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      ‖(efdIter P (l ++ [plI F j]) (hF P (famOf F)) y) • e1s (plI F j).succ‖ ≤
        K * (C * Scales.mt P * Scales.ε P * (varrho P y)⁻¹ ^ l.length) := by
    intro j _
    rw [norm_smul, Real.norm_eq_abs]
    have h := hC P (hI.L2_eq_L3 N) (hI.gs_eq N) (famOf F) y l hl (plI F j) (plI_perm_lt F j)
      (varrho P y) hv (min_le_right _ _) hpl
    calc |efdIter P (l ++ [plI F j]) (hF P (famOf F)) y| * ‖e1s (plI F j).succ‖
        ≤ (C * Scales.mt P * Scales.ε P * (varrho P y)⁻¹ ^ l.length) * K :=
          mul_le_mul h (heK _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hnn : 0 ≤ K * (C * Scales.mt P * Scales.ε P * (varrho P y)⁻¹ ^ l.length) := by positivity
  calc (3 : ℝ) * (K * (C * Scales.mt P * Scales.ε P * (varrho P y)⁻¹ ^ l.length))
      = 3 * K * C * Scales.mt P * Scales.ε P * (varrho P y)⁻¹ ^ l.length := by ring
    _ ≤ _ := le_refl _

end EinsteinSmallDiameter.Approx.BulkTorsion
