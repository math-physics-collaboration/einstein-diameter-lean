import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesFrameAux2

/-!
# Helper 3: the explicit pulled-back coframe and its jets (JF3)
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace JFAux

open Construction Construction.PrequantumCert Nil EndDefs

/-- Jets of an affine map `ξ ↦ a + Qξ`. -/
theorem affine_jets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F) (Q : E →L[ℝ] F) (f : E → F) (q : ℝ) (hq : 0 ≤ q)
    (hQ : ∀ ξ, ‖Q ξ‖ ≤ q * ‖ξ‖) (hf : ∀ ξ, f ξ = a + Q ξ) :
    ContDiff ℝ ∞ f ∧ (∀ ξ, ‖iteratedFDeriv ℝ 0 f ξ‖ ≤ ‖a‖ + q * ‖ξ‖) ∧
      (∀ ξ, ‖iteratedFDeriv ℝ 1 f ξ‖ ≤ q) ∧ ∀ k, 2 ≤ k → ∀ ξ, iteratedFDeriv ℝ k f ξ = 0 := by
  have hQn : ‖Q‖ ≤ q := Q.opNorm_le_bound hq hQ
  have hfe : f = fun ξ => a + Q ξ := funext hf
  have hd : ∀ ξ, fderiv ℝ f ξ = Q := by
    intro ξ
    rw [hfe]
    exact ((hasFDerivAt_const a ξ).add Q.hasFDerivAt).fderiv.trans (by simp)
  have hfd : fderiv ℝ f = fun _ => Q := funext hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfe]; exact contDiff_const.add Q.contDiff
  · intro ξ
    rw [norm_iteratedFDeriv_zero, hf]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hQ ξ))
  · intro ξ
    rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero, hd]
    exact hQn
  · intro k hk ξ
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := ξ) (n := m + 1)
    rw [hfd, iteratedFDeriv_const_of_ne (by omega)] at h
    simpa using h.symm


/-- The explicit frame coefficients of the pulled-back coframe (product-frame lemma), as functions of `(ξ, v)`;
no reference to `n₀`. -/
noncomputable def cfE (P : Params) (ξ v : NX) : Fin 6 → ℝ :=
  ![v.1 0 - P.LT / (P.L2 * P.L3) * ξ.1 1 * v.1 2 - 2 * Scales.mt P * ξ.2 0 * v.2 1,
    v.1 1, v.1 2, v.2 0, v.2 1,
    v.2 2 + 2 * Scales.mt P * (ξ.2 1 * v.1 1 + ξ.2 0 * v.1 2)]

theorem iotaV_nx (P : Params) (n₀ : E3) (ξ v : NX) :
    ExtX4.iotaV P (nxPt P n₀ ξ) (nxFrameL P n₀ v) = cfE P ξ v := by
  have hL2 := P.L2_pos.ne'
  have hL3 := P.L3_pos.ne'
  have hT := P.LT_pos.ne'
  funext k
  fin_cases k
  all_goals
    simp [ExtX4.iotaV, cfE, nxPt, nxFrameL, nMulL, lamScale]
  all_goals first | (left; field_simp; done) | (field_simp; done) | (field_simp; ring)

theorem chartCoframe_apply (P : Params) (Fm : Fam) (n₀ : E3) (i : Fin 6) (ξ v : NX) :
    chartCoframe P Fm n₀ i ξ v = BulkTorsion.psiSign Fm i * cfE P ξ v (BulkTorsion.psiPerm Fm i) := by
  unfold chartCoframe
  rw [ContinuousLinearMap.comp_apply, toE6_symm_psiHat, fderiv_psiHat, ContinuousLinearMap.comp_apply,
    ← iotaV_nx P n₀ ξ v]
  exact ExtX4.hatE_eq P Fm (nxPt P n₀ ξ) (nxFrameL P n₀ v) (i)


/-- Coordinate forms of `NX = E3 × E3`. -/
noncomputable def pr1 (j : Fin 3) : NX →L[ℝ] ℝ := (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E3 E3)
noncomputable def pr2 (j : Fin 3) : NX →L[ℝ] ℝ := (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E3 E3)

theorem pr1_apply (j : Fin 3) (v : NX) : pr1 j v = v.1 j := rfl
theorem pr2_apply (j : Fin 3) (v : NX) : pr2 j v = v.2 j := rfl

theorem abs_coord_le (w : E3) (j : Fin 3) : |w j| ≤ ‖w‖ := by
  simpa using PiLp.norm_apply_le w j

theorem norm_pr1_le (j : Fin 3) : ‖pr1 j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  rw [pr1_apply, one_mul, Real.norm_eq_abs]
  exact (abs_coord_le v.1 j).trans (norm_fst_le v)

theorem norm_pr2_le (j : Fin 3) : ‖pr2 j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  rw [pr2_apply, one_mul, Real.norm_eq_abs]
  exact (abs_coord_le v.2 j).trans (norm_snd_le v)

noncomputable def cfA (k : Fin 6) : NX →L[ℝ] ℝ := ![pr1 0, pr1 1, pr1 2, pr2 0, pr2 1, pr2 2] k

theorem norm_cfA_le (k : Fin 6) : ‖cfA k‖ ≤ 1 := by
  fin_cases k
  · exact norm_pr1_le 0
  · exact norm_pr1_le 1
  · exact norm_pr1_le 2
  · exact norm_pr2_le 0
  · exact norm_pr2_le 1
  · exact norm_pr2_le 2

noncomputable def cfQ (P : Params) (k : Fin 6) : NX →L[ℝ] (NX →L[ℝ] ℝ) :=
  ![(-(P.LT / (P.L2 * P.L3))) • (pr1 1).smulRight (cfA 2) - (2 * Scales.mt P) • (pr2 0).smulRight (cfA 4),
    0, 0, 0, 0,
    (2 * Scales.mt P) • (pr2 1).smulRight (cfA 1) + (2 * Scales.mt P) • (pr2 0).smulRight (cfA 2)] k

theorem cf_eq (P : Params) (k : Fin 6) (ξ v : NX) : (cfA k + cfQ P k ξ) v = cfE P ξ v k := by
  fin_cases k
  all_goals simp [cfA, cfQ, cfE, pr1_apply, pr2_apply]
  all_goals ring


theorem abs_fst_le (ξ : NX) (j : Fin 3) : |ξ.1 j| ≤ ‖ξ‖ := (abs_coord_le ξ.1 j).trans (norm_fst_le ξ)
theorem abs_snd_le (ξ : NX) (j : Fin 3) : |ξ.2 j| ≤ ‖ξ‖ := (abs_coord_le ξ.2 j).trans (norm_snd_le ξ)

theorem cfQ_apply0 (P : Params) (ξ v : NX) : cfQ P 0 ξ v =
    -(P.LT / (P.L2 * P.L3) * ξ.1 1 * v.1 2) - 2 * Scales.mt P * ξ.2 0 * v.2 1 := by
  simp [cfQ, cfA, pr1_apply, pr2_apply]; ring

theorem cfQ_apply5 (P : Params) (ξ v : NX) : cfQ P 5 ξ v =
    2 * Scales.mt P * (ξ.2 1 * v.1 1 + ξ.2 0 * v.1 2) := by
  simp [cfQ, cfA, pr1_apply, pr2_apply]; ring

theorem norm_cfQ_apply_le (P : Params) (k : Fin 6) (ξ : NX) : ‖cfQ P k ξ‖ ≤ 1 / (8 * P.LT) * ‖ξ‖ := by
  have hT := P.LT_pos
  have h2 : 4 * P.LT ≤ P.L2 := P.L2_ge
  have h3 : 4 * P.LT ≤ P.L3 := P.L3_ge
  have hmt := Gauge8.mt_mul_LT_le P
  have hmt0 := BulkTorsion.mt_pos P
  have hL2 : 0 < P.L2 := by linarith
  have hL3 : 0 < P.L3 := by linarith
  have hq : 0 < 1 / (8 * P.LT) := by positivity
  have k1 : P.LT / (P.L2 * P.L3) ≤ 1 / (16 * P.LT) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul h2 h3 (by positivity) (by positivity), P.LT_pos]
  have k2 : 2 * Scales.mt P ≤ 1 / (16 * P.LT) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have k1' : 0 ≤ P.LT / (P.L2 * P.L3) := by positivity
  have e16 : 1 / (8 * P.LT) = 2 * (1 / (16 * P.LT)) := by field_simp; ring
  have hξ := norm_nonneg ξ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [Real.norm_eq_abs]
  have hv := norm_nonneg v
  have c1 : ∀ j, |v.1 j| ≤ ‖v‖ := fun j => abs_fst_le v j
  have c2 : ∀ j, |v.2 j| ≤ ‖v‖ := fun j => abs_snd_le v j
  have d1 : ∀ j, |ξ.1 j| ≤ ‖ξ‖ := fun j => abs_fst_le ξ j
  have d2 : ∀ j, |ξ.2 j| ≤ ‖ξ‖ := fun j => abs_snd_le ξ j
  have m1 : ∀ (c x y : ℝ), 0 ≤ c → |x| ≤ ‖ξ‖ → |y| ≤ ‖v‖ → |c * x * y| ≤ c * (‖ξ‖ * ‖v‖) := by
    intro c x y hc hx hy
    rw [abs_mul, abs_mul, abs_of_nonneg hc]
    calc c * |x| * |y| ≤ c * ‖ξ‖ * ‖v‖ := by gcongr
      _ = _ := by ring
  fin_cases k
  · show |cfQ P 0 ξ v| ≤ _
    rw [cfQ_apply0]
    have t1 := m1 _ _ _ k1' (d1 1) (c1 2)
    have t2 := m1 (2 * Scales.mt P) _ _ (by positivity) (d2 0) (c2 1)
    have t3 := abs_sub (-(P.LT / (P.L2 * P.L3) * ξ.1 1 * v.1 2)) (2 * Scales.mt P * ξ.2 0 * v.2 1)
    rw [abs_neg] at t3
    have p1 : P.LT / (P.L2 * P.L3) * (‖ξ‖ * ‖v‖) ≤ 1 / (16 * P.LT) * (‖ξ‖ * ‖v‖) := by gcongr
    have p2 : 2 * Scales.mt P * (‖ξ‖ * ‖v‖) ≤ 1 / (16 * P.LT) * (‖ξ‖ * ‖v‖) := by gcongr
    rw [e16]
    nlinarith
  · show |(cfQ P 1 ξ) v| ≤ _
    have : cfQ P 1 ξ = 0 := rfl
    rw [this]; simp; positivity
  · show |(cfQ P 2 ξ) v| ≤ _
    have : cfQ P 2 ξ = 0 := rfl
    rw [this]; simp; positivity
  · show |(cfQ P 3 ξ) v| ≤ _
    have : cfQ P 3 ξ = 0 := rfl
    rw [this]; simp; positivity
  · show |(cfQ P 4 ξ) v| ≤ _
    have : cfQ P 4 ξ = 0 := rfl
    rw [this]; simp; positivity
  · show |cfQ P 5 ξ v| ≤ _
    rw [cfQ_apply5]
    have t1 := m1 1 _ _ zero_le_one (d2 1) (c1 1)
    have t2 := m1 1 _ _ zero_le_one (d2 0) (c1 2)
    rw [one_mul, one_mul] at t1 t2
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
    have t3 := abs_add_le (ξ.2 1 * v.1 1) (ξ.2 0 * v.1 2)
    have t4 : |ξ.2 1 * v.1 1| ≤ ‖ξ‖ * ‖v‖ := by rw [abs_mul]; exact mul_le_mul (d2 1) (c1 1) (abs_nonneg _) hξ
    have t5 : |ξ.2 0 * v.1 2| ≤ ‖ξ‖ * ‖v‖ := by rw [abs_mul]; exact mul_le_mul (d2 0) (c1 2) (abs_nonneg _) hξ
    have hp : 0 ≤ 2 * Scales.mt P := by positivity
    have : |ξ.2 1 * v.1 1 + ξ.2 0 * v.1 2| ≤ 2 * (‖ξ‖ * ‖v‖) := by linarith
    have h6 := mul_le_mul_of_nonneg_left this hp
    rw [e16]
    have h7 : 2 * Scales.mt P * (2 * (‖ξ‖ * ‖v‖)) ≤ 1 / (16 * P.LT) * (2 * (‖ξ‖ * ‖v‖)) := by gcongr
    have : (0:ℝ) ≤ ‖ξ‖ * ‖v‖ := by positivity
    nlinarith


/-- **JF3.** -/
theorem chartCoframe_jets_aux : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → ∀ (Fm : Fam) (n₀ : E3) (i : Fin 6),
    ContDiff ℝ ∞ (chartCoframe P Fm n₀ i) ∧
    ∀ k ≤ 7, ∀ ξ : NX, ‖ξ.1‖ ≤ 2 * P.LT → ‖ξ.2‖ ≤ 3 * P.LT / 8 →
      ‖iteratedFDeriv ℝ k (chartCoframe P Fm n₀ i) ξ‖ ≤ C * P.LT ^ (-(k : ℤ)) := by
  refine ⟨2, by norm_num, fun P _ Fm n₀ i => ?_⟩
  have hT := P.LT_pos
  set σ := BulkTorsion.psiSign Fm i with hσ
  set π := BulkTorsion.psiPerm Fm i with hπ
  have hσ1 : |σ| = 1 := BulkTorsion.abs_psiSign Fm i
  have hq : 0 < 1 / (8 * P.LT) := by positivity
  have hf : ∀ ξ, chartCoframe P Fm n₀ i ξ = σ • cfA π + (σ • cfQ P π) ξ := by
    intro ξ
    refine ContinuousLinearMap.ext (fun v => ?_)
    rw [chartCoframe_apply]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
    have h := cf_eq P π ξ v
    rw [ContinuousLinearMap.add_apply] at h
    rw [← mul_add, h]

  have hQ : ∀ ξ, ‖(σ • cfQ P π) ξ‖ ≤ 1 / (8 * P.LT) * ‖ξ‖ := by
    intro ξ
    rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, hσ1, one_mul]
    exact norm_cfQ_apply_le P π ξ
  obtain ⟨hcd, h0, h1, h2⟩ := affine_jets (σ • cfA π) (σ • cfQ P π) (chartCoframe P Fm n₀ i) _ hq.le hQ hf
  refine ⟨hcd, fun k hk ξ h1ξ h2ξ => ?_⟩
  have hξ : ‖ξ‖ ≤ 2 * P.LT := by
    rw [Prod.norm_def]; exact max_le h1ξ (by linarith)
  have ha : ‖σ • cfA π‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, hσ1, one_mul]; exact norm_cfA_le π
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · have := h0 ξ
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
      have e : 1 / (8 * P.LT) * ‖ξ‖ ≤ 1 / (8 * P.LT) * (2 * P.LT) := by gcongr
      have e2 : 1 / (8 * P.LT) * (2 * P.LT) = 1 / 4 := by field_simp; ring
      linarith
    · have := h1 ξ
      simp only [Nat.cast_one, zpow_neg, zpow_one]
      have e : 1 / (8 * P.LT) ≤ 2 * P.LT⁻¹ := by
        rw [one_div, mul_inv]; 
        have : (0:ℝ) < P.LT⁻¹ := inv_pos.mpr hT
        nlinarith
      linarith
  · rw [h2 k hk2 ξ, norm_zero]; positivity

end JFAux
end GaugeExtX
end Approx
end EinsteinSmallDiameter
