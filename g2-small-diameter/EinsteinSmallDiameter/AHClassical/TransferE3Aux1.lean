import EinsteinSmallDiameter.AHClassical.ToDataDefs
import EinsteinSmallDiameter.AHClassical.CoeffLeaves
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAux

/-!
# Lemma E3, part 1: topology of the principal set and continuity of the frame `fT`

* `{|z|² > π}` is open and preconnected;
* `Rz`, `Xgen`, the coefficients `aT, bT, cT` and the frame `fT a` are continuous at principal points.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter.AHClassical.TransferE3Aux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

/-- The principal set of `ℂ²`. -/
def U : Set C2 := {z | Real.pi < sqNorm z}

theorem U_isOpen : IsOpen U := isOpen_lt continuous_const AHEndAux.sqNorm_cont

/-- `{|z|² > π}` is connected (image of `(ℂ² ∖ 0) × (π, ∞)` under `(z, s) ↦ √s z / |z|`). -/
theorem U_isPreconnected : IsPreconnected U := by
  have hS : IsConnected ({0}ᶜ : Set C2) :=
    isConnected_compl_singleton_of_one_lt_rank (by
      have : Module.rank ℝ C2 = 4 := by
        rw [rank_prod]; simp [Complex.rank_real_complex]; norm_num
      rw [this]; norm_num) 0
  have hI : IsConnected (Set.Ioi Real.pi) := isConnected_Ioi
  have hP := hS.prod hI
  have hcont : ContinuousOn (fun p : C2 × ℝ => (Real.sqrt p.2 / Real.sqrt (sqNorm p.1)) • p.1)
      (({0}ᶜ : Set C2) ×ˢ Set.Ioi Real.pi) := by
    refine ContinuousOn.smul (f := fun p : C2 × ℝ => Real.sqrt p.2 / Real.sqrt (sqNorm p.1)) ?_
      continuousOn_fst
    apply ContinuousOn.div
    · exact (Real.continuous_sqrt.comp continuous_snd).continuousOn
    · exact (Real.continuous_sqrt.comp (AHEndAux.sqNorm_cont.comp continuous_fst)).continuousOn
    · intro p hp
      exact (Real.sqrt_pos.2 (AHEndAux.sqNorm_pos hp.1)).ne'
  have himg := (hP.image _ hcont).isPreconnected
  convert himg using 1
  ext w
  simp only [U, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro h1
    have hw : w ≠ 0 := by
      rintro rfl
      have : sqNorm (0 : C2) = 0 := by simp [sqNorm]
      linarith [Real.pi_pos]
    refine ⟨(w, sqNorm w), ⟨hw, h1⟩, ?_⟩
    have : Real.sqrt (sqNorm w) / Real.sqrt (sqNorm w) = 1 :=
      div_self (Real.sqrt_pos.2 (AHEndAux.sqNorm_pos hw)).ne'
    simp [this]
  · rintro ⟨⟨z, s⟩, ⟨hz, h1⟩, rfl⟩
    have hz0 : z ≠ 0 := hz
    have h1' : Real.pi < s := h1
    simp only
    rw [AHEndAux.sqNorm_smul, div_pow, Real.sq_sqrt (by linarith [Real.pi_pos]),
      Real.sq_sqrt (AHEndAux.sqNorm_pos hz0).le, div_mul_cancel₀ _ (AHEndAux.sqNorm_pos hz0).ne']
    exact h1'

theorem continuousAt_Rz {z : C2} (hz : 0 < sqNorm z) (j l : Fin 3) :
    ContinuousAt (fun z ↦ Rz z j l) z := by
  have hinv : ContinuousAt (fun z : C2 ↦ (sqNorm z)⁻¹) z :=
    AHEndAux.sqNorm_cont.continuousAt.inv₀ hz.ne'
  fin_cases j <;> fin_cases l <;>
    simp only [Rz, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.head_cons,
      Matrix.tail_cons, Matrix.vecHead] <;>
    exact hinv.mul (by fun_prop)

theorem continuous_Xgen (j : Fin 3) : Continuous (Xgen j) := by
  show Continuous fun z ↦ Xgen j z
  fin_cases j <;>
    simp only [Xgen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.head_cons, Matrix.tail_cons] <;>
    fun_prop

theorem continuousAt_eT {z : C2} (hz : 0 < sqNorm z) (l : Fin 3) : ContinuousAt (eT l) z := by
  show ContinuousAt (fun z ↦ -∑ j, Rz z j l • Xgen j z) z
  have h : ContinuousAt (fun z ↦ ∑ j, Rz z j l • Xgen j z) z :=
    tendsto_finsetSum _ fun j _ ↦ (continuousAt_Rz hz j l).smul (continuous_Xgen j).continuousAt
  exact h.neg

theorem continuousAt_sqrtCoeff {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi Real.pi)) {t : ℝ}
    (ht : Real.pi < t) : ContinuousAt (fun s ↦ Real.sqrt (f s)) t :=
  Real.continuous_sqrt.continuousAt.comp
    ((hf.contDiffAt (Ioi_mem_nhds ht)).continuousAt)

/-- The frame `fT a` is continuous at every principal point. -/
theorem continuousAt_fT {z : C2} (hz : Real.pi < sqNorm z) (a : Fin 4) : ContinuousAt (fT a) z := by
  have hz0 : 0 < sqNorm z := lt_trans Real.pi_pos hz
  obtain ⟨hA, hB, hC, -, -, -⟩ := CoeffLeaves.contDiffOn_coeffs
  obtain ⟨-, -, -, haP, hbP, hcN, -⟩ := CoeffLeaves.coeff_products hz
  have hs : ContinuousAt sqNorm z := AHEndAux.sqNorm_cont.continuousAt
  have ha : ContinuousAt (fun z : C2 ↦ (aT (sqNorm z))⁻¹) z :=
    (((continuousAt_sqrtCoeff hA hz).comp hs)).inv₀ haP.ne'
  have hb : ContinuousAt (fun z : C2 ↦ (bT (sqNorm z))⁻¹) z :=
    (((continuousAt_sqrtCoeff hB hz).comp hs)).inv₀ hbP.ne'
  have hb2 : ContinuousAt (fun z : C2 ↦ (-(2 * bT (sqNorm z))⁻¹)) z :=
    ((continuousAt_const.mul ((continuousAt_sqrtCoeff hB hz).comp hs)).inv₀
      (mul_pos two_pos hbP).ne').neg
  have hc : ContinuousAt (fun z : C2 ↦ (cT (sqNorm z))⁻¹) z :=
    (((continuousAt_sqrtCoeff hC hz).comp hs).neg).inv₀ hcN.ne
  show ContinuousAt (fun z ↦ fT a z) z
  fin_cases a <;>
    simp only [fT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.head_cons, Matrix.tail_cons]
  · exact hb2.smul continuousAt_id
  · exact ha.smul (continuousAt_eT hz0 0)
  · exact hb.smul (continuousAt_eT hz0 1)
  · exact hc.smul (continuousAt_eT hz0 2)

end EinsteinSmallDiameter.AHClassical.TransferE3Aux1
