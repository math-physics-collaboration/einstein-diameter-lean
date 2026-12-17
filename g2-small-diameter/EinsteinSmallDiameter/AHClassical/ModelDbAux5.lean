import EinsteinSmallDiameter.AHClassical.ModelDbAux4

/-!
# Part 5: lemma D6' `contDiffAt_model`
-/

open scoped ComplexConjugate ContDiff

namespace EinsteinSmallDiameter.AHClassical.ModelDbAux5

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel EinsteinSmallDiameter.AHClassical.ModelDbAux4

@[fun_prop] lemma cdNormSq {f : C2 → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => Complex.normSq (f x)) := by
  simp_rw [Complex.normSq_apply]; fun_prop

lemma Rz_entry (j l : Fin 3) : ∃ g : C2 → ℝ, ContDiff ℝ ∞ g ∧ ∀ z', Rz z' j l = (sqNorm z')⁻¹ * g z' := by
  fin_cases j <;> fin_cases l
  · exact ⟨fun z => (z.1 ^ 2 - z.2 ^ 2).re, by fun_prop, fun z' => by simp [Rz]⟩
  · exact ⟨fun z => (z.1 ^ 2 - z.2 ^ 2).im, by fun_prop, fun z' => by simp [Rz]⟩
  · exact ⟨fun z => 2 * (z.1 * conj z.2).re, by fun_prop, fun z' => by simp [Rz]⟩
  · exact ⟨fun z => -(z.1 ^ 2 + z.2 ^ 2).im, by fun_prop, fun z' => by simp [Rz]⟩
  · exact ⟨fun z => (z.1 ^ 2 + z.2 ^ 2).re, by fun_prop, fun z' => by simp [Rz]⟩
  · exact ⟨fun z => -2 * (z.1 * conj z.2).im, by fun_prop, fun z' => by simp [Rz]⟩
  · exact ⟨fun z => -2 * (z.1 * z.2).re, by fun_prop, fun z' => by simp [Rz]⟩
  · exact ⟨fun z => -2 * (z.1 * z.2).im, by fun_prop, fun z' => by simp [Rz]⟩
  · exact ⟨fun z => Complex.normSq z.1 - Complex.normSq z.2, by fun_prop, fun z' => by simp [Rz]⟩

lemma cd_Rz {z : C2} (hz : sqNorm z ≠ 0) (j l : Fin 3) :
    ContDiffAt ℝ ∞ (fun z' => Rz z' j l) z := by
  obtain ⟨g, hg, h⟩ := Rz_entry j l
  have : (fun z' => Rz z' j l) = fun z' => (sqNorm z')⁻¹ * g z' := funext h
  rw [this]
  exact (cd_sqNorm.contDiffAt.inv hz).mul hg.contDiffAt

lemma cd_omega {z : C2} (hz : Real.pi < sqNorm z) (l : Fin 3) (v w : C2) :
    ContDiffAt ℝ ∞ (fun z' => omegaT l z' v w) z := by
  have hpos : 0 < sqNorm z := lt_trans Real.pi_pos hz
  have ht : sqNorm z ≠ 0 := hpos.ne'
  obtain ⟨-, c2, -, c4, c5, c6⟩ := CoeffLeaves.contDiffOn_coeffs
  have hv : ContDiff ℝ ∞ (fun _ : C2 => v) := contDiff_const
  have hw : ContDiff ℝ ∞ (fun _ : C2 => w) := contDiff_const
  have d1 := (cd_dtF hv).contDiffAt (x := z)
  have d2 := (cd_dtF hw).contDiffAt (x := z)
  have s1v := cd_sigma1 hv ht (z := z)
  have s1w := cd_sigma1 hw ht (z := z)
  have s2v := cd_sigma2 hv ht (z := z)
  have s2w := cd_sigma2 hw ht (z := z)
  have s3v := cd_sigma3 hv ht (z := z)
  have s3w := cd_sigma3 hw ht (z := z)
  have ab : ContDiffAt ℝ ∞ (fun z' => abT (sqNorm z') / sqNorm z') z :=
    (cd_coeff c4 hz).div cd_sqNorm.contDiffAt ht
  have bb : ContDiffAt ℝ ∞ (fun z' => bSqT (sqNorm z') / sqNorm z') z :=
    (cd_coeff c2 hz).div cd_sqNorm.contDiffAt ht
  have bc : ContDiffAt ℝ ∞ (fun z' => bcT (sqNorm z') / sqNorm z') z :=
    (cd_coeff c5 hz).div cd_sqNorm.contDiffAt ht
  have cab := cd_coeff c4 hz
  have cbc := cd_coeff c5 hz
  have cca := cd_coeff c6 hz
  have w11 : ∀ {α β : C2 → C2 → ℝ}, ContDiffAt ℝ ∞ (fun z' => α z' v) z →
      ContDiffAt ℝ ∞ (fun z' => β z' w) z → ContDiffAt ℝ ∞ (fun z' => α z' w) z →
      ContDiffAt ℝ ∞ (fun z' => β z' v) z → ContDiffAt ℝ ∞ (fun z' => wedge11 (α z') (β z') v w) z := by
    intro α β h1 h2 h3 h4
    exact (h1.mul h2).sub (h3.mul h4)
  have e1 := w11 (α := dtF) (β := sigma1) d1 s1w d2 s1v
  have e2 := w11 (α := dtF) (β := sigma2) d1 s2w d2 s2v
  have e3 := w11 (α := dtF) (β := sigma3) d1 s3w d2 s3v
  have f23 := w11 (α := sigma2) (β := sigma3) s2v s3w s2w s3v
  have f31 := w11 (α := sigma3) (β := sigma1) s3v s1w s3w s1v
  have f12 := w11 (α := sigma1) (β := sigma2) s1v s2w s1w s2v
  fin_cases l
  · exact (ab.neg.mul e1).sub (cbc.mul f23)
  · exact (bb.neg.mul e2).sub (cca.mul f31)
  · exact (bc.neg.mul e3).sub (cab.mul f12)

theorem contDiffAt_model_of {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (v w : C2) :
    ContDiffAt ℝ 2 (fun z' ↦ WT j z' v w) z ∧ ContDiffAt ℝ 2 (fun z' ↦ gT z' v w) z ∧
      ContDiffAt ℝ 2 (fun z' ↦ xiFlatT j z' w) z := by
  have hpos : 0 < sqNorm z := lt_trans Real.pi_pos hz
  have ht : sqNorm z ≠ 0 := hpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · have : ContDiffAt ℝ ∞ (fun z' ↦ WT j z' v w) z := by
      unfold WT
      exact ContDiffAt.sum fun l _ => (cd_Rz ht j l).mul (cd_omega hz l v w)
    exact this.of_le (by simp)
  · exact (cd_gT (v := fun _ => v) (w := fun _ => w) contDiff_const contDiff_const hz).of_le (by simp)
  · exact (cd_gT (v := Xgen j) (w := fun _ => w) (cd_Xgen j) contDiff_const hz).of_le (by simp)

end EinsteinSmallDiameter.AHClassical.ModelDbAux5
