import EinsteinSmallDiameter.Approx.CurvatureClosedAux2

/-!
# Transport maps `Φ_F⁻¹` in the chart and `F₀` smooth (split off `CurvatureClosedAux3`)
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CD
open Construction Nil Assembly.Potentials Curv.CS Filter

lemma phi3_inv_apply (y : H) : (Phi3)⁻¹ y = Phi3inv y := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (Phi3_inv y).symm
lemma phi1_inv_apply (y : H) : (Phi1)⁻¹ y = Phi1inv y := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (Phi1_inv y).symm
lemma phi2_inv_apply (y : H) : (Phi2)⁻¹ y = Phi2inv y := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (Phi2_inv y).symm

/-- `Φ_F⁻¹` in the chart `toE6`. -/
noncomputable def psiE (F : Fam) : E6 → E6 := fun w => toE6 ((Phi F)⁻¹ (toE6.symm w))

lemma contDiff_psiE (F : Fam) : ContDiff ℝ ∞ (psiE F) := by
  have c : ∀ i : Fin 6, ContDiff ℝ ∞ (fun z : E6 => z i) := fun i => contDiff_coord i
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  have c3 := c 3
  have c4 := c 4
  have c5 := c 5
  rw [contDiff_piLp]
  intro i
  cases F
  · simp only [psiE, Phi, inv_one, Equiv.Perm.coe_one, id_eq, Equiv.apply_symm_apply]
    exact c i
  · simp only [psiE, Phi, phi3_inv_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5, Phi3inv, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6] <;> fun_prop
  · simp only [psiE, Phi, phi1_inv_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5, Phi1inv, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6] <;> fun_prop
  · simp only [psiE, Phi, phi2_inv_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5, Phi2inv, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6] <;> fun_prop


lemma notMem_imp (y : H) (hy : y ∉ planeSigma) :
    ∀ mn : ℤ × ℤ, ¬ (y.y4 = 2 * mn.1 ∧ y.y5 = 2 * mn.2 ∧ ∃ j : ℤ, y.y6 = 2 * j) := by
  rintro mn ⟨h4, h5, j, h6⟩
  apply hy
  refine ⟨2 * mn.1, 2 * mn.2, 2 * j, ⟨by omega, by omega, by omega⟩, ?_⟩
  simp only [plane, Set.mem_ofPred_eq]
  push_cast
  exact ⟨h4, h5, h6⟩

/-- `Φ_F⁻¹` maps `H°` into the complement of the planes of `σ` (`lem_planes_a`). -/
lemma phi_inv_notMem (F : Fam) (y : H) (hy : y ∈ Hcirc) : (Phi F)⁻¹ y ∉ planeSigma := by
  rintro ⟨a, b, c, hp, hmem⟩
  apply hy
  have hP : Phi F '' plane Fam.F0 a b c ∈ {P | ∃ a b c : ℤ, F.par a b c ∧ P = plane F a b c} := by
    rw [← lem_planes_a F]; exact ⟨plane Fam.F0 a b c, ⟨a, b, c, hp, rfl⟩, rfl⟩
  obtain ⟨a', b', c', hp', hP'⟩ := hP
  refine ⟨F, a', b', c', hp', ?_⟩
  rw [← hP']
  exact ⟨_, hmem, by simp⟩

lemma contDiffAt_F0 (P : Params) (z : E6) : ContDiffAt ℝ ∞ (fun w : E6 => F0 P (toE6.symm w)) z := by
  unfold F0
  exact ((((contDiffAt_e2 P 0 5 z).const_smul (5 : ℝ)).sub ((contDiffAt_e2 P 1 3 z).const_smul (3 : ℝ))).add
    ((contDiffAt_e2 P 2 4 z).const_smul (3 : ℝ))).const_smul (Scales.mt P)

end CD
end Curv
end Approx
end EinsteinSmallDiameter
