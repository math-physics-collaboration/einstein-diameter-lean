import EinsteinSmallDiameter.Approx.CurvatureClosedAux3a
import EinsteinSmallDiameter.Approx.CurvatureSmooth
import EinsteinSmallDiameter.Approx.CurvatureClosedAux1

/-!
# `ShellSplitAux3`: smoothness of `c_F ∘ Φ_F(·,0)` off the axes of the other families.
-/

open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace ShellS3
open Construction Nil Assembly.Potentials Curv.CS

/-- axis-free in terms of `y⁴, y⁵` only. -/
def AxisFree (y : H) : Prop := ∀ mn : ℤ × ℤ, ¬ (y.y4 = 2 * mn.1 ∧ y.y5 = 2 * mn.2)

lemma baseUnit_ne_of_axisFree (P : Params) (h23 : P.L2 = P.L3) {y : H} (hy : AxisFree y) (mn : ℤ × ℤ) :
    baseUnit P y ≠ latPt mn := by
  intro h
  have h2 := P.L2_pos
  apply hy mn
  have c0 := congrArg (fun v : E2 => v 0) h
  have c1 := congrArg (fun v : E2 => v 1) h
  simp only [baseUnit, latPt] at c0 c1
  simp [← h23] at c0 c1
  constructor
  · field_simp at c0; linarith
  · field_simp at c1; linarith

lemma contDiffAt_hsigmaRaw_axisFree (P : Params) (h23 : P.L2 = P.L3) (z : E6)
    (hz : AxisFree (toE6.symm z)) :
    ContDiffAt ℝ ∞ (fun w : E6 => hσraw P (toE6.symm w)) z := by
  have hne := baseUnit_ne_of_axisFree P h23 hz
  -- base part
  have hnl : (rectLattice 1 1 : Set E2)ᶜ ∈ nhds (baseUnit P (toE6.symm z)) :=
    CD.compl_rect_mem_nhds hne
  obtain ⟨C, -, -, hG, -⟩ := green1_spec
  have h1 : ContDiffAt ℝ ∞ (fun w : E6 => green1 (baseUnit P (toE6.symm w))) z :=
    (hG.contDiffAt hnl).comp z (contDiff_baseUnit P).contDiffAt
  obtain ⟨s, hs⟩ := (finite_near (baseUnit P (toE6.symm z)) (3 / 8)).exists_finset_coe
  have h3 : ContDiffAt ℝ ∞ (fun w : E6 => ∑' mn : ℤ × ℤ,
      chiB P mn (toE6.symm w) * hCh P (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w))) z := by
    apply contDiffAt_tsum_local' (fun mn w => chiB P mn (toE6.symm w) *
      hCh P (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w))) z s
    · have hop : IsOpen {w' : E6 | ‖baseUnit P (toE6.symm w') - baseUnit P (toE6.symm z)‖ < 1 / 8} :=
        isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const
      filter_upwards [hop.mem_nhds (by simp)] with w hw mn hmn
      have : chiB P mn (toE6.symm w) = 0 := by
        apply CD.chiB_eq_zero_far P h23 mn z w _ hw
        by_contra hlt
        rw [not_le] at hlt
        apply hmn
        have : mn ∈ {mn : ℤ × ℤ | ‖baseUnit P (toE6.symm z) - latPt mn‖ < 3 / 8} := hlt
        rw [← hs] at this; exact_mod_cast this
      simp [this]
    · intro mn
      have hZ := axis_ne P h23 mn (toE6.symm z) (hne mn)
      have hc : ContDiffAt ℝ ∞ (fun w : E6 => hCh P (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w))) z :=
        ContDiffAt.comp (g := hCh P) z (contDiffAt_hCh P hZ) (contDiff_Xarr P (2 * mn.1) (2 * mn.2)).contDiffAt
      exact (contDiffAt_chiB P h23 mn z).mul hc
  have e : (fun w : E6 => hσraw P (toE6.symm w)) = fun w =>
      2 * Scales.ε P * green1 (baseUnit P (toE6.symm w)) + ∑' mn : ℤ × ℤ,
      chiB P mn (toE6.symm w) * hCh P (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) := by
    funext w
    simp only [hσraw, baseUnit, chiB, rhoB, hCh, mul_assoc]
  rw [e]
  exact (contDiffAt_const.mul h1).add h3


/-- (`hσ` is defined with an axis correction; off the axes `hσ = hσraw`.) -/
lemma contDiffAt_hsigma_axisFree (P : Params) (h23 : P.L2 = P.L3) (z : E6)
    (hz : AxisFree (toE6.symm z)) :
    ContDiffAt ℝ ∞ (fun w : E6 => hσ P (toE6.symm w)) z := by
  have hne : ∀ mn : ℤ × ℤ, baseUnit P (toE6.symm z) ≠ latPt mn := baseUnit_ne_of_axisFree P h23 hz
  have hnl : baseUnit P (toE6.symm z) ∉ Assembly.Potentials.rectLattice 1 1 := by
    intro h; obtain ⟨mn, hmn⟩ := (Curv.mem_rect_iff _).1 h; exact hne mn hmn
  have hev : ∀ᶠ w in nhds z, baseUnit P (toE6.symm w) ∉ Assembly.Potentials.rectLattice 1 1 :=
    (contDiff_baseUnit P).continuous.continuousAt.preimage_mem_nhds
      (FormsAuxGreen.isClosed_lat.isOpen_compl.mem_nhds hnl)
  refine (contDiffAt_hsigmaRaw_axisFree P h23 z hz).congr_of_eventuallyEq ?_
  filter_upwards [hev] with w hw
  exact hσ_eq_raw P _ hw

lemma contDiff_phiE (F : Fam) : ContDiff ℝ ∞ (fun w : E6 => toE6 (Phi F (toE6.symm w))) := by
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
  · simp only [Phi, Equiv.Perm.coe_one, id_eq, Equiv.apply_symm_apply]
    exact c i
  · simp only [Phi, Phi3_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6] <;> fun_prop
  · simp only [Phi, Phi1_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6] <;> fun_prop
  · simp only [Phi, Phi2_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6] <;> fun_prop


lemma contDiff_embE3 : ContDiff ℝ ∞ (fun n : Construction.E3 => toE6 (⟨n 0, n 1, n 2, 0, 0, 0⟩ : H)) := by
  rw [contDiff_piLp]
  intro i
  have c : ∀ i : Fin 3, ContDiff ℝ ∞ (fun z : Construction.E3 => z i) := fun i =>
    (EuclideanSpace.proj i : Construction.E3 →L[ℝ] ℝ).contDiff
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5] <;> fun_prop

/-- **Smoothness of `c_F ∘ Φ_F(·,0)` off the axes of the other families.**
`n ↦ c_F(Φ_F(n,0))` is smooth near every `n` for which each `Φ_{F'}⁻¹Φ_F(n,0)`, `F' ≠ F`, is off the
axes `(y⁴,y⁵) ∈ (2ℤ)²` of the family `σ`. -/
theorem cF_contDiffAt_of_axisFree (P : Params) (h23 : P.L2 = P.L3) (F : Fam) (n : Construction.E3)
    (hn : ∀ F' ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F,
      AxisFree ((Phi F')⁻¹ (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩))) :
    ContDiffAt ℝ ∞ (fun n' : Construction.E3 => cF P F (Phi F ⟨n' 0, n' 1, n' 2, 0, 0, 0⟩)) n := by
  unfold cF
  refine contDiffAt_const.add (ContDiffAt.sum fun F' hF' => ?_)
  have hz : AxisFree (toE6.symm (CD.psiE F' (toE6 (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩)))) := by
    simpa [CD.psiE] using hn F' hF'
  have h1 := contDiffAt_hsigma_axisFree P h23 _ hz
  have hg0 : ContDiff ℝ ∞ (fun n' : Construction.E3 => toE6 (Phi F ⟨n' 0, n' 1, n' 2, 0, 0, 0⟩)) := by
    have := (contDiff_phiE F).comp contDiff_embE3
    convert this using 1
    funext n'
    simp
  have hg := (CD.contDiff_psiE F').comp hg0
  have h2 := ContDiffAt.comp (g := fun w : E6 => hσ P (toE6.symm w)) n h1 hg.contDiffAt
  convert h2 using 1
  funext n'
  simp [hF, CD.psiE]

end ShellS3
end Curv
end Approx
end EinsteinSmallDiameter
