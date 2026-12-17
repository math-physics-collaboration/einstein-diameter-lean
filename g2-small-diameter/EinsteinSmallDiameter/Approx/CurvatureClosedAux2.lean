import EinsteinSmallDiameter.Approx.CurvatureClosedAux1
import EinsteinSmallDiameter.Approx.CurvatureClosedAux7b

/-!
# Assembly of `gsigma_dform` from the sub-lemmas of `CurvatureClosedAux.lean`

`bulkF`, local finite splitting of `Gsigma` into the bulk part plus finitely many `GTerm`s near any point,
`gsigma_dform_reg` (closedness off the axes, from `extDeriv_bulk`, `extDeriv_GTerm`, `lapT_total`), and
`gsigma_dform_aux` (all points off the planes, by continuity from the axis-free points, which are dense).
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CD
open Construction Nil Assembly.Potentials Curv.CS Filter

/-- The "bulk" part of `Gsigma` for a function `f`: `−⋆_⊥ df + 2m̃ f κ`, as a form on `E6`. -/
noncomputable def bulkF (P : Params) (f : H → ℝ) (w : E6) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  -starPerp P (toE6.symm w) (dH f (toE6.symm w)) +
    (2 * Scales.mt P * f (toE6.symm w)) • kappa P (toE6.symm w)

lemma contDiffAt_bulkF (P : Params) {f : H → ℝ} {z : E6} (hf : ContDiffAt ℝ ∞ (f ∘ toE6.symm) z) :
    ContDiffAt ℝ ∞ (bulkF P f) z :=
  (contDiffAt_starPerp P (contDiffAt_dH hf)).neg.add
    ((contDiffAt_const.mul hf).smul (contDiffAt_kappa P z))

lemma contDiffAt_GTerm (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (z : E6)
    (hz : ¬ ((toE6.symm z).y4 = 2 * mn.1 ∧ (toE6.symm z).y5 = 2 * mn.2 ∧
      ∃ j : ℤ, (toE6.symm z).y6 = 2 * j)) :
    ContDiffAt ℝ ∞ (fun w : E6 => GTerm P mn (toE6.symm w)) z := by
  have hnc := Xarr_notMem_charges P mn (toE6.symm z) hz
  exact (((contDiffAt_term_a P h23 mn hnc).neg).sub (contDiffAt_term_b P h23 mn z)).sub
    (contDiffAt_term_c P h23 mn z)

lemma gsigma_eventually_split (P : Params) (z : E6) (s : Finset (ℤ × ℤ))
    (hs : ∀ᶠ w in 𝓝 z, ∀ mn, mn ∉ s → GTerm P mn (toE6.symm w) = 0) :
    (fun w : E6 => Gsigma P (toE6.symm w)) =ᶠ[𝓝 z]
      fun w => bulkF P (hbarReg P) w + ∑ mn ∈ s, GTerm P mn (toE6.symm w) := by
  filter_upwards [hs] with w hw
  have : ∑' mn : ℤ × ℤ, GTerm P mn (toE6.symm w) = ∑ mn ∈ s, GTerm P mn (toE6.symm w) :=
    tsum_eq_sum hw
  rw [← this]
  rfl

lemma extDeriv_sum_fin {ι : Type*} (s : Finset ι) (om : ι → E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ) (z : E6)
    (h : ∀ i ∈ s, DifferentiableAt ℝ (om i) z) :
    extDeriv (fun w => ∑ i ∈ s, om i w) z = ∑ i ∈ s, extDeriv (om i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun (ContinuousAlternatingMap.extDeriv_const (0 : E6 [⋀^Fin 2]→L[ℝ] ℝ)) z
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 : DifferentiableAt ℝ (fun w => ∑ i ∈ s, om i w) z :=
      DifferentiableAt.fun_sum (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [extDeriv_fun_add h1 h2, ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

lemma dirD_eq_zero_of_invariant {F : E6 → ℝ} (hF : Differentiable ℝ F) (j : Fin 6)
    (h : ∀ (w : E6) (t : ℝ), F (w + t • EuclideanSpace.single j (1 : ℝ)) = F w) (w : E6) :
    fderiv ℝ F w (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  have hg : HasDerivAt (fun t : ℝ => w + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add w
  have hF' : HasFDerivAt F (fderiv ℝ F w) (w + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    simpa using (hF w).hasFDerivAt
  have h1 := hF'.comp_hasDerivAt (0 : ℝ) hg
  have h2 : HasDerivAt (F ∘ fun t : ℝ => w + t • EuclideanSpace.single j (1 : ℝ)) 0 0 := by
    have : (F ∘ fun t : ℝ => w + t • EuclideanSpace.single j (1 : ℝ)) = fun _ => F w := funext fun t => h w t
    rw [this]; exact hasDerivAt_const _ _
  exact h1.unique h2

lemma isBaseFn_hbarReg (P : Params) : IsBaseFn (hbarReg P) := by
  intro w j h3 h4
  unfold dirD
  apply dirD_eq_zero_of_invariant ((hbarReg_contDiff P).differentiable (by simp)) j _ w
  intro w t
  have e3 : (w + t • EuclideanSpace.single j (1 : ℝ)) 3 = w 3 := by simp [Ne.symm h3]
  have e4 : (w + t • EuclideanSpace.single j (1 : ℝ)) 4 = w 4 := by simp [Ne.symm h4]
  simp only [Function.comp]
  unfold hbarReg baseUnit
  simp only [toE6_symm_y4, toE6_symm_y5, e3, e4]

lemma notMem_plane_of_axisFree (P : Params) (h23 : P.L2 = P.L3) (y : H) (hax : ∀ mn : ℤ × ℤ, baseUnit P y ≠ latPt mn)
    (mn : ℤ × ℤ) : ¬ (y.y4 = 2 * mn.1 ∧ y.y5 = 2 * mn.2 ∧ ∃ j : ℤ, y.y6 = 2 * j) := by
  rintro ⟨h4, h5, -⟩
  apply hax mn
  have h2 := P.L2_pos
  ext i
  fin_cases i
  · simp [baseUnit, latPt, h4]; field_simp
  · simp [baseUnit, latPt, h5, ← h23]; field_simp

/-- **Closedness at a point off the axes** (and hence off the planes of `σ`). -/
theorem gsigma_dform_reg (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (z : E6)
    (hax : ∀ mn : ℤ × ℤ, baseUnit P (toE6.symm z) ≠ latPt mn) :
    extDeriv (fun w : E6 => Gsigma P (toE6.symm w)) z = (10 * Scales.mt P ^ 2) • e3 P (toE6.symm z) 3 4 5 := by
  obtain ⟨s, hs⟩ := exists_finset_split P h23 z
  have hnc := notMem_plane_of_axisFree P h23 (toE6.symm z) hax
  have hev := gsigma_eventually_split P z s (hs.mono fun w hw mn hmn => (hw mn hmn).2)
  rw [hev.extDeriv_eq]
  have hbd : DifferentiableAt ℝ (bulkF P (hbarReg P)) z :=
    (contDiffAt_bulkF P ((hbarReg_contDiff P).contDiffAt)).differentiableAt (by simp)
  have hsum := extDeriv_sum_fin s (fun mn w => GTerm P mn (toE6.symm w)) z
    (fun mn _ => (contDiffAt_GTerm P h23 mn z (hnc mn)).differentiableAt (by simp))
  rw [extDeriv_fun_add hbd (DifferentiableAt.fun_sum fun mn _ =>
    (contDiffAt_GTerm P h23 mn z (hnc mn)).differentiableAt (by simp)), hsum]
  have hb := extDeriv_bulk P (hbarReg P) (hbarReg_contDiff P) (isBaseFn_hbarReg P) (toE6.symm z)
  simp only [Equiv.apply_symm_apply] at hb
  have hbulk : extDeriv (bulkF P (hbarReg P)) z = (-lapT P (hbarReg P) (toE6.symm z)) • e456' P (toE6.symm z) := hb
  have hg : ∀ mn ∈ s, extDeriv (fun w : E6 => GTerm P mn (toE6.symm w)) z =
      (-lapT P (fun y => chiB P mn y * ellB P mn y) (toE6.symm z)) • e456' P (toE6.symm z) := by
    intro mn _
    have := extDeriv_GTerm P h23 mn (toE6.symm z) (hax mn) (hnc mn)
    simpa using this
  rw [hbulk, Finset.sum_congr rfl hg, ← Finset.sum_smul, ← add_smul]
  have htot := lapT_total P h23 hgs (toE6.symm z) hax
  have htsum : ∑' mn : ℤ × ℤ, lapT P (fun y => chiB P mn y * ellB P mn y) (toE6.symm z) =
      ∑ mn ∈ s, lapT P (fun y => chiB P mn y * ellB P mn y) (toE6.symm z) := by
    apply tsum_eq_sum
    intro mn hmn
    apply lapT_eq_zero_of_eventually
    simp only [Equiv.apply_symm_apply]
    filter_upwards [hs] with w hw
    simp [(hw mn hmn).1]
  rw [htsum] at htot
  have : -lapT P (hbarReg P) (toE6.symm z) + ∑ mn ∈ s, -lapT P (fun y => chiB P mn y * ellB P mn y) (toE6.symm z) =
      10 * Scales.mt P ^ 2 := by
    rw [Finset.sum_neg_distrib]; linarith
  rw [this]
  rfl


lemma contDiffAt_e3 (P : Params) (a b c : Fin 6) (z : E6) :
    ContDiffAt ℝ ∞ (fun w : E6 => e3 P (toE6.symm w) a b c) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : E6 => al1 (eLin P (toE6.symm w) a)) z :=
    contDiff_al1.contDiffAt.comp z (contDiff_eLin P a).contDiffAt
  have := ContDiffAt.pairedWedge (μ := fun _ : E6 => ContinuousLinearMap.mul ℝ ℝ) contDiffAt_const h1
    (contDiffAt_e2 P b c z)
  simpa only [e3, ContinuousAlternatingMap.wedge_def] using this

lemma exists_shift_not_int (a δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧ ∀ m : ℤ, (a + t) / 2 ≠ m := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨m1, hm1⟩ := hcon δ h0 le_rfl
  obtain ⟨m2, hm2⟩ := hcon (δ / 2) (by positivity) (by linarith)
  have hd : ((m1 - m2 : ℤ) : ℝ) = δ / 4 := by push_cast; linarith
  have hpos : (0 : ℝ) < ((m1 - m2 : ℤ) : ℝ) := by rw [hd]; positivity
  have hlt : ((m1 - m2 : ℤ) : ℝ) < 1 := by rw [hd]; linarith
  have h3 : (0 : ℤ) < m1 - m2 := by exact_mod_cast hpos
  have h4 : m1 - m2 < (1 : ℤ) := by exact_mod_cast hlt
  omega

/-- Points off all axes are dense. -/
lemma axisFree_mem_closure (P : Params) (z : E6) :
    z ∈ closure {w : E6 | ∀ mn : ℤ × ℤ, baseUnit P (toE6.symm w) ≠ latPt mn} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht0, htδ, ht⟩ := exists_shift_not_int (z 3) (min ε 1 / 2) (by positivity)
    (by have := min_le_right ε 1; linarith)
  refine ⟨z + t • EuclideanSpace.single (3 : Fin 6) (1 : ℝ), ?_, ?_⟩
  · intro mn hmn
    apply ht mn.1
    have h := congrArg (fun v : E2 => v 0) hmn
    have h2 := P.L2_pos
    simp [baseUnit, latPt] at h
    field_simp at h
    linarith
  · rw [dist_eq_norm]
    rw [sub_add_cancel_left, norm_neg, norm_smul]
    simp [abs_of_pos ht0]
    have := min_le_left ε 1
    linarith

lemma continuousAt_extDeriv_of_contDiffAt {om : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ} {z : E6}
    (h : ContDiffAt ℝ ∞ om z) : ContinuousAt (extDeriv om) z := by
  have hle : ((0 : WithTop ℕ∞) + 1 ≤ ∞) := by simp
  exact (TauCeti.contDiffAt_extDeriv (𝕜 := ℝ) (r := 0) (p := ∞) h hle).continuousAt

theorem gsigma_dform_aux (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (z : E6)
    (hz : ∀ mn : ℤ × ℤ, ¬ ((toE6.symm z).y4 = 2 * mn.1 ∧ (toE6.symm z).y5 = 2 * mn.2 ∧
      ∃ j : ℤ, (toE6.symm z).y6 = 2 * j)) :
    extDeriv (fun w : E6 => Gsigma P (toE6.symm w)) z = (10 * Scales.mt P ^ 2) • e3 P (toE6.symm z) 3 4 5 := by
  have hcont : ContinuousAt (fun w : E6 => extDeriv (fun w : E6 => Gsigma P (toE6.symm w)) w -
      (10 * Scales.mt P ^ 2) • e3 P (toE6.symm w) 3 4 5) z := by
    have h1 : ContinuousAt (fun w : E6 => extDeriv (fun w : E6 => Gsigma P (toE6.symm w)) w) z :=
      continuousAt_extDeriv_of_contDiffAt (contDiffAt_Gsigma P h23 z hz)
    have h2 : ContinuousAt (fun w : E6 => (10 * Scales.mt P ^ 2) • e3 P (toE6.symm w) 3 4 5) z :=
      ((contDiffAt_e3 P 3 4 5 z).const_smul (10 * Scales.mt P ^ 2)).continuousAt
    exact h1.sub h2
  have hzero : ∀ w ∈ {w : E6 | ∀ mn : ℤ × ℤ, baseUnit P (toE6.symm w) ≠ latPt mn},
      extDeriv (fun w : E6 => Gsigma P (toE6.symm w)) w -
        (10 * Scales.mt P ^ 2) • e3 P (toE6.symm w) 3 4 5 = 0 := fun w hw => by
    rw [gsigma_dform_reg P h23 hgs w hw, sub_self]
  have hcl := axisFree_mem_closure P z
  have : extDeriv (fun w : E6 => Gsigma P (toE6.symm w)) z -
        (10 * Scales.mt P ^ 2) • e3 P (toE6.symm z) 3 4 5 = 0 := by
    have hne : (𝓝[{w : E6 | ∀ mn : ℤ × ℤ, baseUnit P (toE6.symm w) ≠ latPt mn}] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl
    have t1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {w : E6 | ∀ mn : ℤ × ℤ, baseUnit P (toE6.symm w) ≠ latPt mn}))
    have t2 : Tendsto (fun w : E6 => extDeriv (fun w : E6 => Gsigma P (toE6.symm w)) w -
        (10 * Scales.mt P ^ 2) • e3 P (toE6.symm w) 3 4 5)
        (𝓝[{w : E6 | ∀ mn : ℤ × ℤ, baseUnit P (toE6.symm w) ≠ latPt mn}] z) (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (hzero w hw).symm)
    exact tendsto_nhds_unique t1 t2
  exact sub_eq_zero.mp this

end CD
end Curv
end Approx
end EinsteinSmallDiameter
