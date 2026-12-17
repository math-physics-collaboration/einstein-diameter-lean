import EinsteinSmallDiameter.Approx.AtlasEndRawAux5

/-!
# Phi1RefReadingEnd5: jets of the model coefficients `V(x)`, `α_i(x)` along the end chart
`x(w) = x₀ + κ ghX3 w`; rescaling by `r = |x₀|`: `y(w) = x(w)/r` lies in the compact set `u1KG`, `α_i(r y) = r⁻¹ α_i(y)`
(homogeneity of the Hopf section, `u1_hopf_smulG`), so `JB 3` bounds on the unit ball hold with universal constants.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem jb_clm_ball4G {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E4 →L[ℝ] F) :
    JB 3 (ball (0 : E4) 1) (fun p ↦ L p) ‖L‖ := by
  have h1 : JB 2 (ball (0 : E4) 1) (_root_.fderiv ℝ (fun p : E4 ↦ L p)) ‖L‖ := by
    have : (_root_.fderiv ℝ (fun p : E4 ↦ L p)) = fun _ ↦ L := funext fun x ↦ L.fderiv
    rw [this]
    exact JB.const _ L
  have h2 := JB.of_fderiv (n := 2) isOpen_ball (f := fun p : E4 ↦ L p) (c := ‖L‖) (c₀ := ‖L‖)
    (L.contDiff.contDiffOn) (fun x hx ↦ by
      have : ‖x‖ < 1 := by simpa using hx
      calc ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
        _ ≤ ‖L‖ * 1 := by gcongr
        _ = ‖L‖ := mul_one _) h1
  simpa using h2

theorem jb_affine4G {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F) (L : E4 →L[ℝ] F) :
    JB 3 (ball (0 : E4) 1) (fun p ↦ a + L p) (‖a‖ + ‖L‖) :=
  JB.add isOpen_ball (JB.const _ a) (jb_clm_ball4G L)

theorem theta_homogG (c : ℝ) (hc : 0 < c) (z v : C2) : theta (c • z) (c⁻¹ • v) = (c ^ 2)⁻¹ * theta z v := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hs : sqNorm (c • z) = c ^ 2 * sqNorm z := by
    simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  have hn : (conj (c • z).1 * (c⁻¹ • v).1 + conj (c • z).2 * (c⁻¹ • v).2) =
      conj z.1 * v.1 + conj z.2 * v.2 := by
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    field_simp
  unfold theta
  rw [hn, hs]
  by_cases h0 : sqNorm z = 0
  · simp [h0]
  · field_simp

theorem u1V_smulG (north : Bool) (r : ℝ) (hr : 0 < r) {y : E3} (hy : y ∈ u1VG north) : r • y ∈ u1VG north := by
  have hn : ‖r • y‖ = r * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hc : (r • y) 2 = r * y 2 := by simp
  cases north
  · simp only [u1VG, Bool.false_eq_true, if_false, Set.mem_setOf_eq] at hy ⊢
    rw [hn, hc]; nlinarith
  · simp only [u1VG, if_true, Set.mem_setOf_eq] at hy ⊢
    rw [hn, hc]; nlinarith

theorem sqNorm_hopfG (north : Bool) {y : E3} (hy : y ∈ u1VG north) : sqNorm (ghHopf north y) = ‖y‖ := by
  have hc : if north then 0 < ‖y‖ + y 2 else 0 < ‖y‖ - y 2 := hy
  have := (u1_ghZ_specG north y 0 hc).1
  simpa [ghZ] using this

theorem u1V_posG (north : Bool) {y : E3} (hy : y ∈ u1VG north) : 0 < ‖y‖ := by
  have hc : if north then 0 < ‖y‖ + y 2 else 0 < ‖y‖ - y 2 := hy
  have h2 := u1_x2_leG y
  have := abs_le.1 h2
  split_ifs at hc <;> linarith [this.1, this.2]

theorem hopf_differentiableAtG (north : Bool) {y : E3} (hy : y ∈ u1VG north) :
    DifferentiableAt ℝ (ghHopf north) y :=
  ((u1_hopf_contDiffOnG north).contDiffAt ((u1V_openG north).mem_nhds hy)).differentiableAt (by simp)

theorem alphaF_smulG (north : Bool) (r : ℝ) (hr : 0 < r) {y : E3} (hy : y ∈ u1VG north) (i : Fin 3) :
    alphaFG north (r • y) i = r⁻¹ * alphaFG north y i := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hry := u1V_smulG north r hr hy
  have hD1 := hopf_differentiableAtG north hy
  have hD2 := hopf_differentiableAtG north hry
  have e1 : (fun z : E3 ↦ ghHopf north (r • z)) = fun z ↦ (Real.sqrt r) • ghHopf north z :=
    funext (u1_hopf_smulG north r hr)
  have h1 : HasFDerivAt (fun z : E3 ↦ ghHopf north (r • z))
      ((_root_.fderiv ℝ (ghHopf north) (r • y)).comp (r • ContinuousLinearMap.id ℝ E3)) y := by
    have hs : HasFDerivAt (fun z : E3 ↦ r • z) (r • ContinuousLinearMap.id ℝ E3) y :=
      (hasFDerivAt_id y).const_smul r
    exact hD2.hasFDerivAt.comp y hs
  have h2 : HasFDerivAt (fun z : E3 ↦ (Real.sqrt r) • ghHopf north z)
      ((Real.sqrt r) • _root_.fderiv ℝ (ghHopf north) y) y := hD1.hasFDerivAt.const_smul (Real.sqrt r)
  rw [e1] at h1
  have h3 := h1.unique h2
  have h4 : _root_.fderiv ℝ (ghHopf north) (r • y) (EuclideanSpace.single i 1) =
      (Real.sqrt r)⁻¹ • _root_.fderiv ℝ (ghHopf north) y (EuclideanSpace.single i 1) := by
    have h5 := congrArg (fun L => L (r⁻¹ • (EuclideanSpace.single i 1 : E3))) h3
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_smul] at h5
    rw [inv_mul_cancel₀ hr.ne', one_smul] at h5
    rw [h5]
    congr 1
    calc r⁻¹ * Real.sqrt r = (Real.sqrt r * Real.sqrt r)⁻¹ * Real.sqrt r := by rw [Real.mul_self_sqrt hr.le]
      _ = (Real.sqrt r)⁻¹ := by field_simp
  unfold alphaFG
  rw [u1_hopf_smulG north r hr, h4, theta_homogG _ hsr, hsq]

theorem alphaF_contDiffOnG (north : Bool) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun y ↦ alphaFG north y i) (u1VG north) := by
  have hh := u1_hopf_contDiffOnG north
  have hDh : ContDiffOn ℝ ∞ (fun y ↦ _root_.fderiv ℝ (ghHopf north) y) (u1VG north) :=
    hh.fderiv_of_isOpen (u1V_openG north) (by simp)
  have hDe : ContDiffOn ℝ ∞ (fun y ↦ _root_.fderiv ℝ (ghHopf north) y (EuclideanSpace.single i 1)) (u1VG north) :=
    hDh.clm_apply contDiffOn_const
  have e : (fun y ↦ alphaFG north y i) = fun y ↦ ∑ a : Fin 4,
      ucoord a (_root_.fderiv ℝ (ghHopf north) y (EuclideanSpace.single i 1)) * theta (ghHopf north y) (basis a) := by
    funext y; unfold alphaFG; exact theta_expand _ _
  rw [e]
  refine ContDiffOn.sum fun a _ ↦ ?_
  refine ContDiffOn.mul ((ucoordCLM a).contDiff.comp_contDiffOn hDe |>.congr fun y _ ↦ by
    simp [ucoordCLM_apply]) ?_
  have hT : ContDiffOn ℝ ∞ (fun y ↦ Tent 3 a (ghHopf north y)) (u1VG north) := by
    intro y hy
    have hpos : 0 < sqNorm (ghHopf north y) := by rw [sqNorm_hopfG north hy]; exact u1V_posG north hy
    exact (Tent_contDiffAt 3 a _ hpos).comp_contDiffWithinAt y (hh y hy)
  refine hT.congr fun y hy ↦ ?_
  have hpos : 0 < sqNorm (ghHopf north y) := by rw [sqNorm_hopfG north hy]; exact u1V_posG north hy
  exact (show theta (ghHopf north y) (basis a) = jacTm (ghHopf north y) 3 a from rfl).trans
    (jacTm_eq_Tent _ hpos 3 a)

end Phi1RR2
end Approx
end EinsteinSmallDiameter
