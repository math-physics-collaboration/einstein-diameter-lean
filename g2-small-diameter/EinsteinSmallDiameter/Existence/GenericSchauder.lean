import EinsteinSmallDiameter.G2.E7Basic
import EinsteinSmallDiameter.Existence.GenericSchauderAux
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Generic statement for the existence theorem: componentwise interior Schauder estimate

-/

open MeasureTheory Metric Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

/-- `ℝ⁷` as `EuclideanSpace ℝ (Fin 7)` (with its Lebesgue measure); `E7` has no measure instance. -/
local notation "R7" => EuclideanSpace ℝ (Fin 7)

/-! A statement testing the weak
equation against `ContDiff ℝ ⊤ ψ` would be vacuous: `⊤ = ω` means real-analytic, so the only compactly
supported test function is zero. The versions below are:
`interior_schauder_diagonal_system_symm` (symmetric coefficients) or
`interior_schauder_diagonal_system'` (bilinear bound). -/

section Primed

open TopologicalSpace TauCeti TauCeti.PDE TauCeti.MeasureTheory
open scoped Distributions Gradient InnerProductSpace Matrix ContDiff

/-- **Node U1.** Two points:
(1) the test functions are `C^∞` (`ContDiff ℝ ∞`), not `ContDiff ℝ ⊤`, where `⊤ = ω` means
real-analytic, so that a weak-equation hypothesis with `ContDiff ℝ ⊤` test functions would be vacuous
(compactly supported analytic functions on `ℝ⁷` vanish);
(2) the ellipticity hypothesis gives, besides the lower bound `lam |ξ|² ≤ ξᵀ a ξ`, the bound
`|ηᵀ a ξ| ≤ Lam |η| |ξ|` for the bilinear form (the library's `UniformlyEllipticOn`), instead of
only the upper bound `ξᵀ a ξ ≤ Lam |ξ|²` for the quadratic form.  For symmetric `a` the two
upper bounds are equivalent.
Proof: Tau Ceti's scalar estimate applied to the components `⟪e_c, u⟫` (see
`SchauderAux.scalar_bridge`) and reassembled with `SchauderAux.norm_le_sum_grad`. -/
theorem interior_schauder_diagonal_system' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam M : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : R7 → Matrix (Fin 7) (Fin 7) ℝ} {G : R7 → Fin 7 → F} {f : R7 → F}
      {u : R7 → F} {x₀ : R7} {r ρ' : ℝ} {Ka KG MG Mf Mu : ℝ≥0},
      0 < r → 2 * r < ρ' → ContDiffOn ℝ 1 u (ball x₀ ρ') →
      (∀ x ∈ ball x₀ (2 * r),
        (∀ ξ : Fin 7 → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) ∧
        ∀ η ξ : R7, |∑ i, ∑ j, a x i j * η i * ξ j| ≤ Lam * ‖η‖ * ‖ξ‖) →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ (2 * r))) →
      (Ka : ℝ) * r ^ (α : ℝ) ≤ M →
      HolderOnWith KG α G (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), ‖G x‖ ≤ MG) →
      ContinuousOn f (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), ‖f x‖ ≤ Mf) →
      (∀ x ∈ ball x₀ (2 * r), ‖u x‖ ≤ Mu) →
      (∀ ψ : R7 → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x₀ (2 * r) →
        ∫ x, ∑ i, ∑ j, a x i j * ⟪fderiv ℝ u x (EuclideanSpace.single j 1), fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ =
          ∫ x, ((∑ i, ⟪G x i, fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ) + ⟪f x, ψ x⟫_ℝ)) →
      HolderOnWith (C * (Mu * r ^ (-(1 + (α : ℝ))) + MG * r ^ (-(α : ℝ)) + KG +
          Mf * r ^ (1 - (α : ℝ)))).toNNReal α (fderiv ℝ u) (ball x₀ r) ∧
        ∀ x ∈ ball x₀ r, ‖fderiv ℝ u x‖ ≤ C * (Mu / r + MG + KG * r ^ (α : ℝ) + Mf * r) := by
  classical
  obtain ⟨C₁, hC₁, H⟩ := SchauderAux.scalar_bridge hα hα1 (lam := lam) (Lam := Lam) (M := 49 * M)
  let e := stdOrthonormalBasis ℝ F
  refine ⟨7 * (Module.finrank ℝ F : ℝ) * C₁, by positivity, ?_⟩
  intro a G f u x₀ r ρ' Ka KG MG Mf Mu hr hρ hu hell hHa hKa hHG hGb hf hfb hub hweak
  have hr2 : (0 : ℝ) < 2 * r := by linarith
  have hell' := SchauderAux.uniformlyEllipticOn_of_coord hr2 hlam hell
  have hKa' : HolderOnWith (49 * Ka) α (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)) := by
    refine SchauderAux.holderOnWith_of_dist_le fun x hx y hy => ?_
    rw [dist_eq_norm]
    refine (SchauderAux.norm_matrixBilinearForm_sub_le _ _).trans ?_
    calc ∑ i, ∑ j, |a x i j - a y i j|
        ≤ ∑ i : Fin 7, ∑ j : Fin 7, (Ka : ℝ) * dist x y ^ (α : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            have := SchauderAux.holderOnWith_dist_le (hHa i j) hx hy
            rwa [Real.dist_eq] at this
      _ = ((49 * Ka : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hM' : ((49 * Ka : ℝ≥0) : ℝ) * r ^ (α : ℝ) ≤ 49 * M := by
    push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKa (by norm_num)
  have hcomp : ∀ c, HolderOnWith (C₁ * ((Mu : ℝ) * r ^ (-(1 + (α : ℝ))) + ((7 * KG : ℝ≥0) : ℝ) +
        (Mf : ℝ) * r ^ (1 - (α : ℝ)))).toNNReal α
        (fun x => ∇ (fun y => ⟪e c, u y⟫_ℝ) x) (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, ‖∇ (fun y => ⟪e c, u y⟫_ℝ) x‖ ≤
        C₁ * ((Mu : ℝ) / r + ((7 * KG : ℝ≥0) : ℝ) * r ^ (α : ℝ) + (Mf : ℝ) * r) := by
    intro c
    have hec : ‖e c‖ = 1 := e.orthonormal.1 c
    have hv : ContDiffOn ℝ 1 (fun y => ⟪e c, u y⟫_ℝ) (ball x₀ ρ') := by
      have := (innerSL ℝ (e c)).contDiff.comp_contDiffOn hu
      simpa [Function.comp_def] using this
    have hG' : HolderOnWith (7 * KG) α
        (fun x => (WithLp.toLp 2 fun i => ⟪e c, G x i⟫_ℝ : R7)) (ball x₀ (2 * r)) := by
      refine SchauderAux.holderOnWith_of_dist_le fun x hx y hy => ?_
      rw [dist_eq_norm]
      refine (SchauderAux.norm_euclid_le_sum_abs _).trans ?_
      have hd := SchauderAux.holderOnWith_dist_le hHG hx hy
      calc ∑ i, |((WithLp.toLp 2 fun i => ⟪e c, G x i⟫_ℝ : R7) -
              (WithLp.toLp 2 fun i => ⟪e c, G y i⟫_ℝ : R7)) i|
          ≤ ∑ i : Fin 7, (KG : ℝ) * dist x y ^ (α : ℝ) := Finset.sum_le_sum fun i _ => by
            have h1 : |((WithLp.toLp 2 fun i => ⟪e c, G x i⟫_ℝ : R7) -
              (WithLp.toLp 2 fun i => ⟪e c, G y i⟫_ℝ : R7)) i| ≤ dist (G x i) (G y i) := by
              simp only [PiLp.sub_apply]
              rw [← inner_sub_right]
              refine (abs_real_inner_le_norm _ _).trans ?_
              rw [hec, one_mul, ← dist_eq_norm]
            exact h1.trans ((dist_le_pi_dist (G x) (G y) i).trans hd)
        _ = ((7 * KG : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have hf' : ContinuousOn (fun x => ⟪e c, f x⟫_ℝ) (ball x₀ (2 * r)) :=
      continuousOn_const.inner hf
    have hfb' : ∀ x ∈ ball x₀ (2 * r), ‖⟪e c, f x⟫_ℝ‖ ≤ Mf := fun x hx => by
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hec, one_mul]; exact hfb x hx
    have hvb' : ∀ x ∈ ball x₀ (2 * r), ‖⟪e c, u x⟫_ℝ‖ ≤ Mu := fun x hx => by
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hec, one_mul]; exact hub x hx
    have hweak' : ∀ φ : 𝓓((⟨ball x₀ (2 * r), isOpen_ball⟩ : Opens R7), ℝ),
        ∫ x, matrixBilinearForm (a x) (∇ (φ : R7 → ℝ) x) (∇ (fun y => ⟪e c, u y⟫_ℝ) x) =
          ∫ x, (⟪(WithLp.toLp 2 fun i => ⟪e c, G x i⟫_ℝ : R7), ∇ (φ : R7 → ℝ) x⟫_ℝ +
            ⟪e c, f x⟫_ℝ * φ x) := by
      intro φ
      have hφs : tsupport (φ : R7 → ℝ) ⊆ ball x₀ (2 * r) := φ.tsupport_subset
      have hψ1 : ContDiff ℝ ∞ (fun x => (φ : R7 → ℝ) x • e c) := φ.contDiff.smul contDiff_const
      have hψ2 : HasCompactSupport (fun x => (φ : R7 → ℝ) x • e c) :=
        φ.hasCompactSupport.smul_right
      have hψ3 : tsupport (fun x => (φ : R7 → ℝ) x • e c) ⊆ ball x₀ (2 * r) :=
        (tsupport_smul_subset_left (φ : R7 → ℝ) (fun _ => e c)).trans hφs
      have h := hweak _ hψ1 hψ2 hψ3
      have hdφ : ∀ x, DifferentiableAt ℝ (φ : R7 → ℝ) x := fun x =>
        (φ.contDiff.differentiable (by simp)) x
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h.trans
        (integral_congr_ae (ae_of_all _ fun x => ?_)))
      · beta_reduce
        by_cases hx : x ∈ tsupport (φ : R7 → ℝ)
        · have hxb : x ∈ ball x₀ ρ' := ball_subset_ball (by linarith) (hφs hx)
          rw [SchauderAux.pointwise_component (e c) (a x) u _ x
            ((hu.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hxb)) (hdφ x)]
        · have h1 : fderiv ℝ (fun x => (φ : R7 → ℝ) x • e c) x = 0 :=
            fderiv_of_notMem_tsupport ℝ fun h => hx
              (tsupport_smul_subset_left (φ : R7 → ℝ) (fun _ => e c) h)
          have h2 : ∇ (φ : R7 → ℝ) x = 0 := by
            simp [gradient, fderiv_of_notMem_tsupport ℝ hx]
          simp [h1, h2]
      · beta_reduce
        rw [SchauderAux.pointwise_component_rhs (e c) (G x) (f x) _ x (hdφ x)]
    exact H (G := fun x => (WithLp.toLp 2 fun i => ⟪e c, G x i⟫_ℝ : R7))
      (f := fun x => ⟪e c, f x⟫_ℝ) (v := fun y => ⟪e c, u y⟫_ℝ) (Mf := Mf) (Mv := Mu)
      hr hρ hv hell' hKa' hM' hG' hf' hfb' hvb' hweak'
  -- reassemble
  have hr0 : (0 : ℝ) ≤ r := hr.le
  have hP : 0 ≤ r ^ (-(1 + (α : ℝ))) := Real.rpow_nonneg hr0 _
  have hP2 : 0 ≤ r ^ (-(α : ℝ)) := Real.rpow_nonneg hr0 _
  have hP3 : 0 ≤ r ^ (1 - (α : ℝ)) := Real.rpow_nonneg hr0 _
  have hP4 : 0 ≤ r ^ (α : ℝ) := Real.rpow_nonneg hr0 _
  have hgrad : ∀ c, ∀ x ∈ ball x₀ r, ∇ (fun y => ⟪e c, u y⟫_ℝ) x =
      (InnerProductSpace.toDual ℝ R7).symm ((innerSL ℝ (e c)).comp (fderiv ℝ u x)) := by
    intro c x hx
    have hxb : x ∈ ball x₀ ρ' := ball_subset_ball (by linarith) hx
    have hd : DifferentiableAt ℝ u x :=
      (hu.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hxb)
    have h2 : fderiv ℝ (fun y => ⟪e c, u y⟫_ℝ) x = (innerSL ℝ (e c)).comp (fderiv ℝ u x) :=
      ((innerSL ℝ (e c)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    rw [gradient, h2]
  set d : ℝ := (Module.finrank ℝ F : ℝ) with hdd
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hcard : (Finset.univ : Finset (Fin (Module.finrank ℝ F))).card = Module.finrank ℝ F := by simp
  have hsumc : ∀ t : ℝ, ∑ _c : Fin (Module.finrank ℝ F), t = d * t := fun t => by
    simp [Finset.sum_const, hcard, hdd]
  have hnn : (0 : ℝ) ≤ C₁ * ((Mu : ℝ) * r ^ (-(1 + (α : ℝ))) + ((7 * KG : ℝ≥0) : ℝ) +
        (Mf : ℝ) * r ^ (1 - (α : ℝ))) := by positivity
  refine ⟨SchauderAux.holderOnWith_of_dist_le fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [dist_eq_norm]
    refine (SchauderAux.norm_le_sum_grad e _).trans ?_
    have hxy : ∀ c, ‖(InnerProductSpace.toDual ℝ R7).symm ((innerSL ℝ (e c)).comp
        (fderiv ℝ u x - fderiv ℝ u y))‖ ≤
        C₁ * ((Mu : ℝ) * r ^ (-(1 + (α : ℝ))) + ((7 * KG : ℝ≥0) : ℝ) +
          (Mf : ℝ) * r ^ (1 - (α : ℝ))) * dist x y ^ (α : ℝ) := fun c => by
      have h1 := SchauderAux.holderOnWith_dist_le (hcomp c).1 hx hy
      rw [Real.coe_toNNReal _ hnn, hgrad c x hx, hgrad c y hy, dist_eq_norm] at h1
      simpa [ContinuousLinearMap.comp_sub, map_sub] using h1
    refine (Finset.sum_le_sum fun c _ => hxy c).trans ?_
    rw [hsumc]
    have hdp : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    rw [Real.coe_toNNReal _ (by positivity)]
    have hkey : d * (C₁ * ((Mu : ℝ) * r ^ (-(1 + (α : ℝ))) + ((7 * KG : ℝ≥0) : ℝ) +
        (Mf : ℝ) * r ^ (1 - (α : ℝ)))) ≤ 7 * d * C₁ * ((Mu : ℝ) * r ^ (-(1 + (α : ℝ))) +
        (MG : ℝ) * r ^ (-(α : ℝ)) + KG + (Mf : ℝ) * r ^ (1 - (α : ℝ))) := by
      push_cast
      have h1 : 0 ≤ d * C₁ * ((Mu : ℝ) * r ^ (-(1 + (α : ℝ)))) :=
        mul_nonneg (mul_nonneg hd0 hC₁) (mul_nonneg Mu.2 hP)
      have h2 : 0 ≤ d * C₁ * ((MG : ℝ) * r ^ (-(α : ℝ))) :=
        mul_nonneg (mul_nonneg hd0 hC₁) (mul_nonneg MG.2 hP2)
      have h3 : 0 ≤ d * C₁ * ((Mf : ℝ) * r ^ (1 - (α : ℝ))) :=
        mul_nonneg (mul_nonneg hd0 hC₁) (mul_nonneg Mf.2 hP3)
      linarith
    calc d * (C₁ * ((Mu : ℝ) * r ^ (-(1 + (α : ℝ))) + ((7 * KG : ℝ≥0) : ℝ) +
        (Mf : ℝ) * r ^ (1 - (α : ℝ))) * dist x y ^ (α : ℝ))
        = (d * (C₁ * ((Mu : ℝ) * r ^ (-(1 + (α : ℝ))) + ((7 * KG : ℝ≥0) : ℝ) +
        (Mf : ℝ) * r ^ (1 - (α : ℝ))))) * dist x y ^ (α : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hkey hdp
  · refine (SchauderAux.norm_le_sum_grad e _).trans ?_
    have hxc : ∀ c, ‖(InnerProductSpace.toDual ℝ R7).symm ((innerSL ℝ (e c)).comp (fderiv ℝ u x))‖ ≤
        C₁ * ((Mu : ℝ) / r + ((7 * KG : ℝ≥0) : ℝ) * r ^ (α : ℝ) + (Mf : ℝ) * r) := fun c => by
      rw [← hgrad c x hx]
      exact (hcomp c).2 x hx
    refine (Finset.sum_le_sum fun c _ => hxc c).trans ?_
    rw [hsumc]
    have hMr : 0 ≤ (Mu : ℝ) / r := div_nonneg Mu.2 hr0
    push_cast
    have h1 : 0 ≤ d * C₁ * ((Mu : ℝ) / r) := mul_nonneg (mul_nonneg hd0 hC₁) hMr
    have h2 : 0 ≤ d * C₁ * (MG : ℝ) := mul_nonneg (mul_nonneg hd0 hC₁) MG.2
    have h3 : 0 ≤ d * C₁ * ((Mf : ℝ) * r) := mul_nonneg (mul_nonneg hd0 hC₁) (mul_nonneg Mf.2 hr0)
    linarith


/-- **Node U1, symmetric-coefficient version.** The statement for a symmetric coefficient
matrix `a`, with the test functions
`C^∞` instead of `ContDiff ℝ ⊤` (`⊤ = ω`, analytic, which would make the weak-equation
hypothesis vacuous).  Follows from
`interior_schauder_diagonal_system'` and the Cauchy–Schwarz inequality
`SchauderAux.abs_bilinear_le_of_symm_quadratic`.  This is the version to use for the inverse
metric `a = g⁻¹` of a Riemannian metric. -/
theorem interior_schauder_diagonal_system_symm {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam M : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : R7 → Matrix (Fin 7) (Fin 7) ℝ} {G : R7 → Fin 7 → F} {f : R7 → F}
      {u : R7 → F} {x₀ : R7} {r ρ' : ℝ} {Ka KG MG Mf Mu : ℝ≥0},
      0 < r → 2 * r < ρ' → ContDiffOn ℝ 1 u (ball x₀ ρ') →
      (∀ x ∈ ball x₀ (2 * r), ∀ i j, a x i j = a x j i) →
      (∀ x ∈ ball x₀ (2 * r), ∀ ξ : Fin 7 → ℝ,
        lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
          ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2) →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ (2 * r))) →
      (Ka : ℝ) * r ^ (α : ℝ) ≤ M →
      HolderOnWith KG α G (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), ‖G x‖ ≤ MG) →
      ContinuousOn f (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), ‖f x‖ ≤ Mf) →
      (∀ x ∈ ball x₀ (2 * r), ‖u x‖ ≤ Mu) →
      (∀ ψ : R7 → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x₀ (2 * r) →
        ∫ x, ∑ i, ∑ j, a x i j * ⟪fderiv ℝ u x (EuclideanSpace.single j 1), fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ =
          ∫ x, ((∑ i, ⟪G x i, fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ) + ⟪f x, ψ x⟫_ℝ)) →
      HolderOnWith (C * (Mu * r ^ (-(1 + (α : ℝ))) + MG * r ^ (-(α : ℝ)) + KG +
          Mf * r ^ (1 - (α : ℝ)))).toNNReal α (fderiv ℝ u) (ball x₀ r) ∧
        ∀ x ∈ ball x₀ r, ‖fderiv ℝ u x‖ ≤ C * (Mu / r + MG + KG * r ^ (α : ℝ) + Mf * r) := by
  classical
  obtain ⟨C, hC, H⟩ := interior_schauder_diagonal_system' (F := F) hα hα1 (lam := lam) (Lam := Lam)
    (M := M) hlam
  refine ⟨C, hC, ?_⟩
  intro a G f u x₀ r ρ' Ka KG MG Mf Mu hr hρ hu hsymm hell hHa hKa hHG hGb hf hfb hub hweak
  refine H hr hρ hu (fun x hx => ⟨fun ξ => (hell x hx ξ).1, fun η ξ => ?_⟩) hHa hKa hHG hGb hf hfb
    hub hweak
  refine SchauderAux.abs_bilinear_le_of_symm_quadratic (hsymm x hx) (fun ζ => ?_) (fun ζ => ?_) η ξ
  · exact (mul_nonneg hlam.le (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans
      ((hell x hx fun i => ζ i).1)
  · have hn : ‖ζ‖ ^ 2 = ∑ i, ζ i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    rw [hn]; exact (hell x hx fun i => ζ i).2

end Primed

end Existence
end EinsteinSmallDiameter
