import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvChart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates

open scoped ContDiff Manifold Matrix
open Bundle TopologicalSpace TauCeti.Manifold

/-!
# Curvature of an open subset of `ℂ²` in coordinates (helper file for `curv_endMap_eq_coordRm`)

`curv_opens_coord`: for `U ⊂ ℂ²` open whose `C^∞` metric has coefficients `P`, the curvature tensor of the Levi-Civita
connection on the coordinate frame is `R(∂ᵢ,∂ⱼ)∂ₖ = ∑ₗ coordRiem P l k i j ∂ₗ` (from `curvatureTensor_symm_trivializationAt`
and the index formula for the Christoffel symbols, `repr_csk_Gof`).
-/

noncomputable section
namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

theorem Gof_contDiffAt (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) {n : ℕ∞ω}
    (hP : ∀ a b, ContDiffAt ℝ n (fun w => P w a b) z) : ContDiffAt ℝ n (Gof P) z := by
  rw [← contDiffWithinAt_univ]
  refine contDiffWithinAt_clm_apply.2 fun v => contDiffWithinAt_clm_apply.2 fun w => ?_
  simp_rw [Gof_apply]
  rw [contDiffWithinAt_univ]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hP i j).mul contDiffAt_const

section Main
variable {U : Opens C2} [RiemannianBundle (fun p : U ↦ TangentSpace 𝓘(ℝ, C2) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, C2) 1 C2 (fun p : U ↦ TangentSpace 𝓘(ℝ, C2) p)]

/-- The derivative of the Christoffel symbols. -/
theorem fderiv_repr_csk (P : C2 → Fin 4 → Fin 4 → ℝ)
    (hP : ∀ (q : U) (a b : Fin 4), @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ (basis a) (basis b) =
      P q.val a b) (p : U) (hPs : ∀ a b, ContDiffAt ℝ 2 (fun w => P w a b) p.val) (u : C2) (j k l : Fin 4) :
    cBasis.repr (fderiv ℝ (fun y => christoffelSecondKind (Gof P) y (basis j) (basis k)) p.val u) l =
      fderiv ℝ (fun y => coordGamma P y l j k) p.val u := by
  obtain ⟨hGs, hGn⟩ := Gof_symm_nondeg P hP p
  have hG2 := Gof_contDiffAt P p.val hPs
  have h := hasFDerivAt_repr_christoffelSecondKind (b := cBasis) hG2 hGn j k l
  simp only [cBasis_apply] at h
  have hev : (fun y => cBasis.repr (christoffelSecondKind (Gof P) y (basis j) (basis k)) l) =ᶠ[nhds p.val]
      (fun y => coordGamma P y l j k) := by
    have h1 : ∀ᶠ x in nhds p.val, ContDiffAt ℝ 2 (fun w => P w 0 0) x := (hPs 0 0).eventually (by simp)
    have h2 : ∀ᶠ x in nhds p.val, ∀ a b, ContDiffAt ℝ 2 (fun w => P w a b) x := by
      rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
      exact (hPs a b).eventually (by simp)
    filter_upwards [U.isOpen.mem_nhds p.2, h2] with y hyU hy
    exact repr_csk_Gof P hP ⟨y, hyU⟩ (fun a b => (hy a b).differentiableAt (by norm_num)) j k l
  rw [← hev.fderiv_eq, h.fderiv]
  simp [Module.Basis.coord_apply]


/-- Quadratic term. -/
theorem repr_csk_csk (P : C2 → Fin 4 → Fin 4 → ℝ)
    (hP : ∀ (q : U) (a b : Fin 4), @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ (basis a) (basis b) =
      P q.val a b) (p : U) (hPd : ∀ a b, DifferentiableAt ℝ (fun w => P w a b) p.val) (i j k l : Fin 4) :
    cBasis.repr (christoffelSecondKind (Gof P) p.val (basis i)
        (christoffelSecondKind (Gof P) p.val (basis j) (basis k))) l =
      ∑ m, coordGamma P p.val l i m * coordGamma P p.val m j k := by
  have hs := cBasis.sum_repr (christoffelSecondKind (Gof P) p.val (basis j) (basis k))
  conv_lhs => rw [← hs]
  rw [map_sum, ← Module.Basis.coord_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_smul, repr_csk_Gof P hP p hPd j k m]
  have := repr_csk_Gof P hP p hPd i m l
  simp only [cBasis_apply] at this ⊢
  rw [Module.Basis.coord_apply, this, smul_eq_mul]
  ring

/-- Derivative of a function of the open set along a vector. -/
theorem mvfderiv_val_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : C2 → F) (y : U)
    (hy : DifferentiableAt ℝ g y.val) (w : C2) :
    mvfderiv 𝓘(ℝ, C2) (fun y : U => g y.val) y (w : TangentSpace 𝓘(ℝ, C2) y) = fderiv ℝ g y.val w := by
  have hres := mvfderiv_comp_apply (f := (Subtype.val : U → C2)) (g := g) y
    (mdifferentiableAt_iff_differentiableAt.2 hy)
    (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero) w
  simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe] at hres
  have hread (a : TangentSpace 𝓘(ℝ, C2) y) :
      NormedSpace.fromTangentSpace y.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, C2)) y a) = a := by
    rw [tangentSpaceOpenEquiv_apply]
    exact NormedSpace.fromTangentSpace_apply y.val a
  rw [hread (show TangentSpace 𝓘(ℝ, C2) y from w)] at hres
  exact hres


variable [IsContMDiffRiemannianBundle 𝓘(ℝ, C2) ∞ C2 (fun p : U ↦ TangentSpace 𝓘(ℝ, C2) p)]

set_option synthInstance.maxHeartbeats 400000 in
/-- Curvature of an open subset of `ℂ²` on the coordinate frame. -/
theorem curv_opens_coord (P : C2 → Fin 4 → Fin 4 → ℝ)
    (hP : ∀ (q : U) (a b : Fin 4), @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ (basis a) (basis b) =
      P q.val a b) (p : U) (hPs : ∀ a b, ContDiffAt ℝ 2 (fun w => P w a b) p.val) (i j k : Fin 4) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, C2) U).curvatureTensor p (basis i) (basis j) (basis k) =
      ∑ l, coordRiem P p.val l k i j • (basis l : TangentSpace 𝓘(ℝ, C2) p) := by
  have h := CovariantDerivative.curvatureTensor_symm_trivializationAt
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, C2) U) cBasis p (x := p) (mem_extChartAt_source p)
    (basis i) (basis j) (basis k)
  have hsymm (a : C2) : (trivializationAt C2 (TangentSpace 𝓘(ℝ, C2)) p).symm p a =
      (a : TangentSpace 𝓘(ℝ, C2) p) := by
    simp; rfl
  have hmetric := hmetric_of_coeff P hP
  let Γ' : C2 → C2 →L[ℝ] C2 →L[ℝ] C2 := fun y => (christoffelSecondKind (Gof P) y).flip
  have hΓ : (christoffelMap cBasis (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, C2) U |>.isCovariantDerivativeOn
      (s := (trivializationAt C2 (TangentSpace 𝓘(ℝ, C2)) p).baseSet)) : U → C2 →L[ℝ] C2 →L[ℝ] C2) =
      fun y => Γ' y.val := by
    funext y
    exact christoffelMap_opens_eq_christoffelSecondKind hmetric cBasis y
  obtain ⟨hGs, hGn⟩ := Gof_symm_nondeg P hP p
  have hCSKd : ContDiffAt ℝ 1 (christoffelSecondKind (Gof P)) p.val :=
    contDiffAt_christoffelSecondKind (m := 2) (n := 1) (Gof_contDiffAt P p.val hPs) (by norm_num) hGn
  have hΓ'd : DifferentiableAt ℝ Γ' p.val := by
    have hc := hCSKd.differentiableAt (by simp)
    refine TauCeti.differentiableAt_clm_apply₂.2 fun v w => ?_
    exact (hc.clm_apply (differentiableAt_const w)).clm_apply (differentiableAt_const v)
  have hPd : ∀ a b, DifferentiableAt ℝ (fun w => P w a b) p.val := fun a b =>
    (hPs a b).differentiableAt (by norm_num)
  have hmv (u : C2) : mvfderiv 𝓘(ℝ, C2) (fun y : U => Γ' y.val) p (u : TangentSpace 𝓘(ℝ, C2) p) =
      fderiv ℝ Γ' p.val u := mvfderiv_val_apply Γ' p hΓ'd u
  have hd (u : C2) (k j l : Fin 4) : cBasis.repr (fderiv ℝ Γ' p.val u (basis k) (basis j)) l =
      fderiv ℝ (fun y => coordGamma P y l j k) p.val u := by
    rw [← TauCeti.fderiv_clm_apply_const_apply₂ hΓ'd]
    exact fderiv_repr_csk P hP p hPs u j k l
  rw [hΓ] at h
  simp only [hsymm] at h
  rw [hmv, hmv] at h
  have hΓ'p (v w : C2) : Γ' p.val v w = christoffelSecondKind (Gof P) p.val w v := rfl
  rw [h]
  have hZ : (fderiv ℝ Γ' p.val (basis i) (basis k) (basis j) - fderiv ℝ Γ' p.val (basis j) (basis k) (basis i) +
        Γ' p.val (Γ' p.val (basis k) (basis j)) (basis i) -
        Γ' p.val (Γ' p.val (basis k) (basis i)) (basis j) : C2) =
      ∑ l, coordRiem P p.val l k i j • (basis l : C2) := by
    refine cBasis.ext_elem fun l => ?_
    simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply]
    rw [hd, hd, hΓ'p, hΓ'p, hΓ'p, hΓ'p, repr_csk_csk P hP p hPd i j k l, repr_csk_csk P hP p hPd j i k l]
    have : (∑ l', coordRiem P p.val l' k i j • (basis l' : C2)) =
        ∑ l', coordRiem P p.val l' k i j • cBasis l' := by simp only [cBasis_apply]
    rw [this, Module.Basis.repr_sum_self]
    unfold coordRiem
    rw [Finset.sum_sub_distrib]
    ring
  exact hZ
end Main
end EinsteinSmallDiameter.Construction.AHEndAux
