import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Opens
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

open scoped ContDiff Manifold
open Bundle TopologicalSpace TauCeti.Manifold

noncomputable section
/-!
# The Laplace-Beltrami operator of a metric on an open subset of a vector space (helper file for `lap_endMap_eq_coordLap`)

For an open set `U` of a finite-dimensional real vector space `E` with a `C¹` Riemannian metric whose coordinate form is the
field of bilinear forms `G`, and `f : E → ℝ` of class `C²` at `p ∈ U`:
`hessian_opens_aux`: `Hess (f|_U)(u,v) = D²f(u,v) - Df(Γ(u,v))`, `Γ = christoffelSecondKind G`;
`lap_opens_aux`: `Δ (f|_U) p = ∑ᵢⱼ (G_ij)⁻¹ Hess(bᵢ,bⱼ)` for any basis `b` of `E`.
-/

namespace EinsteinSmallDiameter.Construction.AHEndAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Opens E} [RiemannianBundle (fun p : U ↦ TangentSpace 𝓘(ℝ, E) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun p : U ↦ TangentSpace 𝓘(ℝ, E) p)]

/-- local abbreviation -/
local notation "IP" => 𝓘(ℝ, E)

/-- The Hessian of `f|_U` in linear coordinates: `D²f(u,v) - Df(Γ(u,v))`. -/
theorem hessian_opens_aux
    {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hmetric : ∀ (p : U) (w z : TangentSpace IP p), inner ℝ w z =
      G p.val
        (NormedSpace.fromTangentSpace p.val (tangentSpaceOpenEquiv (I := IP) p w))
        (NormedSpace.fromTangentSpace p.val (tangentSpaceOpenEquiv (I := IP) p z)))
    {f : E → ℝ} (p : U) (hf : ContDiffAt ℝ 2 f p.val) (u v : E) :
    hessian IP (fun y : U => f y.val) p (u : TangentSpace IP p) (v : TangentSpace IP p) =
      fderiv ℝ (fderiv ℝ f) p.val u v - fderiv ℝ f p.val (christoffelSecondKind G p.val u v) := by
  let e := trivializationAt E (TangentSpace IP) p
  let cov := CovariantDerivative.leviCivitaConnection IP U
  have hb : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace IP) p
  have hV (a : E) : MDifferentiableAt IP ((IP).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E y (e.symm y a)) p :=
    ((contMDiffOn_symm_baseSet (n := 1) a).mdifferentiableOn one_ne_zero)
      |>.mdifferentiableAt (e.open_baseSet.mem_nhds hb)
  have hfv : ContMDiffAt IP 𝓘(ℝ) 2 (fun y : U => f y.val) p :=
    (contMDiffAt_iff_contDiffAt.2 hf).comp p (contMDiff_subtypeVal.contMDiffAt)
  have h := hessian_apply_eq_mvfderiv_sub p hfv (fun y ↦ e.symm y u) (fun y ↦ e.symm y v) (hV v)
  have hsymm (a : E) : e.symm p a = (a : TangentSpace IP p) := by
    simp [e]; rfl
  have hread (y : U) (a : TangentSpace IP y) :
      NormedSpace.fromTangentSpace y.val (tangentSpaceOpenEquiv (I := IP) y a) = a := by
    rw [tangentSpaceOpenEquiv_apply]
    exact NormedSpace.fromTangentSpace_apply y.val a
  have hdf : DifferentiableAt ℝ f p.val := hf.differentiableAt (by norm_num)
  -- first derivative of `f ∘ val` along a vector
  have hd1 (y : U) (hy : DifferentiableAt ℝ f y.val) (w : TangentSpace IP y) :
      mvfderiv IP (fun y : U => f y.val) y w = fderiv ℝ f y.val w := by
    have hres := mvfderiv_comp_apply (f := (Subtype.val : U → E)) (g := f) y
      (mdifferentiableAt_iff_differentiableAt.2 hy)
      (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero) w
    simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe] at hres
    rw [hread] at hres
    exact hres
  -- the covariant derivative of the constant field
  have hcov := covariantDerivative_symm_apply_symm (Module.finBasis ℝ E)
    (cov.isCovariantDerivativeOn (s := e.baseSet)) hb v u
  have hch := christoffelMap_opens_eq_christoffelSecondKind hmetric (Module.finBasis ℝ E) p
  -- the function `y ↦ d(f∘val)_y (e.symm y v)` is locally `fderiv f y.val v`
  have hloc : (fun y : U => mvfderiv IP (fun y : U => f y.val) y (e.symm y v)) =ᶠ[nhds p]
      (fun y : U => fderiv ℝ f y.val v) := by
    have hev : ∀ᶠ y : U in nhds p, DifferentiableAt ℝ f y.val := by
      have h1 : ∀ᶠ x in nhds p.val, ContDiffAt ℝ 2 f x := hf.eventually (by simp)
      have h2 : ∀ᶠ y : U in nhds p, ContDiffAt ℝ 2 f y.val :=
        (continuous_subtypeVal.continuousAt (x := p)).eventually h1
      exact h2.mono fun y hy => hy.differentiableAt (by norm_num)
    filter_upwards [eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := IP) p,
      e.open_baseSet.mem_nhds hb, hev] with y hy hyb hdy
    rw [hd1 y hdy, ← e.symmL_apply (R := ℝ) hyb]
    have := hy v
    simp only [TangentBundle.symmL_model_space] at this
    rw [tangentSpaceOpenEquiv_apply] at this
    have h2 : e.symmL ℝ y v = v := this
    rw [h2]
  have hd2 : DifferentiableAt ℝ (fun x : E => fderiv ℝ f x v) p.val :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v)
  have hres := mvfderiv_comp_apply (f := (Subtype.val : U → E)) (g := fun x : E => fderiv ℝ f x v) p
    (mdifferentiableAt_iff_differentiableAt.2 hd2)
    (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero) (e.symm p u)
  simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe] at hres
  rw [hread] at hres
  rw [hloc.mvfderiv_eq] at h
  rw [hcov, hch, hsymm, hsymm, hsymm] at h
  rw [hsymm] at hres
  erw [hd1 p hdf] at h
  have h4 : (fun y : U => fderiv ℝ f y.val v) = (fun x : E => fderiv ℝ f x v) ∘ Subtype.val := rfl
  rw [h4] at h
  rw [hres] at h
  simp only [ContinuousLinearMap.flip_apply] at h
  rw [TauCeti.fderiv_clm_apply_const_apply (hf.fderiv_right (m := 1) (by norm_num) |>.differentiableAt (by simp))] at h
  exact h


open Matrix in
/-- The Laplace-Beltrami operator of `f|_U` through the inverse Gram matrix of any basis `b` of `E`. -/
theorem lap_opens_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hmetric : ∀ (p : U) (w z : TangentSpace IP p), inner ℝ w z =
      G p.val
        (NormedSpace.fromTangentSpace p.val (tangentSpaceOpenEquiv (I := IP) p w))
        (NormedSpace.fromTangentSpace p.val (tangentSpaceOpenEquiv (I := IP) p z)))
    {f : E → ℝ} (p : U) (hf : ContDiffAt ℝ 2 f p.val) :
    laplaceBeltrami IP (fun y : U => f y.val) p =
      ∑ i, ∑ j, (Matrix.of fun i j => G p.val (b i) (b j))⁻¹ i j *
        (fderiv ℝ (fderiv ℝ f) p.val (b i) (b j) -
          fderiv ℝ f p.val (christoffelSecondKind G p.val (b i) (b j))) := by
  rw [ModelWithCorners.laplaceBeltrami_eq_metricTrace_hessianForm]
  let b' : Module.Basis ι ℝ (TangentSpace IP p) := b
  rw [LinearMap.BilinMap.metricTrace_eq_sum_inv_gram _ b']
  have hg : Matrix.gram ℝ b' = Matrix.of fun i j => G p.val (b i) (b j) := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.of_apply]
    rw [hmetric]
    rfl
  rw [hg]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ModelWithCorners.hessianForm_apply, smul_eq_mul]
  rw [← hessian_opens_aux hmetric p hf]
  rfl

end EinsteinSmallDiameter.Construction.AHEndAux
