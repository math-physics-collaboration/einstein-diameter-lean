import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxLapForm
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxLapChart

open scoped ContDiff Manifold Matrix
open Bundle TopologicalSpace TauCeti.Manifold

/-!
# Coordinate formula for the Laplacian of a metric on an open subset of `ℂ²` (helper file for `lap_endMap_eq_coordLap`)

If the metric of `U ⊂ ℂ²` has coefficients `P` in the real basis `basis` (`⟨e_a, e_b⟩ = P a b`), differentiable at `p`,
and `f` is `C²` at `p`, then `Δ (f|_U) p = coordLap P f p` (`lap_opens_coord`): `Gof P` is the field of bilinear forms
of `P`; `lap_opens_aux` and the Christoffel index formula give `∑ q_ij (D²f - Df Γ)`, and `lap_alg` identifies it with `lapExpr`.
-/

noncomputable section
namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel


/-- Algebra: contraction of the Christoffel expression equals `lapExpr` for symmetric data. -/
theorem lap_alg (q : Fin 4 → Fin 4 → ℝ) (hq : ∀ i j, q i j = q j i)
    (d : Fin 4 → Fin 4 → Fin 4 → ℝ) (hd : ∀ i a b, d i a b = d i b a) (h : Fin 4 → ℝ)
    (H : Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, q i j * (H i j - ∑ k, h k * (2⁻¹ * ∑ l, q k l * (d i j l + d j i l - d l i j))) =
      lapExpr q d h H := by
  unfold lapExpr
  simp only [Fin.sum_univ_four]
  have h10 := hq 1 0; have h20 := hq 2 0; have h30 := hq 3 0
  have h21 := hq 2 1; have h31 := hq 3 1; have h32 := hq 3 2
  have e : ∀ i, d i 1 0 = d i 0 1 ∧ d i 2 0 = d i 0 2 ∧ d i 3 0 = d i 0 3 ∧ d i 2 1 = d i 1 2 ∧
      d i 3 1 = d i 1 3 ∧ d i 3 2 = d i 2 3 := fun i =>
    ⟨hd i 1 0, hd i 2 0, hd i 3 0, hd i 2 1, hd i 3 1, hd i 3 2⟩
  have a0 := e 0; have a1 := e 1; have a2 := e 2; have a3 := e 3
  simp only [h10, h20, h30, h21, h31, h32, a0, a1, a2, a3]
  ring


/-- The real basis of `ℂ²` as a `Module.Basis`. -/
def cBasis : Module.Basis (Fin 4) ℝ C2 :=
  (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv

/-- `cBasis` is `basis`. -/
theorem cBasis_apply (a : Fin 4) : cBasis a = basis a := by
  fin_cases a <;> simp [cBasis, basis, Module.Basis.prod_apply] <;> rfl

/-- Expansion in `basis`. -/
theorem expand_basis (a : C2) : a = ∑ i : Fin 4, ucoordCLM i a • basis i := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [Fin.sum_univ_four, ucoordCLM, basis]

/-- Coordinates of `cBasis`. -/
theorem cBasis_repr (a : C2) (i : Fin 4) : cBasis.repr a i = ucoordCLM i a := by
  have h : a = ∑ i : Fin 4, ucoordCLM i a • cBasis i := by
    simp only [cBasis_apply]; exact expand_basis a
  conv_lhs => rw [h]
  rw [Module.Basis.repr_sum_self]

/-- The field of bilinear forms with coefficient matrix `P` in the real basis of `ℂ²`. -/
def Gof (P : C2 → Fin 4 → Fin 4 → ℝ) (w : C2) : C2 →L[ℝ] C2 →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, P w i j • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ucoordCLM i) (ucoordCLM j)

/-- Evaluation of `Gof`. -/
theorem Gof_apply (P : C2 → Fin 4 → Fin 4 → ℝ) (w v v' : C2) :
    Gof P w v v' = ∑ i : Fin 4, ∑ j : Fin 4, P w i j * (ucoordCLM i v * ucoordCLM j v') := by
  simp [Gof, ContinuousLinearMap.bilinearComp_apply]

/-- `Gof` on basis vectors. -/
theorem Gof_basis (P : C2 → Fin 4 → Fin 4 → ℝ) (w : C2) (a c : Fin 4) :
    Gof P w (basis a) (basis c) = P w a c := by
  simp only [Gof_apply, ucoordCLM_basis]
  simp


section Main

variable {U : Opens C2} [RiemannianBundle (fun p : U ↦ TangentSpace 𝓘(ℝ, C2) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, C2) 1 C2 (fun p : U ↦ TangentSpace 𝓘(ℝ, C2) p)]

/-- Inner product of two expansions. -/
theorem inner_sum_gen {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : Fin 4 → W)
    (c d : Fin 4 → ℝ) :
    inner ℝ (∑ i, c i • v i) (∑ j, d j • v j) = ∑ i, ∑ j, c i * d j * inner ℝ (v i) (v j) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, C2) 1 C2 fun p : U ↦ TangentSpace 𝓘(ℝ, C2) p] in
/-- The metric is `Gof P`. -/
theorem inner_eq_Gof (P : C2 → Fin 4 → Fin 4 → ℝ)
    (hP : ∀ (q : U) (a b : Fin 4), @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ (basis a) (basis b) =
      P q.val a b) (q : U) (w z : C2) :
    @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ w z = Gof P q.val w z := by
  have h1 : (w : TangentSpace 𝓘(ℝ, C2) q) = ∑ i : Fin 4, ucoordCLM i w • (basis i : TangentSpace 𝓘(ℝ, C2) q) :=
    expand_basis w
  have h2 : (z : TangentSpace 𝓘(ℝ, C2) q) = ∑ i : Fin 4, ucoordCLM i z • (basis i : TangentSpace 𝓘(ℝ, C2) q) :=
    expand_basis z
  have e := congrArg₂ (fun a b => @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ a b) h1 h2
  refine e.trans ((inner_sum_gen (W := TangentSpace 𝓘(ℝ, C2) q)
    (fun i => (basis i : TangentSpace 𝓘(ℝ, C2) q)) _ _).trans ?_)
  erw [Gof_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hP]
  ring

/-- The metric hypothesis of `lap_opens_aux`. -/
theorem hmetric_of_coeff (P : C2 → Fin 4 → Fin 4 → ℝ)
    (hP : ∀ (q : U) (a b : Fin 4), @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ (basis a) (basis b) =
      P q.val a b) (q : U) (w z : TangentSpace 𝓘(ℝ, C2) q) :
    @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ w z = Gof P q.val
        (NormedSpace.fromTangentSpace q.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, C2)) q w))
        (NormedSpace.fromTangentSpace q.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, C2)) q z)) :=
  inner_eq_Gof P hP q w z


/-- `Gof P` is differentiable. -/
theorem Gof_differentiableAt (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2)
    (hPd : ∀ a b, DifferentiableAt ℝ (fun w => P w a b) z) : DifferentiableAt ℝ (Gof P) z := by
  refine TauCeti.differentiableAt_clm_apply₂.2 fun v w => ?_
  simp_rw [Gof_apply]
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  exact (hPd i j).mul_const _

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, C2) 1 C2 fun p : U ↦ TangentSpace 𝓘(ℝ, C2) p] in
/-- The coefficient determinant is positive. -/
theorem det_pos_of_coeff (P : C2 → Fin 4 → Fin 4 → ℝ)
    (hP : ∀ (q : U) (a b : Fin 4), @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ (basis a) (basis b) =
      P q.val a b) (q : U) : 0 < (Matrix.of (P q.val)).det := by
  have hli : LinearIndependent ℝ (fun i : Fin 4 => (basis i : TangentSpace 𝓘(ℝ, C2) q)) := by
    have h1 : (fun i : Fin 4 => (basis i : TangentSpace 𝓘(ℝ, C2) q)) = ⇑cBasis :=
      funext fun i => (cBasis_apply i).symm
    rw [h1]
    exact cBasis.linearIndependent
  have h := (Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, C2) q) hli).det_pos
  have hg : Matrix.gram ℝ (E := TangentSpace 𝓘(ℝ, C2) q) (fun i : Fin 4 => (basis i : TangentSpace 𝓘(ℝ, C2) q)) = Matrix.of (P q.val) := by
    ext i j
    simp only [Matrix.of_apply]
    exact hP q i j
  rwa [hg] at h


open TauCeti in
/-- **Coordinate formula**: `Δ (f|_U) p = coordLap P f p`. -/
theorem lap_opens_coord (P : C2 → Fin 4 → Fin 4 → ℝ)
    (hP : ∀ (q : U) (a b : Fin 4), @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ (basis a) (basis b) =
      P q.val a b) (p : U) (hPd : ∀ a b, DifferentiableAt ℝ (fun w => P w a b) p.val)
    {f : C2 → ℝ} (hf : ContDiffAt ℝ 2 f p.val) :
    laplaceBeltrami 𝓘(ℝ, C2) (fun y : U => f y.val) p = coordLap P f p.val := by
  have hmetric := hmetric_of_coeff P hP
  have h1 := lap_opens_aux cBasis hmetric p hf
  have hGd := Gof_differentiableAt P p.val hPd
  have hdG : ∀ i j l : Fin 4, fderiv ℝ (Gof P) p.val (basis l) (basis i) (basis j) =
      fderiv ℝ (fun y => P y i j) p.val (basis l) := by
    intro i j l
    rw [← TauCeti.fderiv_clm_apply_const_apply₂ hGd]
    have : (fun y => Gof P y (basis i) (basis j)) = fun y => P y i j :=
      funext fun y => Gof_basis P y i j
    rw [this]
  have hsymmP : ∀ a b, P p.val a b = P p.val b a := by
    intro a b
    rw [← hP, ← hP]
    exact real_inner_comm _ _
  have hGs : (Gof P p.val).toBilinForm.IsSymm := by
    refine ContinuousLinearMap.isSymm_toBilinForm_iff.mpr fun v w => ?_
    rw [← inner_eq_Gof P hP, ← inner_eq_Gof P hP]
    exact real_inner_comm _ _
  have hGn : (Gof P p.val).toBilinForm.Nondegenerate := by
    have hsep : (Gof P p.val).toBilinForm.SeparatingLeft := fun v hv => by
      have h := hv v
      rw [ContinuousLinearMap.toBilinForm_apply, ← inner_eq_Gof P hP] at h
      have h' : @inner ℝ (TangentSpace 𝓘(ℝ, C2) p) _ v v = 0 := h
      exact (inner_self_eq_zero (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, C2) p)).1 h'
    exact (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hGs.isRefl).mpr hsep
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ f) p.val :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdet := det_pos_of_coeff P hP p
  have hh : ∀ j, DifferentiableAt ℝ (fun w => fderiv ℝ f w (basis j)) p.val := fun j =>
    hdf2.clm_apply (differentiableAt_const _)
  rw [coordLap_formula P f p.val hPd hdet hh]
  have hTM : LinearMap.toMatrix₂ cBasis cBasis (Gof P p.val).toBilinForm = Matrix.of (P p.val) := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply, cBasis_apply, cBasis_apply,
      Gof_basis]
    rfl
  have hΓ : ∀ i j : Fin 4, fderiv ℝ f p.val (christoffelSecondKind (Gof P) p.val (basis i) (basis j)) =
      ∑ k : Fin 4, fderiv ℝ f p.val (basis k) * (2⁻¹ * ∑ l : Fin 4, (Matrix.of (P p.val))⁻¹ k l *
        (fderiv ℝ (fun w => P w j l) p.val (basis i) + fderiv ℝ (fun w => P w i l) p.val (basis j) -
          fderiv ℝ (fun w => P w i j) p.val (basis l))) := by
    intro i j
    have hs := cBasis.sum_repr (christoffelSecondKind (Gof P) p.val (basis i) (basis j))
    conv_lhs => rw [← hs]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm, cBasis_apply]
    congr 1
    have := repr_christoffelSecondKind (g := Gof P) (x := p.val) hGs hGn cBasis i j k
    rw [cBasis_apply, cBasis_apply] at this
    rw [this, hTM]
    refine congrArg (fun t => 2⁻¹ * t) (Finset.sum_congr rfl fun l _ => ?_)
    simp only [cBasis_apply, hdG]
  have hsymmU : ∀ w : C2, w ∈ U → ∀ a b, P w a b = P w b a := by
    intro w hw a b
    rw [← hP ⟨w, hw⟩, ← hP ⟨w, hw⟩]
    exact real_inner_comm _ _
  have hd : ∀ i a b : Fin 4, fderiv ℝ (fun w => P w a b) p.val (basis i) =
      fderiv ℝ (fun w => P w b a) p.val (basis i) := by
    intro i a b
    have hev : (fun w => P w a b) =ᶠ[nhds p.val] (fun w => P w b a) := by
      filter_upwards [U.isOpen.mem_nhds p.2] with w hw using hsymmU w hw a b
    rw [hev.fderiv_eq]
  have hq : ∀ i j, (Matrix.of (P p.val))⁻¹ i j = (Matrix.of (P p.val))⁻¹ j i := by
    have hT : (Matrix.of (P p.val))ᵀ = Matrix.of (P p.val) := by
      ext a b; exact hsymmP b a
    intro i j
    have := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M j i) (Matrix.transpose_nonsing_inv (Matrix.of (P p.val)))
    simp only [Matrix.transpose_apply, hT] at this
    exact this
  have hH : ∀ i j : Fin 4, fderiv ℝ (fderiv ℝ f) p.val (basis i) (basis j) =
      fderiv ℝ (fun w => fderiv ℝ f w (basis j)) p.val (basis i) := fun i j =>
    (TauCeti.fderiv_clm_apply_const_apply hdf2 (basis j) (basis i)).symm
  rw [h1]
  simp only [cBasis_apply, Gof_basis]
  refine Eq.trans ?_ (lap_alg (fun a b => (Matrix.of (P p.val))⁻¹ a b) hq
    (fun i a b => fderiv ℝ (fun w => P w a b) p.val (basis i)) (fun i a b => hd i a b)
    (fun j => fderiv ℝ f p.val (basis j))
    (fun i j => fderiv ℝ (fun w => fderiv ℝ f w (basis j)) p.val (basis i)))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hΓ, hH]

end Main

end EinsteinSmallDiameter.Construction.AHEndAux
