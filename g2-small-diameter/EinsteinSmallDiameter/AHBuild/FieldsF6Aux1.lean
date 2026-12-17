import EinsteinSmallDiameter.AHBuild.Space
import EinsteinSmallDiameter.AHBuild.Stereo
import EinsteinSmallDiameter.AHBuild.Equivariance

/-!
# Fields, lemma F6: the rotations are isometries of `AHY`

* `gField_eq_Gform`: `gField y v w = Gform (Sinv y) (dSinv_y v) (dSinv_y w)` (bilinear expansion);
* `Sinv_rotE4`: on `Yset`, `Sinv (rotE4 A y) = A (Sinv y) Aᵀ` (G-stereo `Sinv_stereo_of_mdet_ne`);
* `dSinv_rotE4`: chain rule, `dSinv_{rotE4 A y} (d(rotE4 A)_y v) = A (dSinv_y v) Aᵀ`;
* `gField_rotE4`: `rotE4 A` preserves `gField` (G-eqv `Gform_cjg`);
* `norm_mfderiv_eq`: a map `f : AHY → AHY` lifting `rotE4 A` preserves the Riemannian norms;
* `rot_isometry_of`: such an `f`, smooth, with a smooth left inverse lifting `rotE4 B`, is an isometry
  (Tau Ceti `TauCeti.Manifold.riemannianEDist_le_mul` with constant `1`, twice).
-/

open scoped ContDiff Manifold ENNReal
open Bundle EinsteinSmallDiameter.Construction TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild.FieldsF6Aux1

open EinsteinSmallDiameter.AHBuild

/-! ### The metric field as the pullback of `Gform` -/

/-- `Gform (Sinv y)` pulled back by `dSinv_y`, as a bilinear map on `E4`. -/
noncomputable def pullB (y : E4) : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => Gform (Sinv y) (fderiv ℝ Sinv y v) (fderiv ℝ Sinv y w))
    (fun v v' w => by
      rw [map_add]
      exact Gform_add_left _ _ _ _)
    (fun c v w => by
      rw [map_smul]
      exact Gform_smul_left _ _ _ _)
    (fun v w w' => by
      rw [map_add]
      exact Gform_add_right _ _ _ _)
    (fun c v w => by
      rw [map_smul]
      exact Gform_smul_right _ _ _ _)

theorem pullB_apply (y v w : E4) :
    pullB y v w = Gform (Sinv y) (fderiv ℝ Sinv y v) (fderiv ℝ Sinv y w) := rfl

/-- Points of `E4` with equal coordinates are equal. -/
theorem E4_ext' {x y : E4} (h : ∀ a, ycoord a x = ycoord a y) : x = y := by
  have : (show EuclideanSpace ℝ (Fin 4) from x) = (show EuclideanSpace ℝ (Fin 4) from y) :=
    PiLp.ext fun a => h a
  exact this

theorem ycoord_basisE4 (i a : Fin 4) : ycoord i (basisE4 a) = if i = a then 1 else 0 := by
  unfold ycoord basisE4 ofCoords
  show (Pi.single a (1 : ℝ) : Fin 4 → ℝ) i = _
  exact Pi.single_apply a (1 : ℝ) i

/-- Every `v ∈ E4` is `Σ_a v_a e_a`. -/
theorem eq_sum_basis (v : E4) : v = ∑ a, ycoord a v • basisE4 a := by
  refine E4_ext' fun i => ?_
  simp only [map_sum, map_smul, smul_eq_mul, ycoord_basisE4]
  simp

/-- `pullB` expanded in the standard basis. -/
theorem pullB_expand (y v w : E4) :
    pullB y v w = ∑ a, ∑ b, ycoord a v * ycoord b w * pullB y (basisE4 a) (basisE4 b) := by
  conv_lhs => rw [eq_sum_basis v, eq_sum_basis w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `gField` expanded in the standard basis. -/
theorem gField_expand (y v w : E4) :
    gField y v w = ∑ a, ∑ b, ycoord a v * ycoord b w * pullB y (basisE4 a) (basisE4 b) := by
  unfold gField
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hg : gmat y a b = pullB y (basisE4 a) (basisE4 b) := by
    unfold gmat
    rfl
  rw [hg]
  ring

/-- **The metric field is the pullback of `Gform` by `Sinv`.** -/
theorem gField_eq_Gform (y v w : E4) :
    gField y v w = Gform (Sinv y) (fderiv ℝ Sinv y v) (fderiv ℝ Sinv y w) := by
  rw [← pullB_apply, gField_expand, pullB_expand]

/-! ### Conjugation as a continuous linear map -/

/-- `X ↦ A X Aᵀ` as a continuous linear map. -/
noncomputable def cjgL (A : M3) : M3 →L[ℝ] M3 :=
  LinearMap.toContinuousLinearMap
    { toFun := cjg A
      map_add' := fun X Y => by
        apply ofM_inj
        rw [ofM_cjg, ofM_add, ofM_add, ofM_cjg, ofM_cjg, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by
        apply ofM_inj
        rw [ofM_cjg, RingHom.id_apply, ofM_smul, ofM_smul, ofM_cjg, Matrix.mul_smul,
          Matrix.smul_mul] }

theorem cjgL_apply (A X : M3) : cjgL A X = cjg A X := rfl

/-! ### `Sinv ∘ rotE4 A = cjg A ∘ Sinv` on `Yset` -/

theorem mem_Yset_iff (y : E4) : y ∈ Yset ↔ -1 / (3 * Real.sqrt 6) < mdet (Sinv y) := Iff.rfl

theorem onS4_cjg (A : SO3) (y : E4) : OnS4 (cjg (ofSO3 A) (Sinv y)) :=
  onS4_conj A (onS4_Sinv y)

theorem mdet_cjg_ne (A : SO3) {y : E4} (hy : y ∈ Yset) :
    mdet (cjg (ofSO3 A) (Sinv y)) ≠ -1 / (3 * Real.sqrt 6) := by
  rw [mdet_cjg (isOrth_ofSO3 A)]
  exact ne_of_gt ((mem_Yset_iff y).1 hy)

theorem rotE4_eq (A : SO3) (y : E4) : rotE4 A y = stereo (cjg (ofSO3 A) (Sinv y)) := by
  unfold rotE4
  rfl

theorem rotE4_eq_comp (A : SO3) : rotE4 A = stereo ∘ cjgL (ofSO3 A) ∘ Sinv := by
  funext y
  rw [rotE4_eq]
  rfl

/-- On `Yset`, `Sinv (rotE4 A y) = A (Sinv y) Aᵀ`. -/
theorem Sinv_rotE4 (A : SO3) {y : E4} (hy : y ∈ Yset) :
    Sinv (rotE4 A y) = cjg (ofSO3 A) (Sinv y) := by
  rw [rotE4_eq]
  exact Sinv_stereo_of_mdet_ne (onS4_cjg A y) (mdet_cjg_ne A hy)

/-- `rotE4 A` is differentiable at the points of `Yset`. -/
theorem differentiableAt_rotE4 (A : SO3) {y : E4} (hy : y ∈ Yset) :
    DifferentiableAt ℝ (rotE4 A) y := by
  rw [rotE4_eq_comp]
  have hst : DifferentiableAt ℝ stereo (cjgL (ofSO3 A) (Sinv y)) := by
    rw [cjgL_apply]
    exact (contDiffAt_stereo
      (mtr_pole_lt_of_mdet_ne (onS4_cjg A y) (mdet_cjg_ne A hy)).ne).differentiableAt
        (by simp)
  have hS : DifferentiableAt ℝ Sinv y := contDiff_Sinv.differentiable (by simp) y
  exact hst.comp y ((cjgL (ofSO3 A)).differentiableAt.comp y hS)

/-- Chain rule: `dSinv_{rotE4 A y} (d(rotE4 A)_y v) = A (dSinv_y v) Aᵀ` on `Yset`. -/
theorem dSinv_rotE4 (A : SO3) {y : E4} (hy : y ∈ Yset) (v : E4) :
    fderiv ℝ Sinv (rotE4 A y) (fderiv ℝ (rotE4 A) y v) = cjg (ofSO3 A) (fderiv ℝ Sinv y v) := by
  have hev : (Sinv ∘ rotE4 A) =ᶠ[nhds y] (cjgL (ofSO3 A) ∘ Sinv) := by
    filter_upwards [Yset.isOpen.mem_nhds hy] with y' hy'
    exact Sinv_rotE4 A hy'
  have hS : ∀ x, DifferentiableAt ℝ Sinv x := fun x => contDiff_Sinv.differentiable (by simp) x
  have h := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y (hS _) (differentiableAt_rotE4 A hy),
    fderiv_comp y (cjgL (ofSO3 A)).differentiableAt (hS y), (cjgL (ofSO3 A)).fderiv] at h
  have := congrArg (fun L => L v) h
  simpa only [ContinuousLinearMap.comp_apply, cjgL_apply] using this

/-- **`rotE4 A` preserves the metric field** on `Yset`. -/
theorem gField_rotE4 (A : SO3) {y : E4} (hy : y ∈ Yset) (v : E4) :
    gField (rotE4 A y) (fderiv ℝ (rotE4 A) y v) (fderiv ℝ (rotE4 A) y v) = gField y v v := by
  rw [gField_eq_Gform, gField_eq_Gform, dSinv_rotE4 A hy, Sinv_rotE4 A hy]
  exact Gform_cjg (isOrth_ofSO3 A) _ _ _

/-! ### On the manifold `AHY` -/

/-- The squared Riemannian norm of a tangent vector of `AHY` is `gField`. -/
theorem norm_sq_eq_gField (y : AHY) (v : TangentSpace 𝓘(ℝ, E4) y) :
    ‖v‖ ^ 2 = gField (toE4 y) v v := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_bilY]
  rfl

/-- The differential of a map of `AHY` lifting `rotE4 A` is `d(rotE4 A)`. -/
theorem mfderiv_eq_fderiv_rotE4 (A : SO3) (f : AHY → AHY)
    (hf : ∀ y, toE4 (f y) = rotE4 A (toE4 y)) (y : AHY) (v : TangentSpace 𝓘(ℝ, E4) y) :
    mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) f y v = fderiv ℝ (rotE4 A) (toE4 y) v := by
  have hcomp : (Subtype.val ∘ (f : ↥Yset → ↥Yset)) = rotE4 A ∘ Subtype.val := funext hf
  have h := TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq (I := 𝓘(ℝ, E4))
    (I' := 𝓘(ℝ, E4)) (U := Yset) (V := Yset) (f := (f : ↥Yset → ↥Yset)) (A := rotE4 A)
    (x := (y : ↥Yset)) hcomp v
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- A map of `AHY` lifting `rotE4 A` preserves the Riemannian norm of tangent vectors. -/
theorem norm_mfderiv_eq (A : SO3) (f : AHY → AHY) (hf : ∀ y, toE4 (f y) = rotE4 A (toE4 y))
    (y : AHY) (v : TangentSpace 𝓘(ℝ, E4) y) :
    ‖mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) f y v‖ = ‖v‖ := by
  have h2 : ‖mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) f y v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_gField, norm_sq_eq_gField, mfderiv_eq_fderiv_rotE4 A f hf, hf y]
    exact gField_rotE4 A (show ↥Yset from y).2 v
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- A smooth map of `AHY` lifting `rotE4 A` does not increase the Riemannian distance. -/
theorem riemannianEDist_le_of_lift (A : SO3) (f : AHY → AHY)
    (hf : ∀ y, toE4 (f y) = rotE4 A (toE4 y)) (hfs : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ f) (x y : AHY) :
    Manifold.riemannianEDist 𝓘(ℝ, E4) (f x) (f y) ≤ Manifold.riemannianEDist 𝓘(ℝ, E4) x y := by
  have h := TauCeti.Manifold.riemannianEDist_le_mul (I := 𝓘(ℝ, E4)) (J := 𝓘(ℝ, E4))
    (hfs.of_le (by simp)) (C := 1) one_ne_zero
    (fun x v => by rw [norm_mfderiv_eq A f hf]; simp) x y
  simpa using h

/-- **Lemma F6, in lifted form.** A smooth map `f` of `AHY` lifting `rotE4 A`, with a smooth left
inverse `g` lifting `rotE4 B`, is an isometry of the Riemannian distance of `AHY`. -/
theorem rot_isometry_of (A B : SO3) (f g : AHY → AHY)
    (hf : ∀ y, toE4 (f y) = rotE4 A (toE4 y)) (hg : ∀ y, toE4 (g y) = rotE4 B (toE4 y))
    (hfs : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ f) (hgs : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ g)
    (hgf : ∀ y, g (f y) = y) : Isometry f := by
  intro x y
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E4)) (f x) (f y),
    IsRiemannianManifold.out (I := 𝓘(ℝ, E4)) x y]
  apply le_antisymm (riemannianEDist_le_of_lift A f hf hfs x y)
  have h := riemannianEDist_le_of_lift B g hg hgs (f x) (f y)
  rwa [hgf, hgf] at h

end EinsteinSmallDiameter.AHBuild.FieldsF6Aux1
