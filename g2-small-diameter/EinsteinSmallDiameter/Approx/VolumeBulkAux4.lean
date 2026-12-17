import EinsteinSmallDiameter.Approx.VolumeBulkAux3
import EinsteinSmallDiameter.Approx.VolumeGeneric
import EinsteinSmallDiameter.Approx.VolumeDefs
import EinsteinSmallDiameter.Assembly.FormMetric

/-!
# Helpers for `VolumeBulk`: Riemannian Jacobian of `g_app`-maps and the volume bounds
-/

open MeasureTheory Set Filter
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The Riemannian Jacobian of `toWithMetric ∘ G` in the standard basis is the square root of the Gram
determinant of `formInner (φ (G x))` on the vectors `dG eᵢ`. -/
theorem vbx_jac_eq (D : G2Datum) (G : E7 → D.M) (x : E7) (hG : MDifferentiableAt 𝓘₇ 𝓘₇ G x) :
    TauCeti.riemannianJacobian (I := 𝓘₇) G2.eb.toBasis
        (fun y => TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) (G y)) x =
      Real.sqrt (Matrix.of fun i j : Fin 7 => Assembly.formInner (atPoint D.φ (G x))
        (mfderiv 𝓘₇ 𝓘₇ G x (E7.e i)) (mfderiv 𝓘₇ 𝓘₇ G x (E7.e j))).det := by
  have hT : MDifferentiableAt 𝓘₇ 𝓘₇ (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D)) (G x) :=
    (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (G x)).mdifferentiableAt
  have hc := mfderiv_comp x hT hG
  set g := Assembly.formMetric D with hg
  have hv : ∀ v : E7, (mfderiv 𝓘₇ 𝓘₇ (fun y => TauCeti.WithMetric.toWithMetric g (G y)) x v : E7) =
      (mfderiv 𝓘₇ 𝓘₇ G x v : E7) := fun v =>
    (congrArg (fun L => (L v : E7)) hc).trans
      (TauCeti.WithMetric.mfderiv_toWithMetric_apply (g := g) (G x) (mfderiv 𝓘₇ 𝓘₇ G x v))
  unfold TauCeti.riemannianJacobian
  congr 2
  ext i j
  beta_reduce
  unfold Matrix.gram
  rw [Matrix.of_apply, TauCeti.WithMetric.inner_def]
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  simp only [OrthonormalBasis.coe_toBasis, G2.eb_apply, Matrix.of_apply]
  rw [hv, hv]
  rfl

theorem vbx_gram_det (M : E7 →L[ℝ] E7) :
    (Matrix.of fun i j : Fin 7 => inner ℝ (M (E7.e i)) (M (E7.e j))).det = M.det ^ 2 := by
  have hA : ∀ i j, LinearMap.toMatrix G2.eb.toBasis G2.eb.toBasis (M : E7 →ₗ[ℝ] E7) i j =
      E7.coord i (M (E7.e j)) := by
    intro i j
    rw [LinearMap.toMatrix_apply, vbx_coord_eb, OrthonormalBasis.coe_toBasis, G2.eb_apply]
    rfl
  have hdet : M.det = (LinearMap.toMatrix G2.eb.toBasis G2.eb.toBasis (M : E7 →ₗ[ℝ] E7)).det := by
    rw [LinearMap.det_toMatrix]
  set A := LinearMap.toMatrix G2.eb.toBasis G2.eb.toBasis (M : E7 →ₗ[ℝ] E7) with hAdef
  have : (Matrix.of fun i j : Fin 7 => inner ℝ (M (E7.e i)) (M (E7.e j))) = A.transpose * A := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hA, E7.inner_eq]
  rw [this, Matrix.det_mul, Matrix.det_transpose, hdet, sq]

/-- Symmetric bilinear form `(u, v) ↦ G (T u) (T v)` for a symmetric bilinear function. -/
noncomputable def vbxBil (f : E7 → E7 → ℝ) (h1 : ∀ a b c, f (a + b) c = f a c + f b c)
    (h2 : ∀ (r : ℝ) a c, f (r • a) c = r * f a c) (h3 : ∀ a b c, f a (b + c) = f a b + f a c)
    (h4 : ∀ (r : ℝ) a c, f a (r • c) = r * f a c) : E7 →ₗ[ℝ] E7 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ f h1 h2 h3 h4

theorem vbxBil_apply (f : E7 → E7 → ℝ) h1 h2 h3 h4 (a b : E7) : vbxBil f h1 h2 h3 h4 a b = f a b := rfl

theorem vbx_sqrt_pow7 {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : Real.sqrt (c ^ 7 * x ^ 2) = Real.sqrt c ^ 7 * |x| := by
  have h : Real.sqrt (c ^ 7) = Real.sqrt c ^ 7 := by
    have : c ^ 7 = (Real.sqrt c ^ 7) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hc]
    rw [this]; exact Real.sqrt_sq (by positivity)
  rw [Real.sqrt_mul (by positivity), h, Real.sqrt_sq_eq_abs]

/-- Bilinear form `(u,v) ↦ formInner w (T u) (T v)`. -/
noncomputable def vbxB1 (w : Alt 3) (T : E7 →L[ℝ] E7) : E7 →ₗ[ℝ] E7 →ₗ[ℝ] ℝ :=
  vbxBil (fun u v => Assembly.formInner w (T u) (T v))
    (fun a b c => by beta_reduce; rw [map_add, map_add, ContinuousLinearMap.add_apply])
    (fun r a c => by beta_reduce; rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul])
    (fun a b c => by beta_reduce; rw [map_add, map_add])
    (fun r a c => by beta_reduce; rw [map_smul, map_smul, smul_eq_mul])

/-- Bilinear form `(u,v) ↦ c ⟪C u, C v⟫`. -/
noncomputable def vbxB2 (c : ℝ) (C : E7 →L[ℝ] E7) : E7 →ₗ[ℝ] E7 →ₗ[ℝ] ℝ :=
  vbxBil (fun u v => c * inner ℝ (C u) (C v))
    (fun a b c' => by beta_reduce; rw [map_add, inner_add_left, mul_add])
    (fun r a c' => by beta_reduce; rw [map_smul, real_inner_smul_left]; ring)
    (fun a b c' => by beta_reduce; rw [map_add, inner_add_right, mul_add])
    (fun r a c' => by beta_reduce; rw [map_smul, real_inner_smul_right]; ring)

theorem vbxB1_apply (w : Alt 3) (T : E7 →L[ℝ] E7) (u v : E7) :
    vbxB1 w T u v = Assembly.formInner w (T u) (T v) := rfl

theorem vbxB2_apply (c : ℝ) (C : E7 →L[ℝ] E7) (u v : E7) :
    vbxB2 c C u v = c * inner ℝ (C u) (C v) := rfl

theorem vbx_formInner_nonneg (w : Alt 3) (v : E7) : 0 ≤ Assembly.formInner w v v := by
  rw [Assembly.formInner_apply]; exact real_inner_self_nonneg

theorem vbx_gram_cmp_upper (w : Alt 3) (T C d : E7 →L[ℝ] E7) {Cm : ℝ} (hCm : 0 ≤ Cm)
    (hle : ∀ v, Assembly.formInner w (T v) (T v) ≤ Cm * ‖C v‖ ^ 2) :
    Real.sqrt (Matrix.of fun i j : Fin 7 => Assembly.formInner w (T (d (E7.e i))) (T (d (E7.e j)))).det ≤
      Real.sqrt Cm ^ 7 * |(C.comp d).det| := by
  have h := vg_det_gram_le (vbxB1 w T) (vbxB2 1 C)
    (fun u v => by rw [vbxB1_apply, vbxB1_apply]; exact Assembly.formInner_symm w _ _)
    (fun u v => by rw [vbxB2_apply, vbxB2_apply, one_mul, one_mul]; exact real_inner_comm _ _)
    (fun v => by rw [vbxB1_apply]; exact vbx_formInner_nonneg w _) hCm
    (fun v => by
      rw [vbxB1_apply, vbxB2_apply, one_mul, real_inner_self_eq_norm_sq]
      exact hle v) (fun i => d (E7.e i))
  simp only [vbxB1_apply, vbxB2_apply, one_mul, Fintype.card_fin] at h
  have h2 : (Matrix.of fun i j : Fin 7 => inner ℝ (C (d (E7.e i))) (C (d (E7.e j)))).det =
      (C.comp d).det ^ 2 := vbx_gram_det (C.comp d)
  rw [h2] at h
  calc _ ≤ Real.sqrt (Cm ^ 7 * (C.comp d).det ^ 2) := Real.sqrt_le_sqrt h
    _ = _ := vbx_sqrt_pow7 hCm _

theorem vbx_gram_cmp_lower (w : Alt 3) (T C d : E7 →L[ℝ] E7) {c : ℝ} (hc : 0 ≤ c)
    (hge : ∀ v, c * ‖C v‖ ^ 2 ≤ Assembly.formInner w (T v) (T v)) :
    Real.sqrt c ^ 7 * |(C.comp d).det| ≤
      Real.sqrt (Matrix.of fun i j : Fin 7 => Assembly.formInner w (T (d (E7.e i))) (T (d (E7.e j)))).det := by
  have h := vg_det_gram_le (vbxB2 c C) (vbxB1 w T)
    (fun u v => by rw [vbxB2_apply, vbxB2_apply, real_inner_comm])
    (fun u v => by rw [vbxB1_apply, vbxB1_apply]; exact Assembly.formInner_symm w _ _)
    (fun v => by rw [vbxB2_apply]; exact mul_nonneg hc real_inner_self_nonneg) zero_le_one
    (fun v => by
      rw [vbxB1_apply, vbxB2_apply, one_mul, real_inner_self_eq_norm_sq]
      exact hge v) (fun i => d (E7.e i))
  simp only [vbxB1_apply, vbxB2_apply, one_mul, Fintype.card_fin, one_pow] at h
  have h2 : (Matrix.of fun i j : Fin 7 => c * inner ℝ (C (d (E7.e i))) (C (d (E7.e j)))).det =
      c ^ 7 * (C.comp d).det ^ 2 := by
    have : (Matrix.of fun i j : Fin 7 => c * inner ℝ (C (d (E7.e i))) (C (d (E7.e j)))) =
        c • (Matrix.of fun i j : Fin 7 => inner ℝ (C (d (E7.e i))) (C (d (E7.e j)))) := by
      ext i j; simp
    have h3 : (Matrix.of fun i j : Fin 7 => inner ℝ (C (d (E7.e i))) (C (d (E7.e j)))).det =
      (C.comp d).det ^ 2 := vbx_gram_det (C.comp d)
    rw [this, Matrix.det_smul, h3]
    simp
  rw [h2] at h
  calc _ = Real.sqrt (c ^ 7 * (C.comp d).det ^ 2) := (vbx_sqrt_pow7 hc _).symm
    _ ≤ _ := Real.sqrt_le_sqrt h

theorem vbx_coframeSq_eq (I : ConstructionInput) (p : BulkCover I.D) (v : E7) :
    coframeSq p v = ‖cofr I p v‖ ^ 2 := by
  rw [E7.norm_sq_eq, Fin.sum_univ_succ]
  simp only [coord_cofr, coframeSq, ← sq]
  rfl

section Pointwise

variable {I : ConstructionInput} {K : ℝ → ℝ}

/-- The bulk Riemannian Jacobian bounded above by the coframe Jacobian. -/
theorem vbx_J_upper (S : ApproxSolution I (l4Inputs I) K) (hgs : I.P.gs < I.P.LT)
    (hLb : I.P.LT < Scales.Lb I.P) (hτ : Scales.τ₀ I.P ≠ 0) (f : E7 → BulkCover I.D) (x : E7)
    (hf : MDifferentiableAt 𝓘₇ 𝓘₇ f x)
    (hproj : ∀ᶠ y in 𝓝 x, toE6 (bulkProj I.D (f y)) = first6' y)
    (hθ : atPoint (thetaCover I.D).val (f x) ![mfderiv 𝓘₇ 𝓘₇ f x (E7.e 6)] = I.P.gs)
    {Cm : ℝ} (hCm : 0 ≤ Cm)
    (hcmp : ∀ v : E7, Assembly.formInner (atPoint S.φ (bulkMap I (f x))) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) (f x) v)
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) (f x) v) ≤ Cm * coframeSq (f x) v) :
    TauCeti.riemannianJacobian (I := 𝓘₇) G2.eb.toBasis
        (fun y => TauCeti.WithMetric.toWithMetric (Assembly.formMetric (S.datum hgs hLb hτ))
          (bulkMap I (f y))) x ≤
      Real.sqrt Cm ^ 7 * (I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2) := by
  set D := S.datum hgs hLb hτ with hD
  have hbm : MDifferentiableAt 𝓘₇ 𝓘₇ (bulkMap I) (f x) :=
    ((bulkMap_smooth I) (f x)).mdifferentiableAt (by simp)
  let G : E7 → D.M := fun y => bulkMap I (f y)
  have hG0 : MDifferentiableAt 𝓘₇ 𝓘₇ (bulkMap I ∘ f) x := hbm.comp x hf
  have hG : MDifferentiableAt 𝓘₇ 𝓘₇ G x := hG0
  have hc := mfderiv_comp x hbm hf
  set T : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ (bulkMap I) (f x) with hT
  set d : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ f x with hd
  have hdG : ∀ v : E7, (mfderiv 𝓘₇ 𝓘₇ G x v : E7) = T (d v) := fun v =>
    congrArg (fun L => (L v : E7)) hc
  refine (vbx_jac_eq D G x hG).trans_le ?_
  have hmat : (Matrix.of fun i j : Fin 7 => Assembly.formInner (atPoint D.φ (G x))
        (mfderiv 𝓘₇ 𝓘₇ G x (E7.e i)) (mfderiv 𝓘₇ 𝓘₇ G x (E7.e j))) =
      Matrix.of fun i j : Fin 7 => Assembly.formInner (atPoint S.φ (bulkMap I (f x)))
        (T (d (E7.e i))) (T (d (E7.e j))) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [hdG, hdG]
    rfl
  rw [hmat]
  refine (vbx_gram_cmp_upper (atPoint S.φ (bulkMap I (f x))) T (cofr I (f x)) d hCm ?_).trans ?_
  · intro v
    rw [← vbx_coframeSq_eq]
    exact hcmp v
  · have := vbx_cofr_det I f x hf hproj hθ
    refine le_of_eq ?_
    have h' : |((cofr I (f x)).comp d).det| = I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2 := this
    rw [h']

/-- The bulk Riemannian Jacobian bounded below by the coframe Jacobian. -/
theorem vbx_J_lower (S : ApproxSolution I (l4Inputs I) K) (hgs : I.P.gs < I.P.LT)
    (hLb : I.P.LT < Scales.Lb I.P) (hτ : Scales.τ₀ I.P ≠ 0) (f : E7 → BulkCover I.D) (x : E7)
    (hf : MDifferentiableAt 𝓘₇ 𝓘₇ f x)
    (hproj : ∀ᶠ y in 𝓝 x, toE6 (bulkProj I.D (f y)) = first6' y)
    (hθ : atPoint (thetaCover I.D).val (f x) ![mfderiv 𝓘₇ 𝓘₇ f x (E7.e 6)] = I.P.gs)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hcmp : ∀ v : E7, c * coframeSq (f x) v ≤ Assembly.formInner (atPoint S.φ (bulkMap I (f x)))
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) (f x) v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) (f x) v)) :
    Real.sqrt c ^ 7 * (I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2) ≤
      TauCeti.riemannianJacobian (I := 𝓘₇) G2.eb.toBasis
        (fun y => TauCeti.WithMetric.toWithMetric (Assembly.formMetric (S.datum hgs hLb hτ))
          (bulkMap I (f y))) x := by
  set D := S.datum hgs hLb hτ with hD
  have hbm : MDifferentiableAt 𝓘₇ 𝓘₇ (bulkMap I) (f x) :=
    ((bulkMap_smooth I) (f x)).mdifferentiableAt (by simp)
  let G : E7 → D.M := fun y => bulkMap I (f y)
  have hG0 : MDifferentiableAt 𝓘₇ 𝓘₇ (bulkMap I ∘ f) x := hbm.comp x hf
  have hG : MDifferentiableAt 𝓘₇ 𝓘₇ G x := hG0
  have hc := mfderiv_comp x hbm hf
  set T : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ (bulkMap I) (f x) with hT
  set d : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ f x with hd
  have hdG : ∀ v : E7, (mfderiv 𝓘₇ 𝓘₇ G x v : E7) = T (d v) := fun v =>
    congrArg (fun L => (L v : E7)) hc
  refine le_of_le_of_eq ?_ (vbx_jac_eq D G x hG).symm
  have hmat : (Matrix.of fun i j : Fin 7 => Assembly.formInner (atPoint D.φ (G x))
        (mfderiv 𝓘₇ 𝓘₇ G x (E7.e i)) (mfderiv 𝓘₇ 𝓘₇ G x (E7.e j))) =
      Matrix.of fun i j : Fin 7 => Assembly.formInner (atPoint S.φ (bulkMap I (f x)))
        (T (d (E7.e i))) (T (d (E7.e j))) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [hdG, hdG]
    rfl
  rw [hmat]
  refine le_trans ?_ (vbx_gram_cmp_lower (atPoint S.φ (bulkMap I (f x))) T (cofr I (f x)) d hc0 ?_)
  · have := vbx_cofr_det I f x hf hproj hθ
    refine le_of_eq ?_
    have h' : |((cofr I (f x)).comp d).det| = I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2 := this
    rw [h']
  · intro v
    rw [← vbx_coframeSq_eq]
    exact hcmp v

end Pointwise

end Approx
end EinsteinSmallDiameter
