import EinsteinSmallDiameter.Construction.AtiyahHitchin
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Squared

/-!
# The Levi-Civita connection on differential forms, dimension 4 (copy of `NearlyParallel/FormConnection.lean` with `E7 -> E4`)

This is a verbatim copy (model space `E4` of the Atiyah–Hitchin manifold, namespace `Existence.Form4`), made for
`ricciFlat`; it compiles unchanged, so the E7 development is dimension-free.

A real `k`-form `α` is read as the section `x ↦ (α x).toContinuousMultilinearMap` of the bundle of
continuous multilinear maps `(T_xM)^k → ℝ` (`toMult`), and differentiated with Tau Ceti's
connection induced by the Levi-Civita connection on `TM` and the trivial connection on `M × ℝ`
(`formCov`, `covForm`). This file contains the differential-geometric lemmas:

* D1 `contMDiff_toMult`: a smooth form is a smooth multilinear section;
* D2 `exists_parallelAt`: every tangent vector extends to a smooth field parallel at the point;
* D3 `mlieBracket_eq_zero_of_parallelAt`: fields parallel at `x` commute at `x`;
* D4 `covForm_apply_of_parallelAt`: on fields parallel at `x`, `(∇_v α)(Y(x)) = v(α(Y))`;
* D5 `covForm_eq_zero_of_eq`: `∇_v α` is alternating;
* D6 `mextDeriv_eq_alt_covForm`: `dα = alt ∇α`;
* D7 `curvatureTensor_formCov_apply`: curvature of `formCov` acts by `-` the derivation action;
* the Ricci identity on forms `secondCov_sub_swap_apply` and the second derivative along a
  parallel field `secondCov_apply_of_parallelAt` (assembly from D1, D7).
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Bundle CovariantDerivative

set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace Form4
open EinsteinSmallDiameter.Construction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

variable (M) in
/-- The fibre at `x` of the bundle of real multilinear maps of `k` tangent vectors. -/
abbrev MultFib (k : ℕ) (x : M) : Type :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, E4) x) (Bundle.Trivial M ℝ x)

/-- A `k`-form read as a section of the bundle of multilinear maps (forgetting alternation). -/
def toMult {k : ℕ} (α : TauCeti.RoughForm 𝓘(ℝ, E4) M ℝ k) (x : M) : MultFib M k x :=
  (α x).toContinuousMultilinearMap

@[simp] theorem toMult_apply {k : ℕ} (α : TauCeti.RoughForm 𝓘(ℝ, E4) M ℝ k) (x : M)
    (w : Fin k → TangentSpace 𝓘(ℝ, E4) x) : toMult α x w = α x w := rfl

variable (M) in
/-- The Levi-Civita connection on `k`-tensors: Tau Ceti's connection induced on the bundle of
continuous multilinear maps `(TM)^k → ℝ` by `leviCivitaConnection` and the trivial connection
`d` on `M × ℝ`. Evaluation rule: `(∇_v A)(s) = v(A(s)) - ∑ᵢ A(…, ∇_v sᵢ, …)`. -/
noncomputable abbrev formCov (k : ℕ) :
    CovariantDerivative 𝓘(ℝ, E4) (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E4) ℝ)
      (MultFib M k) :=
  (leviCivitaConnection 𝓘(ℝ, E4) M).continuousMultilinearMap (Fin k)
    (CovariantDerivative.trivial (I := 𝓘(ℝ, E4)) (M := M) ℝ)

/-- The covariant derivative `∇_v α` at `x` of a `k`-form, as a multilinear map. -/
noncomputable def covForm {k : ℕ} (α : TauCeti.RoughForm 𝓘(ℝ, E4) M ℝ k) (x : M)
    (v : TangentSpace 𝓘(ℝ, E4) x) : MultFib M k x :=
  formCov M k (toMult α) x v

/-- **D1.** A smooth `k`-form is a smooth section of the bundle of multilinear maps.

Proof idea: smoothness of a multilinear section can be tested by applying it to smooth sections
(`TauCeti.Manifold.contMDiff_continuousMultilinearMap_iff`, file
`TauCeti/Geometry/Manifold/VectorBundle/ContinuousMultilinearMap/LocalFrame.lean`); for a form the
application is `α(s₁,…,s_k)`, smooth by the corresponding criterion for alternating sections (see
the smoothness-testing lemmas used in `TauCeti/Geometry/Manifold/Riemannian/HodgeStar.lean`, e.g.
`TauCeti.contMDiffAt_continuousAlternatingMap_apply`), or directly: the fibrewise map
`toContinuousMultilinearMap` is a continuous linear map between the model fibres commuting with
the trivializations. -/
theorem contMDiff_toMult {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) :
    ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E4) ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E4) ℝ)
        (E := MultFib M k) x (toMult α.val x)) := by
  refine (TauCeti.Manifold.contMDiff_continuousMultilinearMap_iff (I := 𝓘(ℝ, E4))
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x) (W := Bundle.Trivial M ℝ) (toMult α.val)).2 ?_
  intro s hs
  exact ContMDiff.continuousAlternatingMap_bundle_apply (b := id) (v := s) α.contMDiff hs

/-- **D2.** Every tangent vector `v ∈ T_xM` extends to a smooth vector field `V` with
`∇V(x) = 0`.

Proof idea: `TauCeti.Manifold.exists_contMDiff_geodesicFrame` applied to any orthonormal basis
`b` of `T_xM` (e.g. `stdOrthonormalBasis`, reindexed by `Fin 7`) gives smooth fields `e i` with
`e i x = b i` and `leviCivitaConnection (e i) x = 0`; take `V = ∑ i, ⟪b i, v⟫ • e i` (constant
coefficients: Leibniz with constant functions, additivity of the connection), and
`b.sum_repr'`-type expansion for `V x = v`. -/
theorem exists_parallelAt (x : M) (v : TangentSpace 𝓘(ℝ, E4) x) :
    ∃ V : Π y : M, TangentSpace 𝓘(ℝ, E4) y, ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (V y)) ∧ V x = v ∧
      leviCivitaConnection 𝓘(ℝ, E4) M V x = 0 := by
  classical
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E4) x)
  obtain ⟨e, he1, -, he3, he4⟩ := TauCeti.Manifold.exists_contMDiff_geodesicFrame (I := 𝓘(ℝ, E4)) (M := M) b
  let c : _ → ℝ := fun i ↦ ⟪b i, v⟫
  refine ⟨∑ i, c i • e i, ?_, ?_, ?_⟩
  · have h1 : ∀ i, ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
        (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y ((c i • e i) y)) :=
      fun i ↦ ContMDiff.smul_section (f := fun _ : M ↦ c i) contMDiff_const (he1 i)
    have := ContMDiff.sum_section (I := 𝓘(ℝ, E4)) (n := ∞) (s := Finset.univ)
      (t := fun i y ↦ (c i • e i) y) (fun i _ ↦ h1 i)
    simpa [Finset.sum_apply] using this
  · simp [he4, c, b.sum_repr']
  · rw [(leviCivitaConnection 𝓘(ℝ, E4) M).isCovariantDerivativeOnUniv.sum_smul_const c
      (fun i _ ↦ (he1 i).mdifferentiableAt (by simp))]
    simp [he3]

/-- **D3.** Two vector fields differentiable and parallel at `x` have vanishing Lie bracket at
`x` (`[V,W] = ∇_V W - ∇_W V` for the torsion-free Levi-Civita connection). -/
theorem mlieBracket_eq_zero_of_parallelAt {x : M} {V W : Π y : M, TangentSpace 𝓘(ℝ, E4) y}
    (hV : MDifferentiableAt 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4))
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (V y)) x) (hW : MDifferentiableAt 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4))
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (W y)) x)
    (hV0 : leviCivitaConnection 𝓘(ℝ, E4) M V x = 0)
    (hW0 : leviCivitaConnection 𝓘(ℝ, E4) M W x = 0) :
    VectorField.mlieBracket 𝓘(ℝ, E4) V W x = 0 := by
  have h := (CovariantDerivative.torsion_eq_zero_iff (leviCivitaConnection 𝓘(ℝ, E4) M)).1
    (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E4)) hV hW
  rw [← h, hV0, hW0]
  simp

/-- **D4.** On fields `Y i` differentiable and parallel at `x`, the covariant derivative of a
smooth form is the directional derivative of the evaluation:
`(∇_v α)(Y₁(x), …, Y_k(x)) = v(α(Y₁, …, Y_k))`.

Proof idea: `CovariantDerivative.continuousMultilinearMap_apply` (needs D1 for the
differentiability of `toMult α`), `CovariantDerivative.trivial_apply`; the correction terms
contain `leviCivitaConnection (Y i) x v = 0`, and a multilinear map with a zero argument
vanishes (`ContinuousMultilinearMap.map_coord_zero`). -/
theorem covForm_apply_of_parallelAt {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) {x : M}
    {Y : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E4) y} (hY : ∀ i, MDifferentiableAt 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4))
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (Y i y)) x)
    (hY0 : ∀ i, leviCivitaConnection 𝓘(ℝ, E4) M (Y i) x = 0) (v : TangentSpace 𝓘(ℝ, E4) x) :
    covForm α.val x v (fun i ↦ Y i x) = mvfderiv 𝓘(ℝ, E4) (fun y ↦ α.val y (fun i ↦ Y i y)) x v := by
  classical
  have hA := (contMDiff_toMult α).mdifferentiableAt (x := x) (by simp)
  have h := CovariantDerivative.continuousMultilinearMap_apply
    (leviCivitaConnection 𝓘(ℝ, E4) M) (CovariantDerivative.trivial (I := 𝓘(ℝ, E4)) (M := M) ℝ)
    hA hY v
  unfold covForm
  rw [h]
  have h0 : ∀ i, (leviCivitaConnection 𝓘(ℝ, E4) M) (Y i) x v = 0 := fun i => by
    rw [hY0 i]; rfl
  simp only [h0]
  have h1 : ∀ i : Fin k, (toMult (α.val) x) (Function.update (fun j => Y j x) i 0) = 0 :=
    fun i => (toMult α.val x).map_coord_zero i (by simp)
  simp only [h1, Finset.sum_const_zero, sub_zero]
  rfl

/-- **D5.** `∇_v α` is alternating: it vanishes when two arguments are equal.

Proof idea: extend each `w i` by D2, choosing the extension as a function of the vector
(`fun i ↦ V (w i)` with `V` from `Classical.choose`), so equal vectors get equal fields; then the
function `y ↦ α y (Y · y)` is identically `0` (`ContinuousAlternatingMap.map_eq_zero_of_eq`), its
derivative is `0`, and D4 concludes. -/
theorem covForm_eq_zero_of_eq {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) (x : M)
    (v : TangentSpace 𝓘(ℝ, E4) x) (w : Fin k → TangentSpace 𝓘(ℝ, E4) x) {i j : Fin k}
    (hw : w i = w j) (hij : i ≠ j) : covForm α.val x v w = 0 := by
  classical
  have hex := fun u : TangentSpace 𝓘(ℝ, E4) x ↦ exists_parallelAt x u
  choose Yf hYf1 hYf2 hYf3 using hex
  have hD4 := covForm_apply_of_parallelAt α (x := x) (Y := fun l ↦ Yf (w l))
    (fun l ↦ (hYf1 (w l)).mdifferentiableAt (by simp)) (fun l ↦ hYf3 (w l)) v
  have hzero : (fun y ↦ α.val y (fun l ↦ Yf (w l) y)) = fun _ ↦ 0 := by
    funext y
    exact (α.val y).map_eq_zero_of_eq _ (i := i) (j := j) (by simp only [hw]) hij
  have hw' : (fun l ↦ Yf (w l) x) = w := funext fun l ↦ hYf2 (w l)
  rw [hw'] at hD4
  rw [hD4, hzero]
  exact congrArg (fun L ↦ L v) (mvfderiv_const (I := 𝓘(ℝ, E4)) (M := M) (0 : ℝ) (x := x))

/-- `∇_v α` as a continuous alternating map (D5). -/
noncomputable def covFormAlt {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) (x : M)
    (v : TangentSpace 𝓘(ℝ, E4) x) :
    TangentSpace 𝓘(ℝ, E4) x [⋀^Fin k]→L[ℝ] Bundle.Trivial M ℝ x :=
  { covForm α.val x v with
    map_eq_zero_of_eq' := fun w _ _ hw hij ↦ covForm_eq_zero_of_eq α x v w hw hij }

@[simp] theorem covFormAlt_apply {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) (x : M)
    (v : TangentSpace 𝓘(ℝ, E4) x) (w : Fin k → TangentSpace 𝓘(ℝ, E4) x) :
    covFormAlt α x v w = covForm α.val x v w := rfl

/-- **D6. `d = alt ∇`**: for a smooth `(n+1)`-form and tangent vectors
`w₀, …, w_{n+1}` at `x`,
`dα_x(w) = ∑ᵢ (-1)ⁱ (∇_{wᵢ} α)(w₀, …, ŵᵢ, …, w_{n+1})`.

Proof idea: extend the `wᵢ` to smooth fields `Wᵢ` parallel at `x` (D2); their brackets vanish
at `x` (D3), so `TauCeti.mextDeriv_apply_vectorField_of_mlieBracket_eq_zero` (with
`α.mdifferentiableAt x`-type differentiability, see the proof of
`TauCeti.SmoothForm.mextDeriv_apply_vectorField`) gives `∑ᵢ (-1)ⁱ Wᵢ(α(W without i))`; the fields
`Fin.removeNth i W` are parallel at `x`, so D4 rewrites each term. -/
theorem mextDeriv_eq_alt_covForm {n : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ (n + 1)) (x : M)
    (w : Fin (n + 2) → TangentSpace 𝓘(ℝ, E4) x) :
    TauCeti.mextDeriv α.val x w =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) • covForm α.val x (w i) (i.removeNth w) := by
  classical
  have hex := fun u : TangentSpace 𝓘(ℝ, E4) x ↦ exists_parallelAt x u
  choose Yf hYf1 hYf2 hYf3 using hex
  let W : Fin (n + 2) → Π y : M, TangentSpace 𝓘(ℝ, E4) y := fun i ↦ Yf (w i)
  have hW : ∀ i, MDifferentiableAt 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4))
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (W i y)) x :=
    fun i ↦ (hYf1 (w i)).mdifferentiableAt (by simp)
  have hbr : ∀ i j, VectorField.mlieBracket 𝓘(ℝ, E4) (W i) (W j) x = 0 :=
    fun i j ↦ mlieBracket_eq_zero_of_parallelAt (hW i) (hW j) (hYf3 _) (hYf3 _)
  have h := TauCeti.mextDeriv_apply_vectorField_of_mlieBracket_eq_zero
    (φ := α.val) (V := W) (α.mdifferentiableAt x) hW hbr
  have hw' : (W · x) = w := funext fun l ↦ hYf2 (w l)
  rw [hw'] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd := covForm_apply_of_parallelAt α (x := x) (Y := fun j ↦ W (i.succAbove j))
    (fun j ↦ hW _) (fun j ↦ hYf3 _) (w i)
  have hx : (fun j ↦ W (i.succAbove j) x) = i.removeNth w := funext fun l ↦ hYf2 _
  rw [hx] at hd
  rw [hd]
  have hwi : W i x = w i := hYf2 _
  rw [hwi]
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

/-- The evaluation rule of `formCov` at a point `y`, for a smooth multilinear section `A` and
smooth fields `sᵢ`: `(∇_v A)(s(y)) = v(A(s)) - ∑ᵢ A(…, ∇_v sᵢ, …)`. Auxiliary for D7. -/
theorem formCov_apply_rule {k : ℕ} {A : Π y : M, MultFib M k y}
    (hA : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E4) ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E4) ℝ)
        (E := MultFib M k) x (A x)))
    {s : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E4) y}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (s i y)))
    (y : M) (v : TangentSpace 𝓘(ℝ, E4) y) :
    formCov M k A y v (fun i ↦ s i y) =
      mvfderiv 𝓘(ℝ, E4) (fun z ↦ A z (fun i ↦ s i z)) y v -
        ∑ i, A y (Function.update (fun j ↦ s j y) i
          (leviCivitaConnection 𝓘(ℝ, E4) M (s i) y v)) := by
  classical
  exact CovariantDerivative.continuousMultilinearMap_apply
    (leviCivitaConnection 𝓘(ℝ, E4) M) (CovariantDerivative.trivial (I := 𝓘(ℝ, E4)) (M := M) ℝ)
    (hA.mdifferentiableAt (by simp)) (fun i ↦ (hs i).mdifferentiableAt (by simp)) v

/-- A smooth multilinear section applied to smooth fields is a smooth section of the trivial
line bundle. Auxiliary for D7. -/
theorem contMDiff_eval_mult {k : ℕ} {A : Π y : M, MultFib M k y}
    (hA : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E4) ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E4) ℝ)
        (E := MultFib M k) x (A x)))
    {s : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E4) y}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (s i y))) :
    ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (A y (fun i ↦ s i y))) :=
  hA.continuousMultilinearMap_bundle_apply hs


/-- Second derivative of a multilinear section along fields `X`, `Y`, evaluated on smooth fields
`sᵢ` which are parallel at `x`:
`(∇_X ∇_Y A)(s) = X(Y(A(s))) - ∑ᵢ A(…, ∇_X ∇_Y sᵢ, …)` at `x`. Auxiliary for D7. -/
theorem formCov_second_aux {k : ℕ} (x : M) {A : Π y : M, MultFib M k y}
    (hA : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E4) ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E4) ℝ)
        (E := MultFib M k) x (A x)))
    {s : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E4) y}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (s i y)))
    (hs0 : ∀ i, leviCivitaConnection 𝓘(ℝ, E4) M (s i) x = 0)
    {X Y : Π y : M, TangentSpace 𝓘(ℝ, E4) y}
    (hY : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (Y y))) :
    formCov M k (fun y ↦ formCov M k A y (Y y)) x (X x) (fun i ↦ s i x) =
      mvfderiv 𝓘(ℝ, E4) (fun y ↦ mvfderiv 𝓘(ℝ, E4) (fun z ↦ A z (fun i ↦ s i z)) y (Y y)) x (X x) -
        ∑ i, A x (Function.update (fun j ↦ s j x) i
          (leviCivitaConnection 𝓘(ℝ, E4) M (fun y ↦ leviCivitaConnection 𝓘(ℝ, E4) M (s i) y (Y y)) x
            (X x))) := by
  classical
  -- the section `B = ∇_Y A`
  have hB := (formCov M k).contMDiff_apply (n := ∞) (σ := A) hY (by simpa using hA)
  have h1 := formCov_apply_rule hB hs x (X x)
  have h0 : ∀ i, (leviCivitaConnection 𝓘(ℝ, E4) M) (s i) x (X x) = 0 := fun i => by
    rw [hs0 i]; rfl
  have h0' : ∀ i, (formCov M k A x (Y x)) (Function.update (fun j ↦ s j x) i
      ((leviCivitaConnection 𝓘(ℝ, E4) M) (s i) x (X x))) = 0 := fun i => by
    rw [h0 i]
    exact (formCov M k A x (Y x)).map_coord_zero i (by simp)
  simp only [h0', Finset.sum_const_zero, sub_zero] at h1
  rw [h1]
  -- the function `z ↦ (∇_Y A)(s) z`
  have hfun : (fun z ↦ formCov M k A z (Y z) (fun i ↦ s i z)) = fun z ↦
      mvfderiv 𝓘(ℝ, E4) (fun z ↦ A z (fun i ↦ s i z)) z (Y z) - ∑ i, A z (Function.update (fun j ↦ s j z) i
          (leviCivitaConnection 𝓘(ℝ, E4) M (s i) z (Y z))) :=
    funext fun z ↦ formCov_apply_rule hA hs z (Y z)
  rw [hfun]
  set σ : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E4) y :=
    fun i y ↦ leviCivitaConnection 𝓘(ℝ, E4) M (s i) y (Y y) with hσdef
  have hσ : ∀ i, ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (σ i y)) := fun i ↦
    (leviCivitaConnection 𝓘(ℝ, E4) M).contMDiff_apply (n := ∞) hY (by simpa using hs i)
  have hupd (i : Fin k) : ∀ j, ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y
        (Function.update s i (σ i) j y)) := by
    intro j
    rcases eq_or_ne j i with rfl | hji
    · simpa using hσ j
    · simpa [hji] using hs j
  have hg : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (A y (fun i ↦ s i y))) :=
    contMDiff_eval_mult hA hs
  have hd1 : MDifferentiableAt 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, ℝ))
      (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y
        (mvfderiv 𝓘(ℝ, E4) (fun z ↦ A z (fun i ↦ s i z)) y (Y y))) x :=
    (((CovariantDerivative.trivial (I := 𝓘(ℝ, E4)) (M := M) ℝ).contMDiff_apply (n := ∞) hY
      (σ := fun z ↦ A z (fun i ↦ s i z)) (by simpa using hg)).mdifferentiableAt (by simp))
  have hupdeq : ∀ i y, (fun j ↦ Function.update s i (σ i) j y) =
      Function.update (fun j ↦ s j y) i (σ i y) := fun i y ↦
    funext fun j ↦ Function.apply_update (fun _ σ ↦ σ y) s i (σ i) j
  have hhi : ∀ i, ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y
        (A y (Function.update (fun j ↦ s j y) i (σ i y)))) := by
    intro i
    have := contMDiff_eval_mult hA (hupd i)
    refine this.congr fun y ↦ ?_
    rw [hupdeq i y]
  have hder : ∀ i, mvfderiv 𝓘(ℝ, E4)
      (fun y ↦ A y (Function.update (fun j ↦ s j y) i (σ i y))) x (X x) =
      A x (Function.update (fun j ↦ s j x) i
        (leviCivitaConnection 𝓘(ℝ, E4) M (σ i) x (X x))) := by
    intro i
    have h := CovariantDerivative.covariantDerivative_continuousMultilinearMap_apply
      (leviCivitaConnection 𝓘(ℝ, E4) M) (CovariantDerivative.trivial (I := 𝓘(ℝ, E4)) (M := M) ℝ)
      (hA.mdifferentiableAt (x := x) (by simp)) (s := Function.update s i (σ i))
      (fun j ↦ (hupd i j).mdifferentiableAt (by simp)) (X x)
    simp only [hupdeq] at h
    have hσx : σ i x = 0 := by
      simp only [hσdef]; rw [hs0 i]; rfl
    change (CovariantDerivative.trivial (I := 𝓘(ℝ, E4)) (M := M) ℝ)
      (fun y ↦ A y (Function.update (fun j ↦ s j y) i (σ i y))) x (X x) = _
    rw [h, hσx]
    have e1 : (formCov M k A x (X x)) (Function.update (fun j ↦ s j x) i 0) = 0 :=
      (formCov M k A x (X x)).map_coord_zero i (by simp)
    rw [e1, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [Function.update_idem]
      simp
    · intro j _ hji
      have : (leviCivitaConnection 𝓘(ℝ, E4) M (Function.update s i (σ i) j) x) (X x) = 0 := by
        rw [Function.update_of_ne hji, hs0 j]; rfl
      rw [this]
      exact (A x).map_coord_zero j (by simp)
    · simp
  have hsumsm : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y
        (∑ i, A y (Function.update (fun j ↦ s j y) i (σ i y)))) :=
    ContMDiff.sum_section (t := fun i y ↦ A y (Function.update (fun j ↦ s j y) i (σ i y)))
      fun i _ ↦ hhi i
  have hT := (CovariantDerivative.trivial (I := 𝓘(ℝ, E4)) (M := M) ℝ).isCovariantDerivativeOnUniv
  have hsub := hT.sub (σ := fun y ↦ (mvfderiv 𝓘(ℝ, E4) (fun z ↦ A z (fun i ↦ s i z)) y (Y y) : ℝ))
    (σ' := fun y ↦ (∑ i, A y (Function.update (fun j ↦ s j y) i (σ i y)) : ℝ)) (x := x)
    hd1 (hsumsm.mdifferentiableAt (by simp))
  have hsum := hT.sum (s := Finset.univ) (x := x)
    (τ := fun i y ↦ (A y (Function.update (fun j ↦ s j y) i (σ i y)) : ℝ))
    (fun i _ ↦ (hhi i).mdifferentiableAt (by simp))
  have hsum2 : (CovariantDerivative.trivial (I := 𝓘(ℝ, E4)) (M := M) ℝ)
      (fun y ↦ ∑ i, A y (Function.update (fun j ↦ s j y) i (σ i y))) x (X x) =
      ∑ i, A x (Function.update (fun j ↦ s j x) i
        (leviCivitaConnection 𝓘(ℝ, E4) M (σ i) x (X x))) := by
    have hfn : (fun y ↦ ∑ i, A y (Function.update (fun j ↦ s j y) i (σ i y))) =
        ∑ i, fun y ↦ A y (Function.update (fun j ↦ s j y) i (σ i y)) := by
      funext y; simp [Finset.sum_apply]
    rw [hfn, hsum, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hder i
  have := congrArg (fun L ↦ L (X x)) hsub
  simp only [sub_apply] at this
  rw [hsum2] at this
  exact this


/-- On smooth fields parallel at `x`, `(∇_v A)(s(x)) = v(A(s))`. Auxiliary for D7. -/
theorem formCov_apply_of_parallel {k : ℕ} (x : M) {A : Π y : M, MultFib M k y}
    (hA : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E4) ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E4) ℝ)
        (E := MultFib M k) x (A x)))
    {s : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E4) y}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (s i y)))
    (hs0 : ∀ i, leviCivitaConnection 𝓘(ℝ, E4) M (s i) x = 0) (v : TangentSpace 𝓘(ℝ, E4) x) :
    formCov M k A x v (fun i ↦ s i x) =
      mvfderiv 𝓘(ℝ, E4) (fun z ↦ A z (fun i ↦ s i z)) x v := by
  classical
  rw [formCov_apply_rule hA hs x v]
  have h0 : ∀ i, (A x) (Function.update (fun j ↦ s j x) i
      ((leviCivitaConnection 𝓘(ℝ, E4) M) (s i) x v)) = 0 := fun i => by
    rw [hs0 i]
    exact (A x).map_coord_zero i (by simp)
  simp only [h0, Finset.sum_const_zero, sub_zero]

/-- **D7. Curvature of the connection on forms.** The curvature of `formCov` acts on a
multilinear map by minus the derivation action of the Riemann curvature:
`(R(u,v)A)(w) = -∑ᵢ A(w₁, …, R(u,v)wᵢ, …, w_k)` (the trivial connection is flat).

Proof idea: copy the proof of `CovariantDerivative.curvatureTensor_hom_apply`
(`TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/Curvature/Hom.lean`) with the
evaluation rule `CovariantDerivative.continuousMultilinearMap_apply` in place of `hom_apply`; the
target term is `(trivial ℝ).curvatureOperator … = 0` by
`CovariantDerivative.curvatureOperator_trivial`. Pick smooth extensions with
`exists_contMDiff_section_eq`. -/
theorem curvatureTensor_formCov_apply {k : ℕ} (x : M) (u v : TangentSpace 𝓘(ℝ, E4) x)
    (A : MultFib M k x) (w : Fin k → TangentSpace 𝓘(ℝ, E4) x) :
    (formCov M k).curvatureTensor x u v A w =
      -∑ i : Fin k, A (Function.update w i
        ((leviCivitaConnection 𝓘(ℝ, E4) M).curvatureTensor x u v (w i))) := by
  classical
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E4) E4 ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E4) E4 ∞ v
  obtain ⟨A, hA, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (V := MultFib M k) 𝓘(ℝ, E4)
    (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E4) ℝ) ∞ A
  have hex := fun u : TangentSpace 𝓘(ℝ, E4) x ↦ exists_parallelAt x u
  choose Yf hYf1 hYf2 hYf3 using hex
  have key : ∀ (s : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E4) y)
      (hs : ∀ i, ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
        (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (s i y)))
      (hs0 : ∀ i, leviCivitaConnection 𝓘(ℝ, E4) M (s i) x = 0),
      (formCov M k).curvatureTensor x (X x) (Y x) (A x) (fun i ↦ s i x) =
        -∑ i : Fin k, A x (Function.update (fun j ↦ s j x) i
          ((leviCivitaConnection 𝓘(ℝ, E4) M).curvatureTensor x (X x) (Y x) (s i x))) := by
    intro s hs hs0
    rw [curvatureTensor_apply (formCov M k) x hX hY hA, curvatureOperator_apply, sub_apply, sub_apply,
      formCov_second_aux x hA hs hs0 hY (X := X), formCov_second_aux x hA hs hs0 hX (X := Y),
      formCov_apply_of_parallel x hA hs hs0]
    have hR : ∀ i, (leviCivitaConnection 𝓘(ℝ, E4) M).curvatureTensor x (X x) (Y x) (s i x) =
        leviCivitaConnection 𝓘(ℝ, E4) M (fun y ↦ leviCivitaConnection 𝓘(ℝ, E4) M (s i) y (Y y)) x (X x) -
          leviCivitaConnection 𝓘(ℝ, E4) M (fun y ↦ leviCivitaConnection 𝓘(ℝ, E4) M (s i) y (X y)) x (Y x) := by
      intro i
      rw [curvatureTensor_apply _ x hX hY (hs i), curvatureOperator_apply, hs0 i]
      simp
    simp only [hR, ContinuousMultilinearMap.map_update_sub, Finset.sum_sub_distrib]
    have hg : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (A y (fun i ↦ s i y))) :=
      contMDiff_eval_mult hA hs
    have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact (by norm_num : (2 : ℕ∞ω) ≤ ∞)
    have : IsManifold 𝓘(ℝ, E4) (minSmoothness ℝ 2) M := IsManifold.of_le h2
    have hc := CovariantDerivative.curvatureOperator_trivial (I := 𝓘(ℝ, E4)) (M := M) (F := ℝ)
      (X := X) (Y := Y) (s := fun z ↦ A z (fun i ↦ s i z)) (x := x)
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
      (by
        have := Trivial.contMDiff_mk_iff.1 hg
        exact (this.2.of_le h2).contMDiffAt)
    rw [curvatureOperator_apply] at hc
    simp only [CovariantDerivative.trivial_apply] at hc
    linarith
  have := key (fun i ↦ Yf (w i)) (fun i ↦ hYf1 (w i)) (fun i ↦ hYf3 (w i))
  simp only [hYf2] at this
  exact this

/-- The Levi-Civita connection is torsion-free in the named form `IsTorsionFree`. -/
theorem isTorsionFree_leviCivita :
    (leviCivitaConnection 𝓘(ℝ, E4) M).IsTorsionFree :=
  (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
    (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E4))

/-- **Ricci identity on forms**: for a smooth form `α`,
`∇²α(u,v) - ∇²α(v,u) = -∑ᵢ α(…, R(u,v)wᵢ, …)`. Assembled from Tau Ceti's
`CovariantDerivative.secondCovariantDerivative_sub_swap_of_isTorsionFree`, D1 and D7. -/
theorem secondCov_sub_swap_apply {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E4) x) (w : Fin k → TangentSpace 𝓘(ℝ, E4) x) :
    (formCov M k).secondCovariantDerivative (leviCivitaConnection 𝓘(ℝ, E4) M) (toMult α.val)
        x u v w -
      (formCov M k).secondCovariantDerivative (leviCivitaConnection 𝓘(ℝ, E4) M) (toMult α.val)
        x v u w =
      -∑ i : Fin k, α.val x (Function.update w i
        ((leviCivitaConnection 𝓘(ℝ, E4) M).curvatureTensor x u v (w i))) := by
  have h := (formCov M k).secondCovariantDerivative_sub_swap_of_isTorsionFree
    (leviCivitaConnection 𝓘(ℝ, E4) M) isTorsionFree_leviCivita (contMDiff_toMult α) x u v
  rw [← sub_apply, h, curvatureTensor_formCov_apply]
  rfl

/-- The second covariant derivative of a form along a smooth field `V` parallel at `x`:
`∇²α(u, V x) = ∇_u (∇_V α)`. From `CovariantDerivative.secondCovariantDerivative_apply`. -/
theorem secondCov_apply_of_parallelAt {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) (x : M)
    {V : Π y : M, TangentSpace 𝓘(ℝ, E4) y} (hV : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (V y)))
    (hV0 : leviCivitaConnection 𝓘(ℝ, E4) M V x = 0) (u : TangentSpace 𝓘(ℝ, E4) x) :
    (formCov M k).secondCovariantDerivative (leviCivitaConnection 𝓘(ℝ, E4) M) (toMult α.val)
        x u (V x) =
      formCov M k (fun y ↦ formCov M k (toMult α.val) y (V y)) x u := by
  rw [(formCov M k).secondCovariantDerivative_apply (leviCivitaConnection 𝓘(ℝ, E4) M)
    (contMDiff_toMult α) x hV u, hV0]
  simp

end Form4
end Existence
end EinsteinSmallDiameter
