import EinsteinSmallDiameter.Existence.CoreBochner1Aux1
import EinsteinSmallDiameter.Existence.CoreCodiffAux1

/-!
# Hodge Laplacian of a 1-form in a geodesic frame (stage i)
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Filter CovariantDerivative
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace Bochner1Aux
open Construction Form4 AsdAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

/-- `Δ^H = d* d + d d*` on `1`-forms, pointwise. -/
theorem hodgeLap_split (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) :
    TauCeti.SmoothForm.hodgeLaplacian o (show 1 + 3 = 4 by norm_num) γ =
      TauCeti.SmoothForm.codifferential o (show 1 + 1 + 2 = 4 by norm_num)
          (TauCeti.mextDerivₗ 𝓘₄ 1 γ) +
        TauCeti.mextDerivₗ 𝓘₄ 0 (TauCeti.SmoothForm.codifferential o (show 0 + 1 + 3 = 4 by norm_num) γ) :=
  TauCeti.SmoothForm.laplacian_add_one_add_one (k := 0) (l := 2) (m := 4) _ _ (by norm_num) (by norm_num) γ

/-- Differentiability of `y ↦ (∇γ)(e c)(e w)` at `x` for a geodesic frame `e`. -/
theorem mdiff_covForm_frame (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) {x : M}
    {e : Fin 4 → Π q : M, TangentSpace 𝓘₄ q}
    (he : ∀ i, ContMDiff 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
        (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y (e i y))) (c a : Fin 4) :
    MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
        (fun y => covForm γ.val y (e c y) (fun i => e (![a] i) y)) x := by
  have hA := contMDiff_toMult γ
  have hB := (formCov M 1).contMDiff_apply (n := ∞) (σ := toMult γ.val) (he c)
    (by simpa using hA)
  have h := (contMDiff_eval_mult hB (s := fun i => e (![a] i))
    (fun i => he _)).mdifferentiableAt (x := x) (by simp)
  exact ((mdifferentiableAt_totalSpace _ _).1 h).2

/-- A `0`-form `f` has `∇_v f = d(f(·))(v)`. -/
theorem covForm_zero (f : TauCeti.SmoothForm 𝓘₄ M ℝ 0) (x : M) (v : TangentSpace 𝓘₄ x) :
    covForm f.val x v ![] = mvfderiv 𝓘₄ (fun y => f.val y ![]) x v := by
  have hp : ∀ i : Fin 0, IsParAt x (fun y => (0 : TangentSpace 𝓘₄ y)) := fun i => i.elim0
  have h := mvfderiv_apply_parAt f (x := x) (Y := fun _ y => (0 : TangentSpace 𝓘₄ y)) hp v
  have e1 : ∀ y : M, (fun _ : Fin 0 => (0 : TangentSpace 𝓘₄ y)) = ![] := fun y => by
    funext i; exact i.elim0
  simp only [e1] at h
  exact h.symm

/-- `(d f)(v) = ∇_v f` for a `0`-form. -/
theorem d0_apply (f : TauCeti.SmoothForm 𝓘₄ M ℝ 0) (x : M) (v : TangentSpace 𝓘₄ x) :
    (TauCeti.mextDerivₗ 𝓘₄ 0 f).val x ![v] = covForm f.val x v ![] := by
  have h := mextDeriv_eq_alt_covForm_gen f x ![v]
  rw [TauCeti.mextDerivₗ_apply]
  rw [h]
  simp

/-- The codifferential of a `1`-form in a frame. -/
theorem dstar1_apply (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) (y : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) :
    (TauCeti.SmoothForm.codifferential o (show 0 + 1 + 3 = 4 by norm_num) γ).val y ![] =
      -∑ a, covForm γ.val y (b a) ![b a] := by
  have h := codifferential_frame_aux o (k := 0) (l := 3) (show 0 + 1 + 3 = 4 by norm_num) γ y b ![]
  rw [h]
  congr 1

/-- `d d* γ` in a frame. -/
theorem dd_star1 (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) (v : TangentSpace 𝓘₄ x) :
    (TauCeti.mextDerivₗ 𝓘₄ 0
      (TauCeti.SmoothForm.codifferential o (show 0 + 1 + 3 = 4 by norm_num) γ)).val x ![v] =
      -∑ a, sec1 γ x v (b a) (b a) := by
  rw [d0_apply, covForm_zero]
  obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
  have hG : (fun y => (TauCeti.SmoothForm.codifferential o (show 0 + 1 + 3 = 4 by norm_num) γ).val y ![])
      =ᶠ[𝓝 x] fun y => (-1 : ℝ) • ∑ a, covForm γ.val y (e a y) (fun i => e (![a] i) y) := by
    filter_upwards [hev] with y hy
    obtain ⟨b', hb'⟩ := hy
    rw [dstar1_apply o γ y b']
    simp only [smul_eq_mul, neg_one_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [vec1e, ← hb' a]
  rw [Filter.EventuallyEq.mvfderiv_eq hG]
  have hd : ∀ a ∈ (Finset.univ : Finset (Fin 4)), MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
      (fun y => covForm γ.val y (e a y) (fun i => e (![a] i) y)) x :=
    fun a _ => mdiff_covForm_frame γ he a a
  have hs : MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) (fun y => ∑ a, covForm γ.val y (e a y) (fun i => e (![a] i) y)) x := by
    have := MDifferentiableAt.sum (I := 𝓘₄) (t := Finset.univ) (z := x)
      (f := fun a y => covForm γ.val y (e a y) (fun i => e (![a] i) y)) hd
    rwa [Finset.sum_fn] at this
  have e1 := TauCeti.mvfderiv_const_smul_field (I := 𝓘₄)
    (fun y => ∑ a, covForm γ.val y (e a y) (fun i => e (![a] i) y)) x (-1 : ℝ)
  have e2 : (fun y => (-1 : ℝ) • ∑ a, covForm γ.val y (e a y) (fun i => e (![a] i) y)) =
      (-1 : ℝ) • (fun y => ∑ a, covForm γ.val y (e a y) (fun i => e (![a] i) y)) := rfl
  rw [e2, e1]
  rw [mvfderiv_finset_sum Finset.univ _ hd]
  simp only [smul_apply, smul_eq_mul, neg_one_mul, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have := deriv2 γ he he0 a ![a] v
  rw [this, vec1e, hex a]
  rfl

/-- `d γ` on a pair of vectors. -/
theorem d1_apply (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) (y : M) (p q : TangentSpace 𝓘₄ y) :
    (TauCeti.mextDerivₗ 𝓘₄ 1 γ).val y ![p, q] =
      covForm γ.val y p ![q] + (-1 : ℝ) * covForm γ.val y q ![p] := by
  have r1 : Fin.removeNth 0 ![p, q] = ![q] := by funext i; fin_cases i; rfl
  have r2 : Fin.removeNth 1 ![p, q] = ![p] := by funext i; fin_cases i; rfl
  rw [TauCeti.mextDerivₗ_apply, mextDeriv_eq_alt_covForm_gen γ y ![p, q]]
  simp [Fin.sum_univ_two, r1, r2]

/-- `d* d γ` in a frame. -/
theorem dstar_d1 (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) (d : Fin 4) :
    (TauCeti.SmoothForm.codifferential o (show 1 + 1 + 2 = 4 by norm_num)
        (TauCeti.mextDerivₗ 𝓘₄ 1 γ)).val x ![b d] =
      -∑ a, (sec1 γ x (b a) (b a) (b d) - sec1 γ x (b a) (b d) (b a)) := by
  have h := codifferential_frame_aux o (k := 1) (l := 2) (show 1 + 1 + 2 = 4 by norm_num)
    (TauCeti.mextDerivₗ 𝓘₄ 1 γ) x b ![b d]
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : (Fin.cons (b a) ![b d] : Fin 2 → TangentSpace 𝓘₄ x) = ![b a, b d] := by
    funext i; fin_cases i <;> rfl
  rw [hc]
  obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
  have d1 := deriv1 (TauCeti.mextDerivₗ 𝓘₄ 1 γ) he he0 ![a, d] (b a)
  have h3 : (fun i => e (![a, d] i) x) = ![b a, b d] := by
    funext i; fin_cases i <;> simp [hex]
  rw [h3] at d1
  rw [← d1]
  have hfun : (fun y => (TauCeti.mextDerivₗ 𝓘₄ 1 γ).val y (fun i => e (![a, d] i) y)) =
      fun y => covForm γ.val y (e a y) (fun i => e (![d] i) y) +
        (-1 : ℝ) • covForm γ.val y (e d y) (fun i => e (![a] i) y) := by
    funext y
    have : (fun i => e (![a, d] i) y) = ![e a y, e d y] := by
      funext i; fin_cases i <;> rfl
    rw [this, d1_apply, vec1e, vec1e]
    simp
  have hadd := mvfderiv_fun_add (I := 𝓘₄) (mdiff_covForm_frame γ (x := x) he a d)
    (((mdiff_covForm_frame γ (x := x) he d a)).const_smul (-1 : ℝ))
  rw [hfun]
  erw [hadd]
  have e1 := TauCeti.mvfderiv_const_smul_field (I := 𝓘₄)
    (fun y => covForm γ.val y (e d y) (fun i => e (![a] i) y)) x (-1 : ℝ)
  have e2 : (fun y => (-1 : ℝ) • covForm γ.val y (e d y) (fun i => e (![a] i) y)) =
      (-1 : ℝ) • (fun y => covForm γ.val y (e d y) (fun i => e (![a] i) y)) := rfl
  rw [e1]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have q1 := deriv2 γ he he0 a ![d] (b a)
  have q2 := deriv2 γ he he0 d ![a] (b a)
  rw [q1, q2, vec1e, vec1e, hex, hex]
  unfold sec1
  ring

/-- **Stage (i).** The Hodge Laplacian of a `1`-form on a basis vector, in an orthonormal basis:
`Δ^Hγ(b d) = -Σ_c ∇²_{c,c}γ(b d) + Σ_a (∇²_{a,d}γ(b a) - ∇²_{d,a}γ(b a))`. -/
theorem hodgeLap_frame (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) (d : Fin 4) :
    (TauCeti.SmoothForm.hodgeLaplacian o (show 1 + 3 = 4 by norm_num) γ).val x ![b d] =
      -∑ c, sec1 γ x (b c) (b c) (b d) +
        ∑ a, (sec1 γ x (b a) (b d) (b a) - sec1 γ x (b d) (b a) (b a)) := by
  rw [hodgeLap_split]
  simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  rw [dstar_d1 o γ x b d, dd_star1 o γ x b (b d)]
  simp only [Finset.sum_sub_distrib]
  ring

end Bochner1Aux
end Existence
end EinsteinSmallDiameter
