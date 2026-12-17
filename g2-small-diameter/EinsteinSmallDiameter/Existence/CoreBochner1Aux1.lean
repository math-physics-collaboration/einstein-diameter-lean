import EinsteinSmallDiameter.Existence.CoreAsdAux4

/-!
# Laplacian of the squared norm of a 1-form in a geodesic frame (stage ii)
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

/-- Frame sum of squares of a 1-form. -/
noncomputable def frameSq1 (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) (y : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) : ℝ :=
  ∑ a, (γ.val y ![b a]) ^ 2

/-- Second covariant derivative `∇²γ(u,v)(w)` of a 1-form. -/
noncomputable def sec1 (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) (x : M) (u v w : TangentSpace 𝓘₄ x) : ℝ :=
  (formCov M 1).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M) (toMult γ.val) x u v ![w]

theorem vec1e (e : Fin 4 → Π q : M, TangentSpace 𝓘₄ q) (y : M) (a : Fin 4) :
    (fun i : Fin 1 => e (![a] i) y) = ![e a y] := by
  funext i; fin_cases i; rfl

theorem frameSq1_eq_inner (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) (y : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) :
    frameSq1 γ y b = TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 (γ.val y) (γ.val y) := by
  have h := b.sum_alternatingFormInner_curryLeft (n := 0) (γ.val y)
  have h0 : ∀ i, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 0
      ((γ.val y).curryLeft (b i)) ((γ.val y).curryLeft (b i)) = (γ.val y ![b i]) ^ 2 := by
    intro i
    rw [TauCeti.alternatingFormInner_zero_apply _ _ ![]]
    have : (γ.val y).curryLeft (b i) ![] = γ.val y ![b i] := by
      rw [ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [this]; ring
  simp only [h0] at h
  unfold frameSq1
  norm_num at h
  linarith

theorem frameSq1_eq (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) (y : M)
    (b b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) :
    frameSq1 γ y b = frameSq1 γ y b' := by
  rw [frameSq1_eq_inner, frameSq1_eq_inner]

/-- Derivative of the frame norm squared of a 1-form. -/
theorem mvfderiv_frameSq1 (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) {F : M → ℝ} {z : M}
    (hF : ∀ᶠ y in 𝓝 z, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y), F y = frameSq1 γ y b')
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ z)) (v : TangentSpace 𝓘₄ z) :
    mvfderiv 𝓘₄ F z v = 2 * ∑ a, γ.val z ![b a] * covForm γ.val z v ![b a] := by
  obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
  have hpar : ∀ i, IsParAt z (e i) := fun i => ⟨(he i).mdifferentiableAt (by simp), he0 i⟩
  have hev2 : F =ᶠ[𝓝 z] fun y => ∑ a, γ.val y (fun i => e (![a] i) y) *
      γ.val y (fun i => e (![a] i) y) := by
    filter_upwards [hF, hev] with y hy hy2
    obtain ⟨b', hb'⟩ := hy
    obtain ⟨b'', hb''⟩ := hy2
    rw [hb', frameSq1_eq γ y b' b'']
    unfold frameSq1
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (fun i => e (![a] i) y) = ![b'' a] := by
      funext i; fin_cases i; simp [hb'']
    rw [this]; ring
  rw [Filter.EventuallyEq.mvfderiv_eq hev2]
  have hd : ∀ a : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
      (fun y => γ.val y (fun i => e (![a] i) y) * γ.val y (fun i => e (![a] i) y)) z :=
    fun a => (mdiff_apply_parAt γ (Y := fun i => e (![a] i)) (fun i => hpar _)).mul
      (mdiff_apply_parAt γ (Y := fun i => e (![a] i)) (fun i => hpar _))
  rw [mvfderiv_finset_sum Finset.univ _ (fun a _ => hd a)]
  simp only [sum_apply]
  have : ∀ a : Fin 4, mvfderiv 𝓘₄ (fun y => γ.val y (fun i => e (![a] i) y) *
      γ.val y (fun i => e (![a] i) y)) z v =
      2 * (γ.val z ![b a] * covForm γ.val z v ![b a]) := by
    intro a
    rw [mvfderiv_mul_apply_parAt γ γ (fun i => hpar _) (fun i => hpar _) v]
    have h1 : (fun i => e (![a] i) z) = ![b a] := by
      funext i; fin_cases i; simp [hex]
    simp only [h1]
    ring
  simp only [this]
  simp [Finset.mul_sum]

/-- Laplacian of the frame norm `F = frameSq1` of a smooth 1-form. -/
theorem laplace_gen1 (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) {F : M → ℝ}
    (hF : ∀ y, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y), F y = frameSq1 γ y b')
    (hFs : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ F) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) :
    TauCeti.Manifold.laplaceBeltrami 𝓘₄ F x =
      2 * ∑ c, ∑ a, (covForm γ.val x (b c) ![b a]) ^ 2 +
      2 * ∑ a, γ.val x ![b a] * ∑ c, sec1 γ x (b c) (b c) (b a) := by
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘₄ F x b]
  obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
  have hpar : ∀ i, IsParAt x (e i) := fun i => ⟨(he i).mdifferentiableAt (by simp), he0 i⟩
  have hess : ∀ c, TauCeti.Manifold.hessian 𝓘₄ F x (b c) (b c) =
      2 * ∑ a, ((covForm γ.val x (b c) ![b a]) ^ 2 +
        γ.val x ![b a] * sec1 γ x (b c) (b c) (b a)) := by
    intro c
    have h1 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓘₄) (f := F) x
      ((hFs.of_le (by norm_num)) x) (e c) (e c) ((he c).mdifferentiableAt (by simp))
    rw [hex c] at h1
    rw [h1, he0 c]
    simp only [zero_apply, map_zero, sub_zero]
    have hG : (fun y => mvfderiv 𝓘₄ F y (e c y)) =ᶠ[𝓝 x] fun y => 2 * ∑ a,
        γ.val y (fun i => e (![a] i) y) *
          covForm γ.val y (e c y) (fun i => e (![a] i) y) := by
      filter_upwards [hev] with y hy
      obtain ⟨b', hb'⟩ := hy
      have := mvfderiv_frameSq1 γ (F := F) (z := y) (Filter.Eventually.of_forall hF) b' (e c y)
      rw [this]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2 : (fun i => e (![a] i) y) = ![b' a] := by
        funext i; fin_cases i; simp [hb']
      rw [h2, ← hb' c]
    rw [Filter.EventuallyEq.mvfderiv_eq hG]
    have hΦ : ∀ a : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
        (fun y => γ.val y (fun i => e (![a] i) y)) x :=
      fun a => mdiff_apply_parAt γ (Y := fun i => e (![a] i)) (fun i => hpar _)
    have hΨ : ∀ a : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
        (fun y => covForm γ.val y (e c y) (fun i => e (![a] i) y)) x := by
      intro a
      have hA := contMDiff_toMult γ
      have hB := (formCov M 1).contMDiff_apply (n := ∞) (σ := toMult γ.val) (he c)
        (by simpa using hA)
      have h := (contMDiff_eval_mult hB (s := fun i => e (![a] i))
        (fun i => he _)).mdifferentiableAt (x := x) (by simp)
      exact ((mdifferentiableAt_totalSpace _ _).1 h).2
    have hP : ∀ a : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) (fun y =>
        γ.val y (fun i => e (![a] i) y) *
          covForm γ.val y (e c y) (fun i => e (![a] i) y)) x :=
      fun a => (hΦ a).mul (hΨ a)
    have hP3 : MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) (fun y => ∑ a,
        γ.val y (fun i => e (![a] i) y) *
          covForm γ.val y (e c y) (fun i => e (![a] i) y)) x := by
      have := MDifferentiableAt.sum (I := 𝓘₄) (t := Finset.univ) (z := x)
        (f := fun a y => γ.val y (fun i => e (![a] i) y) *
          covForm γ.val y (e c y) (fun i => e (![a] i) y)) (fun a _ => hP a)
      rwa [Finset.sum_fn] at this
    have e1 := TauCeti.mvfderiv_const_smul_field (I := 𝓘₄) (fun y => ∑ a,
        γ.val y (fun i => e (![a] i) y) *
          covForm γ.val y (e c y) (fun i => e (![a] i) y)) x (2 : ℝ)
    have e2 : (fun y => 2 * ∑ a, γ.val y (fun i => e (![a] i) y) *
          covForm γ.val y (e c y) (fun i => e (![a] i) y)) =
        (2 : ℝ) • (fun y => ∑ a, γ.val y (fun i => e (![a] i) y) *
          covForm γ.val y (e c y) (fun i => e (![a] i) y)) := rfl
    rw [e2, e1, smul_apply, smul_eq_mul, mvfderiv_finset_sum Finset.univ _ (fun a _ => hP a)]
    simp only [sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mvfderiv_fun_mul (hΦ a) (hΨ a)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have d1 := deriv1 γ he he0 ![a] (b c)
    have d2 := deriv2 γ he he0 c ![a] (b c)
    have h3 : (fun i => e (![a] i) x) = ![b a] := by
      funext i; fin_cases i; simp [hex]
    rw [d1, d2, h3, hex c]
    unfold sec1
    ring
  simp only [hess, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [← mul_add]
  congr 1
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

end Bochner1Aux
end Existence
end EinsteinSmallDiameter
