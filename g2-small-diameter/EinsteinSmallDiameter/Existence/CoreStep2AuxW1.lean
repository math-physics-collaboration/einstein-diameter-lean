import EinsteinSmallDiameter.Existence.CoreAsdAux4

/-!
# Laplacian of the pointwise pairing with a parallel 2-form

Generic over a 4-manifold. For smooth 2-forms `ν`, `μ` with `∇μ = 0`:
`Δ_LB ⟨ν, μ⟩ = Σ_c Σ_{a,d} μ(b_a, b_d) ∇²_{c,c}ν(b_a, b_d)` (`laplace_bil`).
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Filter CovariantDerivative
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace WedgeW
open Construction Form4 AsdAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

/-- Frame sum of the product of two 2-forms. -/
noncomputable def frameBil (ν μ : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (y : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) : ℝ :=
  ∑ a, ∑ c, ν.val y ![b a, b c] * μ.val y ![b a, b c]

theorem sq_two_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (b : OrthonormalBasis (Fin 4) ℝ V) (γ : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ∑ a, ∑ c, (γ ![b a, b c]) ^ 2 = 2 * TauCeti.alternatingFormInner V 2 γ γ := by
  have h := b.sum_sum_alternatingFormInner_curryLeft_curryLeft γ
  have h0 : ∀ j i, TauCeti.alternatingFormInner V 0
      ((γ.curryLeft (b j)).curryLeft (b i)) ((γ.curryLeft (b j)).curryLeft (b i)) =
      (γ ![b j, b i]) ^ 2 := by
    intro j i
    rw [TauCeti.alternatingFormInner_zero_apply _ _ ![]]
    have : (γ.curryLeft (b j)).curryLeft (b i) ![] = γ ![b j, b i] := by
      rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [this]; ring
  simp only [h0] at h
  norm_num at h
  linarith

theorem bil_two_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (b : OrthonormalBasis (Fin 4) ℝ V) (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ∑ a, ∑ c, α ![b a, b c] * β ![b a, b c] = 2 * TauCeti.alternatingFormInner V 2 α β := by
  have h1 := sq_two_inner b (α + β)
  have h2 := sq_two_inner b (α - β)
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, map_add,
    map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2
  have e1 : ∑ a, ∑ c, (α ![b a, b c] + β ![b a, b c]) ^ 2 -
      ∑ a, ∑ c, (α ![b a, b c] - β ![b a, b c]) ^ 2 =
      4 * ∑ a, ∑ c, α ![b a, b c] * β ![b a, b c] := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have e2 := TauCeti.alternatingFormInner_comm (V := V) (k := 2) α β
  linarith

theorem frameBil_eq (ν μ : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (y : M)
    (b b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) :
    frameBil ν μ y b = frameBil ν μ y b' := by
  unfold frameBil
  rw [bil_two_inner, bil_two_inner]

/-- Derivative of the pairing with a form `μ` with `∇μ = 0`. -/
theorem mvfderiv_frameBil (ν μ : TauCeti.SmoothForm 𝓘₄ M ℝ 2)
    (hμ : ∀ (z : M) (v : TangentSpace 𝓘₄ z), covForm μ.val z v = 0) {F : M → ℝ} {z : M}
    (hF : ∀ᶠ y in 𝓝 z, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y), F y = frameBil ν μ y b')
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ z)) (v : TangentSpace 𝓘₄ z) :
    mvfderiv 𝓘₄ F z v =
      ∑ a, ∑ c, μ.val z ![b a, b c] * covForm ν.val z v ![b a, b c] := by
  obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
  have hpar : ∀ i, IsParAt z (e i) := fun i => ⟨(he i).mdifferentiableAt (by simp), he0 i⟩
  have hev2 : F =ᶠ[𝓝 z] fun y => ∑ a, ∑ c, ν.val y (fun i => e (![a, c] i) y) *
      μ.val y (fun i => e (![a, c] i) y) := by
    filter_upwards [hF, hev] with y hy hy2
    obtain ⟨b', hb'⟩ := hy
    obtain ⟨b'', hb''⟩ := hy2
    rw [hb', frameBil_eq ν μ y b' b'']
    unfold frameBil
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    have : (fun i => e (![a, c] i) y) = ![b'' a, b'' c] := by
      funext i; fin_cases i <;> simp [hb'']
    rw [this]
  rw [Filter.EventuallyEq.mvfderiv_eq hev2]
  have hd : ∀ a c : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
      (fun y => ν.val y (fun i => e (![a, c] i) y) * μ.val y (fun i => e (![a, c] i) y)) z :=
    fun a c => (mdiff_apply_parAt ν (Y := fun i => e (![a, c] i)) (fun i => hpar _)).mul
      (mdiff_apply_parAt μ (Y := fun i => e (![a, c] i)) (fun i => hpar _))
  have hd2 : ∀ a : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
      (fun y => ∑ c, ν.val y (fun i => e (![a, c] i) y) * μ.val y (fun i => e (![a, c] i) y)) z := by
    intro a
    have := MDifferentiableAt.sum (I := 𝓘₄) (t := Finset.univ) (z := z)
      (f := fun c y => ν.val y (fun i => e (![a, c] i) y) * μ.val y (fun i => e (![a, c] i) y))
      (fun c _ => hd a c)
    rwa [Finset.sum_fn] at this
  rw [mvfderiv_finset_sum Finset.univ _ (fun a _ => hd2 a)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mvfderiv_finset_sum Finset.univ _ (fun c _ => hd a c)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mvfderiv_mul_apply_parAt ν μ (fun i => hpar _) (fun i => hpar _) v]
  have h1 : (fun i => e (![a, c] i) z) = ![b a, b c] := by
    funext i; fin_cases i <;> simp [hex]
  simp only [h1, hμ z v, zero_apply, mul_zero, zero_add]

/-- Laplacian of `F = ⟨ν, μ⟩` for a parallel `μ`. -/
theorem laplace_bil (ν μ : TauCeti.SmoothForm 𝓘₄ M ℝ 2)
    (hμ : ∀ (z : M) (v : TangentSpace 𝓘₄ z), covForm μ.val z v = 0)
    {F : M → ℝ}
    (hF : ∀ y, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y), F y = frameBil ν μ y b')
    (hFs : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ F) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) :
    TauCeti.Manifold.laplaceBeltrami 𝓘₄ F x =
      ∑ c, ∑ a, ∑ d, μ.val x ![b a, b d] *
        (formCov M 2).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M)
          (toMult ν.val) x (b c) (b c) ![b a, b d] := by
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘₄ F x b]
  obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
  have hpar : ∀ i, IsParAt x (e i) := fun i => ⟨(he i).mdifferentiableAt (by simp), he0 i⟩
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓘₄) (f := F) x
    ((hFs.of_le (by norm_num)) x) (e c) (e c) ((he c).mdifferentiableAt (by simp))
  rw [hex c] at h1
  rw [h1, he0 c]
  simp only [zero_apply, map_zero, sub_zero]
  have hG : (fun y => mvfderiv 𝓘₄ F y (e c y)) =ᶠ[𝓝 x] fun y => ∑ a, ∑ d,
      μ.val y (fun i => e (![a, d] i) y) *
        covForm ν.val y (e c y) (fun i => e (![a, d] i) y) := by
    filter_upwards [hev] with y hy
    obtain ⟨b', hb'⟩ := hy
    have := mvfderiv_frameBil ν μ hμ (F := F) (z := y) (Filter.Eventually.of_forall hF) b' (e c y)
    rw [this]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    have h2 : (fun i => e (![a, d] i) y) = ![b' a, b' d] := by
      funext i; fin_cases i <;> simp [hb']
    rw [h2, ← hb' c]
  rw [Filter.EventuallyEq.mvfderiv_eq hG]
  have hΦ : ∀ a d : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
      (fun y => μ.val y (fun i => e (![a, d] i) y)) x :=
    fun a d => mdiff_apply_parAt μ (Y := fun i => e (![a, d] i)) (fun i => hpar _)
  have hΨ : ∀ a d : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
      (fun y => covForm ν.val y (e c y) (fun i => e (![a, d] i) y)) x := by
    intro a d
    have hA := contMDiff_toMult ν
    have hB := (formCov M 2).contMDiff_apply (n := ∞) (σ := toMult ν.val) (he c)
      (by simpa using hA)
    have h := (contMDiff_eval_mult hB (s := fun i => e (![a, d] i))
      (fun i => he _)).mdifferentiableAt (x := x) (by simp)
    exact ((mdifferentiableAt_totalSpace _ _).1 h).2
  have hP : ∀ a d : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) (fun y =>
      μ.val y (fun i => e (![a, d] i) y) *
        covForm ν.val y (e c y) (fun i => e (![a, d] i) y)) x :=
    fun a d => (hΦ a d).mul (hΨ a d)
  have hP2 : ∀ a : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) (fun y => ∑ d,
      μ.val y (fun i => e (![a, d] i) y) *
        covForm ν.val y (e c y) (fun i => e (![a, d] i) y)) x := by
    intro a
    have := MDifferentiableAt.sum (I := 𝓘₄) (t := Finset.univ) (z := x)
      (f := fun d y => μ.val y (fun i => e (![a, d] i) y) *
        covForm ν.val y (e c y) (fun i => e (![a, d] i) y)) (fun d _ => hP a d)
    rwa [Finset.sum_fn] at this
  rw [mvfderiv_finset_sum Finset.univ _ (fun a _ => hP2 a)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mvfderiv_finset_sum Finset.univ _ (fun d _ => hP a d)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mvfderiv_fun_mul (hΦ a d) (hΨ a d)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have d1 := deriv1 μ he he0 ![a, d] (b c)
  have d2 := deriv2 ν he he0 c ![a, d] (b c)
  have h3 : (fun i => e (![a, d] i) x) = ![b a, b d] := by
    funext i; fin_cases i <;> simp [hex]
  rw [d1, d2, h3, hex c, hμ x (b c)]
  simp

end WedgeW
end Existence
end EinsteinSmallDiameter
