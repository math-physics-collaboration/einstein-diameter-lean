import EinsteinSmallDiameter.Existence.CoreAsdAux3

/-!
# Gradient and Laplacian of the frame norm of a 2-form

`mvfderiv_frameSq`, `laplace_gen`: generic over a 4-manifold, for any orthonormal basis `b` at `x`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Filter CovariantDerivative
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace AsdAux
open Construction Form4

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

/-- Derivative of the frame norm squared. -/
theorem mvfderiv_frameSq (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) {F : M → ℝ} {z : M}
    (hF : ∀ᶠ y in 𝓝 z, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y), F y = frameSq ν y b')
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ z)) (v : TangentSpace 𝓘₄ z) :
    mvfderiv 𝓘₄ F z v =
      2 * ∑ a, ∑ c, ν.val z ![b a, b c] * covForm ν.val z v ![b a, b c] := by
  obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
  have hpar : ∀ i, IsParAt z (e i) := fun i => ⟨(he i).mdifferentiableAt (by simp), he0 i⟩
  have hev2 : F =ᶠ[𝓝 z] fun y => ∑ a, ∑ c, ν.val y (fun i => e (![a, c] i) y) *
      ν.val y (fun i => e (![a, c] i) y) := by
    filter_upwards [hF, hev] with y hy hy2
    obtain ⟨b', hb'⟩ := hy
    obtain ⟨b'', hb''⟩ := hy2
    rw [hb', frameSq_eq ν y b' b'']
    unfold frameSq
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    have : (fun i => e (![a, c] i) y) = ![b'' a, b'' c] := by
      funext i; fin_cases i <;> simp [hb'']
    rw [this]; ring
  rw [Filter.EventuallyEq.mvfderiv_eq hev2]
  have hd : ∀ a c : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
      (fun y => ν.val y (fun i => e (![a, c] i) y) * ν.val y (fun i => e (![a, c] i) y)) z :=
    fun a c => (mdiff_apply_parAt ν (Y := fun i => e (![a, c] i)) (fun i => hpar _)).mul
      (mdiff_apply_parAt ν (Y := fun i => e (![a, c] i)) (fun i => hpar _))
  have hd2 : ∀ a : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
      (fun y => ∑ c, ν.val y (fun i => e (![a, c] i) y) * ν.val y (fun i => e (![a, c] i) y)) z := by
    intro a
    have := MDifferentiableAt.sum (I := 𝓘₄) (t := Finset.univ) (z := z)
      (f := fun c y => ν.val y (fun i => e (![a, c] i) y) * ν.val y (fun i => e (![a, c] i) y))
      (fun c _ => hd a c)
    rwa [Finset.sum_fn] at this
  rw [mvfderiv_finset_sum Finset.univ _ (fun a _ => hd2 a)]
  simp only [sum_apply]
  have : ∀ a : Fin 4, mvfderiv 𝓘₄ (fun y => ∑ c, ν.val y (fun i => e (![a, c] i) y) *
      ν.val y (fun i => e (![a, c] i) y)) z v =
      ∑ c, 2 * (ν.val z ![b a, b c] * covForm ν.val z v ![b a, b c]) := by
    intro a
    rw [mvfderiv_finset_sum Finset.univ _ (fun c _ => hd a c)]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mvfderiv_mul_apply_parAt ν ν (fun i => hpar _) (fun i => hpar _) v]
    have h1 : (fun i => e (![a, c] i) z) = ![b a, b c] := by
      funext i; fin_cases i <;> simp [hex]
    simp only [h1]
    ring
  simp only [this]
  simp [Finset.mul_sum]


/-- Gradient and Laplacian of the frame norm `F = frameSq` of a smooth 2-form. -/
theorem laplace_gen (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) {F : M → ℝ}
    (hF : ∀ y, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y), F y = frameSq ν y b')
    (hFs : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ F) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) :
    TauCeti.Manifold.laplaceBeltrami 𝓘₄ F x =
      2 * ∑ c, ∑ a, ∑ d, (covForm ν.val x (b c) ![b a, b d]) ^ 2 +
      2 * ∑ a, ∑ d, ν.val x ![b a, b d] *
        ∑ c, (formCov M 2).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M)
          (toMult ν.val) x (b c) (b c) ![b a, b d] ∧
    ‖TauCeti.Manifold.mgradient 𝓘₄ F x‖ ^ 2 =
      ∑ c, (2 * ∑ a, ∑ d, ν.val x ![b a, b d] * covForm ν.val x (b c) ![b a, b d]) ^ 2 := by
  constructor
  · rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘₄ F x b]
    obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
    have hpar : ∀ i, IsParAt x (e i) := fun i => ⟨(he i).mdifferentiableAt (by simp), he0 i⟩
    have hess : ∀ c, TauCeti.Manifold.hessian 𝓘₄ F x (b c) (b c) =
        2 * ∑ a, ∑ d, ((covForm ν.val x (b c) ![b a, b d]) ^ 2 +
          ν.val x ![b a, b d] * (formCov M 2).secondCovariantDerivative
            (leviCivitaConnection 𝓘₄ M) (toMult ν.val) x (b c) (b c) ![b a, b d]) := by
      intro c
      have h1 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓘₄) (f := F) x
        ((hFs.of_le (by norm_num)) x) (e c) (e c) ((he c).mdifferentiableAt (by simp))
      rw [hex c] at h1
      rw [h1, he0 c]
      simp only [zero_apply, map_zero, sub_zero]
      have hG : (fun y => mvfderiv 𝓘₄ F y (e c y)) =ᶠ[𝓝 x] fun y => 2 * ∑ a, ∑ d,
          ν.val y (fun i => e (![a, d] i) y) *
            covForm ν.val y (e c y) (fun i => e (![a, d] i) y) := by
        filter_upwards [hev] with y hy
        obtain ⟨b', hb'⟩ := hy
        have := mvfderiv_frameSq ν (F := F) (z := y) (Filter.Eventually.of_forall hF) b' (e c y)
        rw [this]
        congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        have h2 : (fun i => e (![a, d] i) y) = ![b' a, b' d] := by
          funext i; fin_cases i <;> simp [hb']
        rw [h2, ← hb' c]
      rw [Filter.EventuallyEq.mvfderiv_eq hG]
      have hΦ : ∀ a d : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
          (fun y => ν.val y (fun i => e (![a, d] i) y)) x :=
        fun a d => mdiff_apply_parAt ν (Y := fun i => e (![a, d] i)) (fun i => hpar _)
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
          ν.val y (fun i => e (![a, d] i) y) *
            covForm ν.val y (e c y) (fun i => e (![a, d] i) y)) x :=
        fun a d => (hΦ a d).mul (hΨ a d)
      have hP2 : ∀ a : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) (fun y => ∑ d,
          ν.val y (fun i => e (![a, d] i) y) *
            covForm ν.val y (e c y) (fun i => e (![a, d] i) y)) x := by
        intro a
        have := MDifferentiableAt.sum (I := 𝓘₄) (t := Finset.univ) (z := x)
          (f := fun d y => ν.val y (fun i => e (![a, d] i) y) *
            covForm ν.val y (e c y) (fun i => e (![a, d] i) y)) (fun d _ => hP a d)
        rwa [Finset.sum_fn] at this
      have hP3 : MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) (fun y => ∑ a, ∑ d,
          ν.val y (fun i => e (![a, d] i) y) *
            covForm ν.val y (e c y) (fun i => e (![a, d] i) y)) x := by
        have := MDifferentiableAt.sum (I := 𝓘₄) (t := Finset.univ) (z := x)
          (f := fun a y => ∑ d, ν.val y (fun i => e (![a, d] i) y) *
            covForm ν.val y (e c y) (fun i => e (![a, d] i) y)) (fun a _ => hP2 a)
        rwa [Finset.sum_fn] at this
      have e1 := TauCeti.mvfderiv_const_smul_field (I := 𝓘₄) (fun y => ∑ a, ∑ d,
          ν.val y (fun i => e (![a, d] i) y) *
            covForm ν.val y (e c y) (fun i => e (![a, d] i) y)) x (2 : ℝ)
      have e2 : (fun y => 2 * ∑ a, ∑ d, ν.val y (fun i => e (![a, d] i) y) *
            covForm ν.val y (e c y) (fun i => e (![a, d] i) y)) =
          (2 : ℝ) • (fun y => ∑ a, ∑ d, ν.val y (fun i => e (![a, d] i) y) *
            covForm ν.val y (e c y) (fun i => e (![a, d] i) y)) := rfl
      rw [e2, e1, smul_apply, smul_eq_mul, mvfderiv_finset_sum Finset.univ _ (fun a _ => hP2 a)]
      simp only [sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mvfderiv_finset_sum Finset.univ _ (fun d _ => hP a d)]
      simp only [sum_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mvfderiv_fun_mul (hΦ a d) (hΨ a d)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have d1 := deriv1 ν he he0 ![a, d] (b c)
      have d2 := deriv2 ν he he0 c ![a, d] (b c)
      have h3 : (fun i => e (![a, d] i) x) = ![b a, b d] := by
        funext i; fin_cases i <;> simp [hex]
      rw [d1, d2, h3, hex c]
      ring
    simp only [hess, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [← mul_add]
    congr 1
    congr 1
    have hY : ∀ f : Fin 4 → Fin 4 → Fin 4 → ℝ,
        ∑ c, ∑ a, ∑ d, f c a d = ∑ a, ∑ d, ∑ c, f c a d := by
      intro f
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    rw [hY (fun c a d => ν.val x ![b a, b d] * (formCov M 2).secondCovariantDerivative
      (leviCivitaConnection 𝓘₄ M) (toMult ν.val) x (b c) (b c) ![b a, b d])]
    simp only [Finset.mul_sum]
  · have h1 := b.sum_sq_norm_inner_left (TauCeti.Manifold.mgradient 𝓘₄ F x)
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Real.norm_eq_abs, sq_abs, TauCeti.Manifold.inner_mgradient,
      mvfderiv_frameSq ν (F := F) (z := x) (Filter.Eventually.of_forall hF) b (b c)]

end AsdAux
end Existence
end EinsteinSmallDiameter
