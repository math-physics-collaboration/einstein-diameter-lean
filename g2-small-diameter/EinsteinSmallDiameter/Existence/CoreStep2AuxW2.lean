import EinsteinSmallDiameter.Existence.CoreBochner1Aux2

/-!
# Hodge Laplacian of a 2-form in a geodesic frame

Generic over an oriented 4-manifold: with `N(u,v;p,q) = ∇²_{u,v}ν(p,q)` (`sec2`),
`Δ^Hν(b_p,b_q) = -Σ_a (N(a,a;p,q) - N(a,p;a,q) + N(a,q;a,p)) - Σ_a N(p,a;a,q) + Σ_a N(q,a;a,p)`
(`hodgeLap2_frame`; analogue of `Bochner1Aux.hodgeLap_frame` for 2-forms).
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

/-- Second covariant derivative `∇²_{u,v}ν(p,q)` of a 2-form. -/
noncomputable def sec2 (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (x : M) (u v p q : TangentSpace 𝓘₄ x) : ℝ :=
  (formCov M 2).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M) (toMult ν.val) x u v ![p, q]

/-- Linear combinations of differentiable functions differentiate termwise. -/
theorem mvfderiv_lin {n : ℕ} (f : Fin n → M → ℝ) (coef : Fin n → ℝ) {x : M}
    (hf : ∀ t, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) (f t) x) (v : TangentSpace 𝓘₄ x) :
    mvfderiv 𝓘₄ (fun y => ∑ t, coef t * f t y) x v = ∑ t, coef t * mvfderiv 𝓘₄ (f t) x v := by
  have := mvfderiv_finset_sum (Finset.univ : Finset (Fin n))
    (fun t y => coef t * f t y) (x := x) (fun t _ => (hf t).const_smul (coef t))
  rw [this]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 := TauCeti.mvfderiv_const_smul_field (I := 𝓘₄) (f t) x (coef t)
  have e : (fun y => coef t * f t y) = coef t • f t := rfl
  rw [e, h1]
  rfl

/-- Differentiability of `y ↦ (∇ν)(e c)(e w)` at `x` for a geodesic frame `e`. -/
theorem mdiff_covForm_frame_k {k : ℕ} (γ : TauCeti.SmoothForm 𝓘₄ M ℝ k) {x : M}
    {e : Fin 4 → Π q : M, TangentSpace 𝓘₄ q}
    (he : ∀ i, ContMDiff 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
        (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y (e i y))) (c : Fin 4)
    (w : Fin k → Fin 4) :
    MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
        (fun y => covForm γ.val y (e c y) (fun i => e (w i) y)) x := by
  have hA := contMDiff_toMult γ
  have hB := (formCov M k).contMDiff_apply (n := ∞) (σ := toMult γ.val) (he c)
    (by simpa using hA)
  have h := (contMDiff_eval_mult hB (s := fun i => e (w i))
    (fun i => he _)).mdifferentiableAt (x := x) (by simp)
  exact ((mdifferentiableAt_totalSpace _ _).1 h).2

/-- `Δ^H = d* d + d d*` on `2`-forms. -/
theorem hodgeLap2_split (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) :
    TauCeti.SmoothForm.hodgeLaplacian o (show 2 + 2 = 4 by norm_num) ν =
      TauCeti.SmoothForm.codifferential o (show 2 + 1 + 1 = 4 by norm_num)
          (TauCeti.mextDerivₗ 𝓘₄ 2 ν) +
        TauCeti.mextDerivₗ 𝓘₄ 1 (TauCeti.SmoothForm.codifferential o (show 1 + 1 + 2 = 4 by norm_num) ν) :=
  TauCeti.SmoothForm.laplacian_add_one_add_one (k := 1) (l := 1) (m := 4) _ _ (by norm_num)
    (by norm_num) ν

/-- `(dν)(u,v,w)` for a `2`-form. -/
theorem d2_apply (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (y : M) (u v w : TangentSpace 𝓘₄ y) :
    (TauCeti.mextDerivₗ 𝓘₄ 2 ν).val y ![u, v, w] =
      covForm ν.val y u ![v, w] + (-1 : ℝ) * covForm ν.val y v ![u, w] +
        covForm ν.val y w ![u, v] := by
  rw [TauCeti.mextDerivₗ_apply, Form4.mextDeriv_eq_alt_covForm ν y ![u, v, w]]
  simp [Fin.sum_univ_succ]
  have r1 : Fin.removeNth 1 ![u, v, w] = ![u, w] := by funext i; fin_cases i <;> rfl
  have r2 : Fin.removeNth 2 ![u, v, w] = ![u, v] := by funext i; fin_cases i <;> rfl
  rw [r1, r2]
  ring

/-- `d* d ν` in a frame. -/
theorem dstar_d2 (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) (p q : Fin 4) :
    (TauCeti.SmoothForm.codifferential o (show 2 + 1 + 1 = 4 by norm_num)
        (TauCeti.mextDerivₗ 𝓘₄ 2 ν)).val x ![b p, b q] =
      -∑ a, (sec2 ν x (b a) (b a) (b p) (b q) - sec2 ν x (b a) (b p) (b a) (b q) +
        sec2 ν x (b a) (b q) (b a) (b p)) := by
  have h := codifferential_frame_aux o (k := 2) (l := 1) (show 2 + 1 + 1 = 4 by norm_num)
    (TauCeti.mextDerivₗ 𝓘₄ 2 ν) x b ![b p, b q]
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : (Fin.cons (b a) ![b p, b q] : Fin 3 → TangentSpace 𝓘₄ x) = ![b a, b p, b q] := by
    funext i; fin_cases i <;> rfl
  rw [hc]
  obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
  have d1 := deriv1 (TauCeti.mextDerivₗ 𝓘₄ 2 ν) he he0 ![a, p, q] (b a)
  have h3 : (fun i => e (![a, p, q] i) x) = ![b a, b p, b q] := by
    funext i; fin_cases i <;> simp [hex]
  rw [h3] at d1
  rw [← d1]
  have hfun : (fun y => (TauCeti.mextDerivₗ 𝓘₄ 2 ν).val y (fun i => e (![a, p, q] i) y)) =
      fun y => ∑ t : Fin 3, (![1, -1, 1] : Fin 3 → ℝ) t *
        covForm ν.val y (e (![a, p, q] t) y)
          (fun i => e ((![![p, q], ![a, q], ![a, p]] : Fin 3 → Fin 2 → Fin 4) t i) y) := by
    funext y
    have : (fun i => e (![a, p, q] i) y) = ![e a y, e p y, e q y] := by
      funext i; fin_cases i <;> rfl
    rw [this, d2_apply]
    simp only [Fin.sum_univ_three]
    have e1 : (fun i => e (![p, q] i) y) = ![e p y, e q y] := by funext i; fin_cases i <;> rfl
    have e2 : (fun i => e (![a, q] i) y) = ![e a y, e q y] := by funext i; fin_cases i <;> rfl
    have e3 : (fun i => e (![a, p] i) y) = ![e a y, e p y] := by funext i; fin_cases i <;> rfl
    simp [e1, e2, e3]
  rw [hfun]
  have hmd : ∀ t : Fin 3, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
      (fun y => covForm ν.val y (e (![a, p, q] t) y)
        (fun i => e ((![![p, q], ![a, q], ![a, p]] : Fin 3 → Fin 2 → Fin 4) t i) y)) x :=
    fun t => mdiff_covForm_frame_k ν he _ _
  rw [mvfderiv_lin _ _ hmd]
  simp only [Fin.sum_univ_three]
  have q1 := deriv2 ν he he0 a ![p, q] (b a)
  have q2 := deriv2 ν he he0 p ![a, q] (b a)
  have q3 := deriv2 ν he he0 q ![a, p] (b a)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [q1, q2, q3]
  have v1 : (fun i => e (![p, q] i) x) = ![b p, b q] := by funext i; fin_cases i <;> simp [hex]
  have v2 : (fun i => e (![a, q] i) x) = ![b a, b q] := by funext i; fin_cases i <;> simp [hex]
  have v3 : (fun i => e (![a, p] i) x) = ![b a, b p] := by funext i; fin_cases i <;> simp [hex]
  rw [v1, v2, v3, hex a, hex p, hex q]
  unfold sec2
  simp
  ring

/-- `d* ν` on a basis vector in a frame, at nearby points: the 1-form `d*ν`. -/
theorem dstar2_apply (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (y : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) (q : Fin 4) :
    (TauCeti.SmoothForm.codifferential o (show 1 + 1 + 2 = 4 by norm_num) ν).val y ![b q] =
      -∑ a, covForm ν.val y (b a) ![b a, b q] := by
  have h := codifferential_frame_aux o (k := 1) (l := 2) (show 1 + 1 + 2 = 4 by norm_num) ν y b ![b q]
  rw [h]
  congr 1

/-- `∇_v (d*ν)(b q)` in a frame. -/
theorem cov_dstar2 (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) (v : TangentSpace 𝓘₄ x) (q : Fin 4) :
    covForm (TauCeti.SmoothForm.codifferential o (show 1 + 1 + 2 = 4 by norm_num) ν).val x v ![b q] =
      -∑ a, sec2 ν x v (b a) (b a) (b q) := by
  obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
  have d1 := deriv1 (TauCeti.SmoothForm.codifferential o (show 1 + 1 + 2 = 4 by norm_num) ν)
    he he0 ![q] v
  have h3 : (fun i => e (![q] i) x) = ![b q] := by funext i; fin_cases i <;> simp [hex]
  rw [h3] at d1
  rw [← d1]
  have hG : (fun y => (TauCeti.SmoothForm.codifferential o (show 1 + 1 + 2 = 4 by norm_num) ν).val y
      (fun i => e (![q] i) y)) =ᶠ[𝓝 x] fun y => ∑ a : Fin 4, (-1 : ℝ) *
        covForm ν.val y (e a y) (fun i => e (![a, q] i) y) := by
    filter_upwards [hev] with y hy
    obtain ⟨b', hb'⟩ := hy
    have e1 : (fun i => e (![q] i) y) = ![b' q] := by funext i; fin_cases i <;> simp [hb']
    rw [e1, dstar2_apply o ν y b' q, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e2 : (fun i => e (![a, q] i) y) = ![b' a, b' q] := by
      funext i; fin_cases i <;> simp [hb']
    rw [e2, ← hb' a]
    ring
  rw [Filter.EventuallyEq.mvfderiv_eq hG]
  have hmd : ∀ a : Fin 4, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
      (fun y => covForm ν.val y (e a y) (fun i => e (![a, q] i) y)) x :=
    fun a => mdiff_covForm_frame_k ν he _ _
  rw [mvfderiv_lin (fun a y => covForm ν.val y (e a y) (fun i => e (![a, q] i) y))
    (fun _ => (-1 : ℝ)) hmd]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := deriv2 ν he he0 a ![a, q] v
  rw [this]
  have v2 : (fun i => e (![a, q] i) x) = ![b a, b q] := by funext i; fin_cases i <;> simp [hex]
  rw [v2, hex a]
  unfold sec2
  ring

/-- `d d* ν` on a pair of basis vectors. -/
theorem dd_star2 (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) (p q : Fin 4) :
    (TauCeti.mextDerivₗ 𝓘₄ 1
      (TauCeti.SmoothForm.codifferential o (show 1 + 1 + 2 = 4 by norm_num) ν)).val x ![b p, b q] =
      -∑ a, sec2 ν x (b p) (b a) (b a) (b q) + ∑ a, sec2 ν x (b q) (b a) (b a) (b p) := by
  rw [Bochner1Aux.d1_apply, cov_dstar2, cov_dstar2]
  ring

/-- **Stage (i).** `Δ^Hν(b_p, b_q)` in an orthonormal basis. -/
theorem hodgeLap2_frame (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) (p q : Fin 4) :
    (TauCeti.SmoothForm.hodgeLaplacian o (show 2 + 2 = 4 by norm_num) ν).val x ![b p, b q] =
      -∑ a, (sec2 ν x (b a) (b a) (b p) (b q) - sec2 ν x (b a) (b p) (b a) (b q) +
        sec2 ν x (b a) (b q) (b a) (b p)) +
      (-∑ a, sec2 ν x (b p) (b a) (b a) (b q) + ∑ a, sec2 ν x (b q) (b a) (b a) (b p)) := by
  rw [hodgeLap2_split]
  simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  rw [dstar_d2 o ν x b p q, dd_star2 o ν x b p q]

end WedgeW
end Existence
end EinsteinSmallDiameter
