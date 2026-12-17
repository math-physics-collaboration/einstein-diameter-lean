import EinsteinSmallDiameter.Existence.CoreAsdAux2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NumberOperator

/-!
# Second derivatives of a closed anti-self-dual 2-form

Pure finite-sum algebra (`trace_of_asd_cyc`, `rough_alg`) and the passage from pointwise frame
relations to second covariant derivatives (`deriv2_rel`, `closed_cyc`, `ricci_entries`).
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Filter CovariantDerivative
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace AsdAux
open Construction Form4

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- For an array antisymmetric and anti-self-dual in its last two slots with vanishing cyclic sums,
the trace vanishes. -/
theorem trace_of_asd_cyc (t : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ht : ∀ a b c, t a b c = -t a c b)
    (hasd : ∀ a, t a 0 1 = -t a 2 3 ∧ t a 0 2 = t a 1 3 ∧ t a 0 3 = -t a 1 2)
    (hcyc : ∀ a b c, t a b c + t b c a + t c a b = 0) (c : Fin 4) :
    ∑ a, t a a c = 0 := by
  have h0 : ∀ a, t a a a = 0 := fun a => by have := ht a a a; linarith
  rw [Fin.sum_univ_four]
  fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  · have a0 := hasd 0; have a1 := hasd 1; have a2 := hasd 2; have a3 := hasd 3
    have c123 := hcyc 1 2 3; have c023 := hcyc 0 2 3; have c013 := hcyc 0 1 3; have c012 := hcyc 0 1 2
    have z0 := h0 0; have z1 := h0 1; have z2 := h0 2; have z3 := h0 3
    have := ht 0 1 0; have := ht 0 2 0; have := ht 0 3 0
    have := ht 1 0 1; have := ht 1 2 1; have := ht 1 3 1; have := ht 1 0 2; have := ht 1 0 3
    have := ht 2 0 1; have := ht 2 1 2; have := ht 2 3 2; have := ht 2 0 2; have := ht 2 0 3
    have := ht 3 0 1; have := ht 3 1 3; have := ht 3 2 3; have := ht 3 0 2; have := ht 3 0 3
    have := ht 0 1 2; have := ht 0 1 3; have := ht 0 2 3; have := ht 1 2 3; have := ht 2 1 3
    have := ht 3 1 2; have := ht 2 1 0; have := ht 3 1 0; have := ht 1 3 0; have := ht 0 3 1
    have := ht 1 0 0; have := ht 2 0 0; have := ht 3 0 0; have := ht 1 1 0; have := ht 2 2 0
    have := ht 3 3 0; have := ht 0 0 1; have := ht 2 2 1; have := ht 3 3 1; have := ht 0 0 2
    have := ht 1 1 2; have := ht 3 3 2; have := ht 0 0 3; have := ht 1 1 3; have := ht 2 2 3
    linarith


theorem sum_bound (X Y : Fin 4 → Fin 4 → ℝ) {B m : ℝ} (hX : ∀ c e, |X c e| ≤ B)
    (hY : ∀ c e, |Y c e| ≤ m) :
    |∑ c, ∑ e, X c e * Y c e| ≤ 16 * (B * m) := by
  have h1 : ∀ c e, |X c e * Y c e| ≤ B * m := fun c e => by
    rw [abs_mul]; exact mul_le_mul (hX c e) (hY c e) (abs_nonneg _) ((abs_nonneg _).trans (hX c e))
  calc |∑ c, ∑ e, X c e * Y c e| ≤ ∑ c, |∑ e, X c e * Y c e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, ∑ e, |X c e * Y c e| :=
        Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin 4, ∑ e : Fin 4, B * m := Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun e _ => h1 c e
    _ = 16 * (B * m) := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- The rough Laplacian of a closed, co-closed anti-self-dual form is a curvature term. -/
theorem rough_alg (N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (n : Fin 4 → Fin 4 → ℝ)
    (hN1 : ∀ p c a b, N p c a b = -N p c b a)
    (hN2 : ∀ p c, N p c 0 1 = -N p c 2 3 ∧ N p c 0 2 = N p c 1 3 ∧ N p c 0 3 = -N p c 1 2)
    (hN3 : ∀ p c a b, N p c a b + N p a b c + N p b c a = 0)
    (hR : ∀ c a b d, N c a b d - N a c b d =
      -(∑ e, Rm c a b e * n e d + ∑ e, Rm c a d e * n b e))
    {B m : ℝ} (hRm : ∀ u v w z, |Rm u v w z| ≤ B) (hn : ∀ a b, |n a b| ≤ m) (a b : Fin 4) :
    |∑ c, N c c a b| ≤ 64 * (B * m) := by
  have htr : ∀ p b, ∑ c, N p c c b = 0 := fun p b =>
    trace_of_asd_cyc (fun c a b => N p c a b) (hN1 p) (hN2 p) (hN3 p) b
  have e1 : ∀ c, N c c a b = -N c a b c - N c b c a := fun c => by
    have := hN3 c c a b; linarith
  have hs1 : ∑ c, N c a b c = -∑ c, (∑ e, Rm c a b e * n e c + ∑ e, Rm c a c e * n b e) := by
    have h0 : ∑ c, N a c b c = 0 := by
      have := htr a b
      have : ∑ c, N a c b c = -∑ c, N a c c b := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun c _ => hN1 a c b c
      linarith
    have : ∑ c, N c a b c = ∑ c, (N c a b c - N a c b c) + ∑ c, N a c b c := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [this, h0, add_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => hR c a b c
  have hs2 : ∑ c, N c b c a = -∑ c, (∑ e, Rm c b c e * n e a + ∑ e, Rm c b a e * n c e) := by
    have h0 := htr b a
    have : ∑ c, N c b c a = ∑ c, (N c b c a - N b c c a) + ∑ c, N b c c a := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [this, h0, add_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => hR c b c a
  have hfin : ∑ c, N c c a b =
      ∑ c, ∑ e, Rm c a b e * n e c + ∑ c, ∑ e, Rm c a c e * n b e +
      ∑ c, ∑ e, Rm c b c e * n e a + ∑ c, ∑ e, Rm c b a e * n c e := by
    have : ∑ c, N c c a b = -∑ c, N c a b c - ∑ c, N c b c a := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ => e1 c
    rw [this, hs1, hs2]
    simp only [Finset.sum_add_distrib]; ring
  rw [hfin]
  have b1 := sum_bound (fun c e => Rm c a b e) (fun c e => n e c) (fun c e => hRm _ _ _ _) (fun c e => hn _ _)
  have b2 := sum_bound (fun c e => Rm c a c e) (fun c e => n b e) (fun c e => hRm _ _ _ _) (fun c e => hn _ _)
  have b3 := sum_bound (fun c e => Rm c b c e) (fun c e => n e a) (fun c e => hRm _ _ _ _) (fun c e => hn _ _)
  have b4 := sum_bound (fun c e => Rm c b a e) (fun c e => n c e) (fun c e => hRm _ _ _ _) (fun c e => hn _ _)
  calc _ ≤ |∑ c, ∑ e, Rm c a b e * n e c| + |∑ c, ∑ e, Rm c a c e * n b e| +
        |∑ c, ∑ e, Rm c b c e * n e a| + |∑ c, ∑ e, Rm c b a e * n c e| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ 64 * (B * m) := by linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

/-- Frame sum of squares of a 2-form. -/
noncomputable def frameSq (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (y : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) : ℝ :=
  ∑ a, ∑ c, (ν.val y ![b a, b c]) ^ 2

theorem frameSq_eq_two_inner (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (y : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) :
    frameSq ν y b =
      2 * TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (ν.val y) (ν.val y) := by
  have h := b.sum_sum_alternatingFormInner_curryLeft_curryLeft (ν.val y)
  have h0 : ∀ j i, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 0
      (((ν.val y).curryLeft (b j)).curryLeft (b i))
      (((ν.val y).curryLeft (b j)).curryLeft (b i)) =
      (ν.val y ![b j, b i]) ^ 2 := by
    intro j i
    rw [TauCeti.alternatingFormInner_zero_apply _ _ ![]]
    have : ((ν.val y).curryLeft (b j)).curryLeft (b i) ![] =
        ν.val y ![b j, b i] := by
      rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [this]; ring
  simp only [h0] at h
  unfold frameSq
  norm_num at h
  linarith

theorem frameSq_eq (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (y : M)
    (b b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) :
    frameSq ν y b = frameSq ν y b' := by
  rw [frameSq_eq_two_inner, frameSq_eq_two_inner]

/-- Linear relations between covariant derivatives of a form in a frame, valid near `x`, pass to
second derivatives. -/
theorem deriv2_rel {k n : ℕ} (ν : TauCeti.SmoothForm 𝓘₄ M ℝ k) {x : M}
    {e : Fin 4 → Π q : M, TangentSpace 𝓘₄ q}
    (he : ∀ i, ContMDiff 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
        (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘₄) y (e i y)))
    (he0 : ∀ i, leviCivitaConnection 𝓘₄ M (e i) x = 0)
    (A : Fin n → Fin 4) (w : Fin n → Fin k → Fin 4) (coef : Fin n → ℝ)
    (hev : ∀ᶠ y in 𝓝 x, ∑ t, coef t * covForm ν.val y (e (A t) y) (fun i => e (w t i) y) = 0)
    (u : TangentSpace 𝓘₄ x) :
    ∑ t, coef t * (formCov M k).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M)
      (toMult ν.val) x u (e (A t) x) (fun i => e (w t i) x) = 0 := by
  have hd : ∀ t, MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ)
      (fun y => covForm ν.val y (e (A t) y) (fun i => e (w t i) y)) x := by
    intro t
    have hA := contMDiff_toMult ν
    have hB := (formCov M k).contMDiff_apply (n := ∞) (σ := toMult ν.val) (he (A t))
      (by simpa using hA)
    have h := (contMDiff_eval_mult hB (fun i => he (w t i))).mdifferentiableAt (x := x) (by simp)
    exact ((mdifferentiableAt_totalSpace _ _).1 h).2
  have h1 := Filter.EventuallyEq.mvfderiv_eq (I := 𝓘₄)
    (show (fun y => ∑ t, coef t * covForm ν.val y (e (A t) y) (fun i => e (w t i) y))
      =ᶠ[𝓝 x] fun _ => (0 : ℝ) from hev)
  have h2 : mvfderiv 𝓘₄ (fun y => ∑ t, coef t * covForm ν.val y (e (A t) y) (fun i => e (w t i) y)) x
      = ∑ t, coef t • mvfderiv 𝓘₄ (fun y => covForm ν.val y (e (A t) y) (fun i => e (w t i) y)) x := by
    have := mvfderiv_finset_sum (Finset.univ : Finset (Fin n))
      (fun t y => coef t * covForm ν.val y (e (A t) y) (fun i => e (w t i) y)) (x := x)
      (fun t _ => (hd t).const_smul (coef t))
    rw [this]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact TauCeti.mvfderiv_const_smul_field (I := 𝓘₄)
      (fun y => covForm ν.val y (e (A t) y) (fun i => e (w t i) y)) x (coef t)
  rw [h2, mvfderiv_const (I := 𝓘₄) (0 : ℝ)] at h1
  have h3 := congrArg (fun L => L u) h1
  simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [deriv2 ν he he0 (A t) (w t) u]


theorem vec2_eq {V : Type*} (f : Fin 4 → V) (a b : Fin 4) :
    (fun i : Fin 2 => f (![a, b] i)) = ![f a, f b] := by
  funext i; fin_cases i <;> rfl

theorem vec2e (e : Fin 4 → Π q : M, TangentSpace 𝓘₄ q) (y : M) (a d : Fin 4) :
    (fun i : Fin 2 => e (![a, d] i) y) = ![e a y, e d y] := by
  funext i; fin_cases i <;> rfl

theorem vec2b {x : M} (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) (a d : Fin 4) :
    (fun i : Fin 2 => b (![a, d] i)) = ![b a, b d] := by
  funext i; fin_cases i <;> rfl

/-- `dν = 0` in the cyclic form, for arbitrary tangent vectors. -/
theorem closed_cyc (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (hclosed : TauCeti.mextDerivₗ 𝓘₄ 2 ν = 0)
    (y : M) (u v w : TangentSpace 𝓘₄ y) :
    covForm ν.val y u ![v, w] + covForm ν.val y v ![w, u] + covForm ν.val y w ![u, v] = 0 := by
  have h := Form4.mextDeriv_eq_alt_covForm ν y ![u, v, w]
  have h0 : TauCeti.mextDeriv ν.val = 0 := by
    have := congrArg Subtype.val hclosed
    simpa using this
  rw [h0] at h
  simp [Fin.sum_univ_succ] at h
  have r1 : Fin.removeNth 1 ![u, v, w] = ![u, w] := by
    funext i; fin_cases i <;> rfl
  have r2 : Fin.removeNth 2 ![u, v, w] = ![u, v] := by
    funext i; fin_cases i <;> rfl
  rw [r1, r2] at h
  have s1 : Form4.covForm ν.val y v ![u, w] = - Form4.covForm ν.val y v ![w, u] := by
    have := (Form4.covFormAlt ν y v).map_swap ![u, w] (i := 0) (j := 1) (by decide)
    have e : (![u, w] ∘ Equiv.swap (0 : Fin 2) 1) = ![w, u] := by
      funext i; fin_cases i <;> simp
    rw [e] at this
    have h2 : Form4.covForm ν.val y v ![w, u] = - Form4.covForm ν.val y v ![u, w] := this
    linarith
  rw [s1] at h
  linarith

theorem covForm_antisym (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (y : M) (v p q : TangentSpace 𝓘₄ y) :
    covForm ν.val y v ![p, q] + covForm ν.val y v ![q, p] = 0 := by
  have := (Form4.covFormAlt ν y v).map_swap ![p, q] (i := 0) (j := 1) (by decide)
  have e : (![p, q] ∘ Equiv.swap (0 : Fin 2) 1) = ![q, p] := by
    funext i; fin_cases i <;> simp
  rw [e] at this
  have h2 : Form4.covForm ν.val y v ![q, p] = - Form4.covForm ν.val y v ![p, q] := this
  linarith


theorem expand2_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) (b : OrthonormalBasis (Fin 4) ℝ V) (v w : V) :
    α ![v, w] = ∑ e, ⟪b e, v⟫_ℝ * α ![b e, w] := by
  have h : ∀ u, α ![u, w] = (α.curryLeft u) ![w] := fun u => by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  rw [h v]
  conv_lhs => rw [← b.sum_repr' v]
  simp only [map_sum, map_smul, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun e _ => by rw [h]

theorem expand2_right {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) (b : OrthonormalBasis (Fin 4) ℝ V) (v w : V) :
    α ![v, w] = ∑ e, ⟪b e, w⟫_ℝ * α ![v, b e] := by
  have hs : ∀ p q : V, α ![p, q] = - α ![q, p] := fun p q => by
    have := α.toAlternatingMap.map_swap ![p, q] (i := 0) (j := 1) (by decide)
    have e : (![p, q] ∘ Equiv.swap (0 : Fin 2) 1) = ![q, p] := by
      funext i; fin_cases i <;> simp
    rw [e] at this
    have h2 : α ![q, p] = - α ![p, q] := this
    linarith
  rw [hs v w, expand2_left α b w v, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ => by rw [hs (b e) v]; ring

/-- Ricci identity in a frame. -/
theorem ricci_entries (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) (c a p d : Fin 4) :
    (formCov M 2).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M) (toMult ν.val) x
        (b c) (b a) ![b p, b d] -
      (formCov M 2).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M) (toMult ν.val) x
        (b a) (b c) ![b p, b d] =
    -(∑ e, ⟪(leviCivitaConnection 𝓘₄ M).curvatureTensor x (b c) (b a) (b p), b e⟫_ℝ *
          ν.val x ![b e, b d] +
      ∑ e, ⟪(leviCivitaConnection 𝓘₄ M).curvatureTensor x (b c) (b a) (b d), b e⟫_ℝ *
          ν.val x ![b p, b e]) := by
  rw [secondCov_sub_swap_apply ν x (b c) (b a) ![b p, b d]]
  simp only [Fin.sum_univ_two]
  have u0 : Function.update ![b p, b d] 0
      ((leviCivitaConnection 𝓘₄ M).curvatureTensor x (b c) (b a) (b p)) =
      ![(leviCivitaConnection 𝓘₄ M).curvatureTensor x (b c) (b a) (b p), b d] := by
    funext i; fin_cases i <;> simp
  have u1 : Function.update ![b p, b d] 1
      ((leviCivitaConnection 𝓘₄ M).curvatureTensor x (b c) (b a) (b d)) =
      ![b p, (leviCivitaConnection 𝓘₄ M).curvatureTensor x (b c) (b a) (b d)] := by
    funext i; fin_cases i <;> simp
  have e0 : ((![b p, b d] : Fin 2 → TangentSpace 𝓘₄ x) 0) = b p := rfl
  have e1 : ((![b p, b d] : Fin 2 → TangentSpace 𝓘₄ x) 1) = b d := rfl
  rw [e0, e1, u0, u1, expand2_left (ν.val x) b, expand2_right (ν.val x) b
    (b p) ((leviCivitaConnection 𝓘₄ M).curvatureTensor x (b c) (b a) (b d))]
  congr 1
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => by rw [real_inner_comm])
    (Finset.sum_congr rfl fun e _ => by rw [real_inner_comm])


/-- **Rough Laplacian bound for a closed anti-self-dual 2-form**, in a positively oriented
orthonormal frame at `x` (`CoreAsd.rough_laplacian_bound'`). -/
theorem rough_gen (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4)) (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2)
    (hclosed : TauCeti.mextDerivₗ 𝓘₄ 2 ν = 0)
    (hasd : TauCeti.SmoothForm.hodgeStar o (show 2 + 2 = 4 by norm_num) ν = -ν)
    (x : M) (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x))
    (hb : b.toBasis.orientation = o.orientationAt x) {B : ℝ}
    (hB : ∀ u v w : TangentSpace 𝓘₄ x,
      ‖(leviCivitaConnection 𝓘₄ M).curvatureTensor x u v w‖ ≤ B * ‖u‖ * ‖v‖ * ‖w‖) :
    ∑ a, ∑ c, (∑ p, (formCov M 2).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M)
        (toMult ν.val) x (b p) (b p) ![b a, b c]) ^ 2 ≤ (256 * B) ^ 2 * frameSq ν x b := by
  obtain ⟨e, he, hev, he0, hex⟩ := exists_frame b
  have hor := frame_eventually_oriented o b hb he hev hex
  have hB0 : 0 ≤ B := by
    have := hB (b 0) (b 0) (b 0)
    simp only [OrthonormalBasis.norm_eq_one, mul_one] at this
    exact (norm_nonneg _).trans this
  set N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun p c a d =>
    (formCov M 2).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M)
      (toMult ν.val) x (b p) (b c) ![b a, b d] with hN
  have hN1 : ∀ p c a d, N p c a d = -N p c d a := by
    intro p c a d
    have h := deriv2_rel ν he he0 (A := ![c, c]) (w := ![![a, d], ![d, a]]) (coef := ![1, 1])
      (Filter.Eventually.of_forall fun y => by
        simp only [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec2e, one_mul]
        exact covForm_antisym ν y _ _ _) (b p)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, vec2e, one_mul,
      hex] at h
    rw [vec2b b a d, vec2b b d a] at h
    simp only [hN]
    linarith
  have hN3 : ∀ p c a d, N p c a d + N p a d c + N p d c a = 0 := by
    intro p c a d
    have h := deriv2_rel ν he he0 (A := ![c, a, d]) (w := ![![a, d], ![d, c], ![c, a]])
      (coef := ![1, 1, 1])
      (Filter.Eventually.of_forall fun y => by
        simp only [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec2e, one_mul,
          Matrix.head_cons, Matrix.tail_cons]
        exact closed_cyc ν hclosed y _ _ _) (b p)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      one_mul, hex, Matrix.head_cons, Matrix.tail_cons] at h
    rw [vec2b b a d, vec2b b d c, vec2b b c a] at h
    simp only [hN]
    linarith
  have hasdE : ∀ (c : Fin 4) (r1 r2 r3 r4 : Fin 4) (sg : ℝ),
      (∀ y (b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)),
        b'.toBasis.orientation = o.orientationAt y → ∀ v,
        covForm ν.val y v ![b' r1, b' r2] = sg * covForm ν.val y v ![b' r3, b' r4]) →
      ∀ p, N p c r1 r2 = sg * N p c r3 r4 := by
    intro c r1 r2 r3 r4 sg hall p
    have hev' : ∀ᶠ y in 𝓝 x, ∑ t, (![1, -sg] : Fin 2 → ℝ) t *
        covForm ν.val y (e (![c, c] t) y) (fun i => e (![![r1, r2], ![r3, r4]] t i) y) = 0 := by
      filter_upwards [hor] with y hy
      obtain ⟨b', hb1, hb2⟩ := hy
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, vec2e]
      have := hall y b' hb2 (e c y)
      have e1 : ∀ i, e i y = b' i := fun i => (hb1 i).symm
      simp only [e1]
      simp only [e1] at this
      rw [this]; ring
    have h := deriv2_rel ν he he0 (A := ![c, c]) (w := ![![r1, r2], ![r3, r4]])
      (coef := ![1, -sg]) hev' (b p)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hex] at h
    rw [vec2b b r1 r2, vec2b b r3 r4] at h
    simp only [hN]
    linarith
  have hN2 : ∀ p c, N p c 0 1 = -N p c 2 3 ∧ N p c 0 2 = N p c 1 3 ∧ N p c 0 3 = -N p c 1 2 := by
    intro p c
    refine ⟨?_, ?_, ?_⟩
    · rw [hasdE c 0 1 2 3 (-1) (fun y b' hb' v => by
        have := ((asd_frame_gen o ν hasd y b' hb').2 v).1; linarith) p]; ring
    · rw [hasdE c 0 2 1 3 1 (fun y b' hb' v => by
        have := ((asd_frame_gen o ν hasd y b' hb').2 v).2.1; linarith) p]; ring
    · rw [hasdE c 0 3 1 2 (-1) (fun y b' hb' v => by
        have := ((asd_frame_gen o ν hasd y b' hb').2 v).2.2; linarith) p]; ring
  set Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun u v w z =>
    ⟪(leviCivitaConnection 𝓘₄ M).curvatureTensor x (b u) (b v) (b w), b z⟫_ℝ with hRm
  set n : Fin 4 → Fin 4 → ℝ := fun a d => ν.val x ![b a, b d] with hn
  have hR : ∀ c a p d, N c a p d - N a c p d =
      -(∑ e, Rm c a p e * n e d + ∑ e, Rm c a d e * n p e) := by
    intro c a p d
    exact ricci_entries ν x b c a p d
  set m : ℝ := Real.sqrt (frameSq ν x b) with hm
  have hn' : ∀ a d, |n a d| ≤ m := by
    intro a d
    apply Real.abs_le_sqrt
    have : (ν.val x ![b a, b d]) ^ 2 ≤ frameSq ν x b := by
      unfold frameSq
      calc (ν.val x ![b a, b d]) ^ 2 ≤ ∑ c, (ν.val x ![b a, b c]) ^ 2 :=
            Finset.single_le_sum (f := fun c => (ν.val x ![b a, b c]) ^ 2)
              (fun c _ => sq_nonneg _) (Finset.mem_univ d)
        _ ≤ ∑ a', ∑ c, (ν.val x ![b a', b c]) ^ 2 :=
            Finset.single_le_sum (f := fun a' => ∑ c, (ν.val x ![b a', b c]) ^ 2)
              (fun a' _ => Finset.sum_nonneg fun c _ => sq_nonneg _) (Finset.mem_univ a)
    exact this
  have hRm' : ∀ u v w z, |Rm u v w z| ≤ B := by
    intro u v w z
    have h1 := abs_real_inner_le_norm
      ((leviCivitaConnection 𝓘₄ M).curvatureTensor x (b u) (b v) (b w)) (b z)
    have h2 := hB (b u) (b v) (b w)
    simp only [OrthonormalBasis.norm_eq_one, mul_one] at h1 h2
    exact h1.trans h2
  have hbound := fun a c => rough_alg N Rm n hN1 hN2 hN3 hR hRm' hn' a c
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm2 : m ^ 2 = frameSq ν x b := by
    rw [hm, Real.sq_sqrt]
    unfold frameSq; positivity
  have hsq : ∀ a c, (∑ p, N p p a c) ^ 2 ≤ (64 * (B * m)) ^ 2 := fun a c => by
    have := hbound a c
    exact sq_le_sq' (by linarith [abs_le.1 this]) (abs_le.1 this).2
  calc ∑ a, ∑ c, (∑ p, N p p a c) ^ 2 ≤ ∑ a : Fin 4, ∑ c : Fin 4, (64 * (B * m)) ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hsq a c
    _ = (256 * B) ^ 2 * frameSq ν x b := by
        rw [← hm2]; simp [Finset.sum_const, Finset.card_univ]; ring

end AsdAux
end Existence
end EinsteinSmallDiameter
