import EinsteinSmallDiameter.NearlyParallel.FormConnection
import EinsteinSmallDiameter.NearlyParallel.Frame

/-!
# L1: the covariant derivatives of `φ` and `ψ = ⋆φ`

Main results (for a nearly parallel G₂-structure with `τ₀ ≠ 0`, at every point):
* N1 `covForm_phi_eq`: `∇_v φ = (τ₀/4) ι_v ψ`;
* N2 `covForm_psi_eq`: `∇_v ψ = -(τ₀/4) v♭ ∧ φ`.

Differential lemmas: F1 `covForm_linT1` and F2 `covForm_psi_eq_contract` (derivatives at a point
of the identities I1, I2, which hold near the point), with helpers D8, `covForm_smul`.
Assembly in coordinates of a G₂ frame: N1a–N1d (via `Alg.eq_iota_psi_of_linT1`,
`Alg.torsion_eq_smul_id`).
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Bundle CovariantDerivative

set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace NearlyParallel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E7) ∞ E7 (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x)]

open Alg

/-- The 4-form `ψ = ⋆φ` of a nearly parallel G₂-structure, as a smooth form. -/
noncomputable def NearlyParallelG2.psi (P : NearlyParallelG2 M) :
    TauCeti.SmoothForm 𝓘(ℝ, E7) M ℝ 4 :=
  TauCeti.SmoothForm.hodgeStar P.o (by norm_num : 3 + 4 = 7) P.φ

theorem NearlyParallelG2.psi_val (P : NearlyParallelG2 M) :
    P.psi.val = TauCeti.RoughForm.hodgeStar P.o (by norm_num : 3 + 4 = 7) P.φ.val := rfl

/-- `dψ = 0` when `τ₀ ≠ 0`: apply `d` to `dφ = τ₀ ψ` and use `d ∘ d = 0`. -/
theorem NearlyParallelG2.mextDeriv_psi (P : NearlyParallelG2 M) (hτ : P.τ₀ ≠ 0) :
    TauCeti.mextDeriv P.psi.val = 0 := by
  have h := TauCeti.SmoothForm.mextDeriv_mextDeriv P.φ
  rw [P.eqn, TauCeti.mextDeriv_smul] at h
  rw [P.psi_val]
  exact (smul_eq_zero.1 h).resolve_left hτ

/-- **D8.** For smooth fields `A, C` parallel at `x`, the function `⟨A, C⟩` has zero
differential at `x` (metric compatibility, `CovariantDerivative.isMetricCompatible_iff` for
`leviCivitaConnection`, `CovariantDerivative.isMetricCompatible_leviCivitaConnection`). -/
theorem mvfderiv_inner_eq_zero_of_parallelAt {x : M} {A C : Π y : M, TangentSpace 𝓘(ℝ, E7) y}
    (hA : MDifferentiableAt 𝓘(ℝ, E7) (𝓘(ℝ, E7).prod 𝓘(ℝ, E7))
      (fun y ↦ TotalSpace.mk' E7 (E := TangentSpace 𝓘(ℝ, E7)) y (A y)) x)
    (hC : MDifferentiableAt 𝓘(ℝ, E7) (𝓘(ℝ, E7).prod 𝓘(ℝ, E7))
      (fun y ↦ TotalSpace.mk' E7 (E := TangentSpace 𝓘(ℝ, E7)) y (C y)) x)
    (hA0 : leviCivitaConnection 𝓘(ℝ, E7) M A x = 0)
    (hC0 : leviCivitaConnection 𝓘(ℝ, E7) M C x = 0) :
    mvfderiv 𝓘(ℝ, E7) (fun y ↦ ⟪A y, C y⟫) x = 0 :=
  (isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, E7)) (M := M)).mvfderiv_inner_eq_zero_of_cov_eq_zero
    hA hC hA0 hC0

/-- `∇` is linear in the form: `∇(c α) = c ∇α` for a smooth form `α` (both sections are
differentiable; `isCovariantDerivativeOnUniv` with a constant function, or
`continuousMultilinearMap_apply` on both sides). -/
theorem covForm_smul {k : ℕ} (c : ℝ) (α : TauCeti.SmoothForm 𝓘(ℝ, E7) M ℝ k) (x : M)
    (v : TangentSpace 𝓘(ℝ, E7) x) :
    covForm (c • α).val x v = c • covForm α.val x v := by
  have h := (formCov M k).isCovariantDerivativeOnUniv.smul_const c
    ((contMDiff_toMult α).mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ x) (x := x)
  unfold covForm
  have e : toMult (c • α).val = c • toMult α.val := rfl
  rw [e, h]
  rfl

/-- `Y` is differentiable at `x` and parallel at `x`. -/
def IsParAt (x : M) (Y : Π y : M, TangentSpace 𝓘(ℝ, E7) y) : Prop :=
  MDifferentiableAt 𝓘(ℝ, E7) (𝓘(ℝ, E7).prod 𝓘(ℝ, E7))
      (fun y ↦ TotalSpace.mk' E7 (E := TangentSpace 𝓘(ℝ, E7)) y (Y y)) x ∧
    leviCivitaConnection 𝓘(ℝ, E7) M Y x = 0

theorem mdiff_apply_parAt {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E7) M ℝ k) {x : M}
    {Y : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E7) y} (hY : ∀ i, IsParAt x (Y i)) :
    MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ α.val y (fun i ↦ Y i y)) x :=
  α.mdifferentiableAt_apply_vectorField (fun i ↦ (hY i).1)

theorem mvfderiv_apply_parAt {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E7) M ℝ k) {x : M}
    {Y : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E7) y} (hY : ∀ i, IsParAt x (Y i))
    (v : TangentSpace 𝓘(ℝ, E7) x) :
    mvfderiv 𝓘(ℝ, E7) (fun y ↦ α.val y (fun i ↦ Y i y)) x v =
      covForm α.val x v (fun i ↦ Y i x) :=
  (covForm_apply_of_parallelAt α (fun i ↦ (hY i).1) (fun i ↦ (hY i).2) v).symm

theorem mvfderiv_mul_apply_parAt {k : ℕ} (α β : TauCeti.SmoothForm 𝓘(ℝ, E7) M ℝ k) {x : M}
    {Y Z : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E7) y} (hY : ∀ i, IsParAt x (Y i))
    (hZ : ∀ i, IsParAt x (Z i)) (v : TangentSpace 𝓘(ℝ, E7) x) :
    mvfderiv 𝓘(ℝ, E7) (fun y ↦ α.val y (fun i ↦ Y i y) * β.val y (fun i ↦ Z i y)) x v =
      α.val x (fun i ↦ Y i x) * covForm β.val x v (fun i ↦ Z i x) +
        β.val x (fun i ↦ Z i x) * covForm α.val x v (fun i ↦ Y i x) := by
  have h := mvfderiv_fun_mul (mdiff_apply_parAt α hY) (mdiff_apply_parAt β hZ)
  rw [h]
  simp [mvfderiv_apply_parAt α hY, mvfderiv_apply_parAt β hZ]

theorem mvfderiv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → M → ℝ) {x : M}
    (hf : ∀ i ∈ s, MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (f i) x) :
    mvfderiv 𝓘(ℝ, E7) (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, mvfderiv 𝓘(ℝ, E7) (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvfderiv_const (I := 𝓘(ℝ, E7)) (0 : ℝ) (x := x)
  | insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    have hs : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ ∑ j ∈ s, f j y) x := by
      have := MDifferentiableAt.sum (I := 𝓘(ℝ, E7)) (t := s) (f := f) (z := x) hf.2
      rwa [Finset.sum_fn] at this
    simp only [Finset.sum_insert hi]
    rw [mvfderiv_fun_add hf.1 hs, ih hf.2]


/-- Three vector fields as a family indexed by `Fin 3`. -/
abbrev vec3 (A B C : Π y : M, TangentSpace 𝓘(ℝ, E7) y) : Fin 3 → Π y : M, TangentSpace 𝓘(ℝ, E7) y :=
  ![A, B, C]

theorem vec3_apply (A B C : Π y : M, TangentSpace 𝓘(ℝ, E7) y) (y : M) :
    (fun i ↦ vec3 A B C i y) = ![A y, B y, C y] := by
  funext i; fin_cases i <;> rfl

/-- Four vector fields as a family indexed by `Fin 4`. -/
abbrev vec4 (A B C D : Π y : M, TangentSpace 𝓘(ℝ, E7) y) : Fin 4 → Π y : M, TangentSpace 𝓘(ℝ, E7) y :=
  ![A, B, C, D]

theorem vec4_apply (A B C D : Π y : M, TangentSpace 𝓘(ℝ, E7) y) (y : M) :
    (fun i ↦ vec4 A B C D i y) = ![A y, B y, C y, D y] := by
  funext i; fin_cases i <;> rfl

theorem mvfderiv_inner_mul_eq_zero {x : M} {X Y Z W : Π y : M, TangentSpace 𝓘(ℝ, E7) y}
    (hX : IsParAt x X) (hY : IsParAt x Y) (hZ : IsParAt x Z) (hW : IsParAt x W) :
    mvfderiv 𝓘(ℝ, E7) (fun y ↦ ⟪X y, Y y⟫ * ⟪Z y, W y⟫) x = 0 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ ⟪X y, Y y⟫) x :=
    MDifferentiableAt.inner_bundle hX.1 hY.1
  have h2 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ ⟪Z y, W y⟫) x :=
    MDifferentiableAt.inner_bundle hZ.1 hW.1
  rw [mvfderiv_fun_mul h1 h2, mvfderiv_inner_eq_zero_of_parallelAt hX.1 hY.1 hX.2 hY.2,
    mvfderiv_inner_eq_zero_of_parallelAt hZ.1 hW.1 hZ.2 hW.2]
  simp

/-- **F1 (derivative of I1).** For every orthonormal basis `b` of `T_xM` and `v, a, c`:
`∑_{k,l} [(∇_vφ)(a,b_k,b_l) φ(c,b_k,b_l) + φ(a,b_k,b_l) (∇_vφ)(c,b_k,b_l)] = 0`.

Proof idea: `TauCeti.Manifold.exists_contMDiff_geodesicFrame b` gives smooth fields `e` with
`e x = b`, orthonormal near `x`, parallel at `x`; D2 gives `A, C` parallel at `x` through `a, c`.
The function `y ↦ ∑_{k,l} φ_y(A,e_k,e_l) φ_y(C,e_k,e_l) - 6⟨A,C⟩` vanishes near `x` by
`contract1_of_g2Frame` (G₂ frame at `y` from `P.frame y`, orthonormal basis at `y` from the
geodesic frame), so its `mvfderiv` at `x` is `0` (`Filter.EventuallyEq.mfderiv_eq`-type lemma).
Compute it with the product and sum rules (`mvfderiv_mul`/`MDifferentiableAt.mul`-type lemmas),
D4 (`covForm_apply_of_parallelAt`, fields `![A, e k, e l]`) and D8. -/
theorem covForm_linT1 (P : NearlyParallelG2 M) (x : M)
    (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x))
    (v a c : TangentSpace 𝓘(ℝ, E7) x) :
    ∑ k, ∑ l, (covForm P.φ.val x v ![a, b k, b l] * P.φ.val x ![c, b k, b l] +
      P.φ.val x ![a, b k, b l] * covForm P.φ.val x v ![c, b k, b l]) = 0 := by
  obtain ⟨e, he, hnear, hpar, hex⟩ :=
    TauCeti.Manifold.exists_contMDiff_geodesicFrame (I := 𝓘(ℝ, E7)) (M := M) (p := x) b
  obtain ⟨A, hA, hAx, hApar⟩ := exists_parallelAt x a
  obtain ⟨C, hC, hCx, hCpar⟩ := exists_parallelAt x c
  have hAp : IsParAt x A := ⟨hA.mdifferentiableAt (by simp), hApar⟩
  have hCp : IsParAt x C := ⟨hC.mdifferentiableAt (by simp), hCpar⟩
  have hep : ∀ i, IsParAt x (e i) := fun i ↦ ⟨(he i).mdifferentiableAt (by simp), hpar i⟩
  have hY : ∀ k l, ∀ i, IsParAt x (vec3 A (e k) (e l) i) := by
    intro k l i; fin_cases i
    exacts [hAp, hep k, hep l]
  have hZ : ∀ k l, ∀ i, IsParAt x (vec3 C (e k) (e l) i) := by
    intro k l i; fin_cases i
    exacts [hCp, hep k, hep l]
  have hzero : (fun y ↦ ∑ k, ∑ l, (P.φ.val y (fun i ↦ vec3 A (e k) (e l) i y) *
        P.φ.val y (fun i ↦ vec3 C (e k) (e l) i y)) -
        6 * ⟪A y, C y⟫) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnear] with y hy
    obtain ⟨b', hb'⟩ := hy
    obtain ⟨bg, hbg⟩ := P.frame y
    have h := contract1_of_g2Frame hbg b' (A y) (C y)
    simp only [vec3_apply, ← hb']
    rw [h]; ring
  have h0 := hzero.mvfderiv_eq (I := 𝓘(ℝ, E7))
  have hinner : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ ⟪A y, C y⟫) x :=
    MDifferentiableAt.inner_bundle hAp.1 hCp.1
  have hG : ∀ k l, MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ (P.φ.val y (fun i ↦ vec3 A (e k) (e l) i y) *
        P.φ.val y (fun i ↦ vec3 C (e k) (e l) i y))) x :=
    fun k l ↦ (mdiff_apply_parAt P.φ (hY k l)).mul (mdiff_apply_parAt P.φ (hZ k l))
  have hSl : ∀ k, MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ ∑ l, (P.φ.val y (fun i ↦ vec3 A (e k) (e l) i y) *
        P.φ.val y (fun i ↦ vec3 C (e k) (e l) i y))) x := by
    intro k
    have := MDifferentiableAt.sum (I := 𝓘(ℝ, E7)) (t := Finset.univ) (z := x)
      (f := fun l y ↦ P.φ.val y (fun i ↦ vec3 A (e k) (e l) i y) *
        P.φ.val y (fun i ↦ vec3 C (e k) (e l) i y)) (fun l _ ↦ hG k l)
    rwa [Finset.sum_fn] at this
  have hS : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ ∑ k, ∑ l, (P.φ.val y (fun i ↦ vec3 A (e k) (e l) i y) *
        P.φ.val y (fun i ↦ vec3 C (e k) (e l) i y))) x := by
    have := MDifferentiableAt.sum (I := 𝓘(ℝ, E7)) (t := Finset.univ) (z := x)
      (f := fun k y ↦ ∑ l, (P.φ.val y (fun i ↦ vec3 A (e k) (e l) i y) *
        P.φ.val y (fun i ↦ vec3 C (e k) (e l) i y))) (fun k _ ↦ hSl k)
    rwa [Finset.sum_fn] at this
  have h6 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ 6 * ⟪A y, C y⟫) x :=
    mdifferentiableAt_const.mul hinner
  rw [mvfderiv_fun_sub hS h6, mvfderiv_finset_sum _ _ (fun k _ ↦ hSl k)] at h0
  simp only [mvfderiv_finset_sum _ _ (fun l _ ↦ hG _ l)] at h0
  have h6' : mvfderiv 𝓘(ℝ, E7) (fun y ↦ 6 * ⟪A y, C y⟫) x = 0 := by
    rw [mvfderiv_fun_mul mdifferentiableAt_const hinner,
      mvfderiv_inner_eq_zero_of_parallelAt hAp.1 hCp.1 hAp.2 hCp.2, mvfderiv_const]
    simp
  rw [h6'] at h0
  have h1 := congrArg (fun L ↦ L v) h0
  have h2 : ∀ k l, mvfderiv 𝓘(ℝ, E7) (fun y ↦ P.φ.val y (fun i ↦ vec3 A (e k) (e l) i y) *
      P.φ.val y (fun i ↦ vec3 C (e k) (e l) i y)) x v =
      P.φ.val x ![a, b k, b l] * covForm P.φ.val x v ![c, b k, b l] +
        P.φ.val x ![c, b k, b l] * covForm P.φ.val x v ![a, b k, b l] := by
    intro k l
    rw [mvfderiv_mul_apply_parAt P.φ P.φ (hY k l) (hZ k l) v, vec3_apply, vec3_apply, hAx, hCx,
      hex, hex]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, h2, mvfderiv_const,
    ContinuousLinearMap.zero_apply, sub_zero] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **F2 (derivative of I2).** For every orthonormal basis `b` of `T_xM`:
`(∇_vψ)(a₁,a₂,c₁,c₂) = ∑_l [(∇_vφ)(a₁,a₂,b_l) φ(c₁,c₂,b_l) + φ(a₁,a₂,b_l) (∇_vφ)(c₁,c₂,b_l)]`.

Proof idea: as F1, with the identity `contract2_of_g2Frame` near `x`: the function
`y ↦ ψ_y(A₁,A₂,C₁,C₂) - ∑_l φ_y(A₁,A₂,e_l) φ_y(C₁,C₂,e_l) + ⟨A₁,C₁⟩⟨A₂,C₂⟩ - ⟨A₁,C₂⟩⟨A₂,C₁⟩`
vanishes near `x`; D4 for `ψ` (4 parallel fields) and for `φ`, product rule, D8. -/
theorem covForm_psi_eq_contract (P : NearlyParallelG2 M) (x : M)
    (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x))
    (v a₁ a₂ c₁ c₂ : TangentSpace 𝓘(ℝ, E7) x) :
    covForm P.psi.val x v ![a₁, a₂, c₁, c₂] =
      ∑ l, (covForm P.φ.val x v ![a₁, a₂, b l] * P.φ.val x ![c₁, c₂, b l] +
        P.φ.val x ![a₁, a₂, b l] * covForm P.φ.val x v ![c₁, c₂, b l]) := by
  obtain ⟨e, he, hnear, hpar, hex⟩ :=
    TauCeti.Manifold.exists_contMDiff_geodesicFrame (I := 𝓘(ℝ, E7)) (M := M) (p := x) b
  obtain ⟨A₁, hA₁, hA₁x, hA₁par⟩ := exists_parallelAt x a₁
  obtain ⟨A₂, hA₂, hA₂x, hA₂par⟩ := exists_parallelAt x a₂
  obtain ⟨C₁, hC₁, hC₁x, hC₁par⟩ := exists_parallelAt x c₁
  obtain ⟨C₂, hC₂, hC₂x, hC₂par⟩ := exists_parallelAt x c₂
  have hA₁p : IsParAt x A₁ := ⟨hA₁.mdifferentiableAt (by simp), hA₁par⟩
  have hA₂p : IsParAt x A₂ := ⟨hA₂.mdifferentiableAt (by simp), hA₂par⟩
  have hC₁p : IsParAt x C₁ := ⟨hC₁.mdifferentiableAt (by simp), hC₁par⟩
  have hC₂p : IsParAt x C₂ := ⟨hC₂.mdifferentiableAt (by simp), hC₂par⟩
  have hep : ∀ i, IsParAt x (e i) := fun i ↦ ⟨(he i).mdifferentiableAt (by simp), hpar i⟩
  have hY4 : ∀ i, IsParAt x (vec4 A₁ A₂ C₁ C₂ i) := by
    intro i; fin_cases i
    exacts [hA₁p, hA₂p, hC₁p, hC₂p]
  have hY : ∀ l, ∀ i, IsParAt x (vec3 A₁ A₂ (e l) i) := by
    intro l i; fin_cases i
    exacts [hA₁p, hA₂p, hep l]
  have hZ : ∀ l, ∀ i, IsParAt x (vec3 C₁ C₂ (e l) i) := by
    intro l i; fin_cases i
    exacts [hC₁p, hC₂p, hep l]
  have hzero : (fun y ↦ P.psi.val y (fun i ↦ vec4 A₁ A₂ C₁ C₂ i y) -
        ∑ l, (P.φ.val y (fun i ↦ vec3 A₁ A₂ (e l) i y) * P.φ.val y (fun i ↦ vec3 C₁ C₂ (e l) i y))
        + ⟪A₁ y, C₁ y⟫ * ⟪A₂ y, C₂ y⟫ - ⟪A₁ y, C₂ y⟫ * ⟪A₂ y, C₁ y⟫) =ᶠ[nhds x]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hnear] with y hy
    obtain ⟨b', hb'⟩ := hy
    obtain ⟨bg, hbg⟩ := P.frame y
    have h := contract2_of_g2Frame hbg b' (A₁ y) (A₂ y) (C₁ y) (C₂ y)
    simp only [vec3_apply, vec4_apply, ← hb']
    rw [NearlyParallelG2.psi_val, h]; ring
  have h0 := hzero.mvfderiv_eq (I := 𝓘(ℝ, E7))
  have hψ := mdiff_apply_parAt P.psi hY4
  have hG : ∀ l, MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ (P.φ.val y (fun i ↦ vec3 A₁ A₂ (e l) i y) *
        P.φ.val y (fun i ↦ vec3 C₁ C₂ (e l) i y))) x :=
    fun l ↦ (mdiff_apply_parAt P.φ (hY l)).mul (mdiff_apply_parAt P.φ (hZ l))
  have hS : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ ∑ l, (P.φ.val y (fun i ↦ vec3 A₁ A₂ (e l) i y) *
        P.φ.val y (fun i ↦ vec3 C₁ C₂ (e l) i y))) x := by
    have := MDifferentiableAt.sum (I := 𝓘(ℝ, E7)) (t := Finset.univ) (z := x)
      (f := fun l y ↦ (P.φ.val y (fun i ↦ vec3 A₁ A₂ (e l) i y) *
        P.φ.val y (fun i ↦ vec3 C₁ C₂ (e l) i y))) (fun l _ ↦ hG l)
    rwa [Finset.sum_fn] at this
  have hI : ∀ {X Y Z W : Π y : M, TangentSpace 𝓘(ℝ, E7) y}, IsParAt x X → IsParAt x Y →
      IsParAt x Z → IsParAt x W →
      MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ ⟪X y, Y y⟫ * ⟪Z y, W y⟫) x := fun hX hY hZ hW ↦
    (MDifferentiableAt.inner_bundle hX.1 hY.1).mul (MDifferentiableAt.inner_bundle hZ.1 hW.1)
  have hψS : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ P.psi.val y (fun i ↦ vec4 A₁ A₂ C₁ C₂ i y) -
      ∑ l, (P.φ.val y (fun i ↦ vec3 A₁ A₂ (e l) i y) *
        P.φ.val y (fun i ↦ vec3 C₁ C₂ (e l) i y))) x := hψ.sub hS
  have hψSI : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ) (fun y ↦ P.psi.val y (fun i ↦ vec4 A₁ A₂ C₁ C₂ i y) -
      ∑ l, (P.φ.val y (fun i ↦ vec3 A₁ A₂ (e l) i y) *
        P.φ.val y (fun i ↦ vec3 C₁ C₂ (e l) i y)) + ⟪A₁ y, C₁ y⟫ * ⟪A₂ y, C₂ y⟫) x :=
    hψS.add (hI hA₁p hC₁p hA₂p hC₂p)
  rw [mvfderiv_fun_sub hψSI (hI hA₁p hC₂p hA₂p hC₁p),
    mvfderiv_fun_add hψS (hI hA₁p hC₁p hA₂p hC₂p), mvfderiv_fun_sub hψ hS,
    mvfderiv_finset_sum _ _ (fun l _ ↦ hG l),
    mvfderiv_inner_mul_eq_zero hA₁p hC₁p hA₂p hC₂p,
    mvfderiv_inner_mul_eq_zero hA₁p hC₂p hA₂p hC₁p] at h0
  have h1 := congrArg (fun L ↦ L v) h0
  have h2 : ∀ l, mvfderiv 𝓘(ℝ, E7) (fun y ↦ P.φ.val y (fun i ↦ vec3 A₁ A₂ (e l) i y) *
      P.φ.val y (fun i ↦ vec3 C₁ C₂ (e l) i y)) x v =
      P.φ.val x ![a₁, a₂, b l] * covForm P.φ.val x v ![c₁, c₂, b l] +
        P.φ.val x ![c₁, c₂, b l] * covForm P.φ.val x v ![a₁, a₂, b l] := by
    intro l
    rw [mvfderiv_mul_apply_parAt P.φ P.φ (hY l) (hZ l) v, vec3_apply, vec3_apply, hA₁x, hA₂x,
      hC₁x, hC₂x, hex]
  have h3 := mvfderiv_apply_parAt P.psi hY4 v
  rw [vec4_apply, hA₁x, hA₂x, hC₁x, hC₂x] at h3
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, h2, h3, mvfderiv_const, ContinuousLinearMap.zero_apply,
    sub_zero, add_zero] at h1
  rw [sub_eq_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- The intrinsic torsion matrix at `x` in the frame `b`:
`T a m = (1/24) ∑_{p,q,r} (∇_{b_a}φ)(b_p,b_q,b_r) ψ_{mpqr}`. -/
noncomputable def torsionMatrix (P : NearlyParallelG2 M) (x : M)
    (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)) (a m : Fin 7) : ℝ :=
  (1 / 24) * ∑ p, ∑ q, ∑ r, covForm P.φ.val x (b a) ![b p, b q, b r] * psiR m p q r

/-- Antisymmetry of `∇_vα` (3-form) in the first two slots (from D5 `covFormAlt`). -/
theorem covForm_swap12 {α : TauCeti.SmoothForm 𝓘(ℝ, E7) M ℝ 3} {x : M}
    (v p q r : TangentSpace 𝓘(ℝ, E7) x) :
    covForm α.val x v ![q, p, r] = -covForm α.val x v ![p, q, r] := by
  have h := (covFormAlt α x v).map_swap ![p, q, r] (i := 0) (j := 1) (by decide)
  have e : (![p, q, r] ∘ Equiv.swap (0 : Fin 3) 1) = ![q, p, r] := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  rw [e] at h
  simpa using h

/-- Antisymmetry of `∇_vα` (3-form) in the last two slots (from D5 `covFormAlt`). -/
theorem covForm_swap23 {α : TauCeti.SmoothForm 𝓘(ℝ, E7) M ℝ 3} {x : M}
    (v p q r : TangentSpace 𝓘(ℝ, E7) x) :
    covForm α.val x v ![p, r, q] = -covForm α.val x v ![p, q, r] := by
  have h := (covFormAlt α x v).map_swap ![p, q, r] (i := 1) (j := 2) (by decide)
  have e : (![p, q, r] ∘ Equiv.swap (1 : Fin 3) 2) = ![p, r, q] := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  rw [e] at h
  simpa using h

/-- **N1a (assembly).** In a G₂ frame, `(∇_{b_a}φ)(b_i,b_j,b_k) = ∑_m T_{am} ψ_{mijk}`, i.e.
`∇_{b_a}φ = ι_{T b_a} ψ`. From `Alg.eq_iota_psi_of_linT1` with
`ξ i j k = (∇_{b_a}φ)(b_i,b_j,b_k)`: antisymmetry from `covFormAlt` (D5,
`ContinuousAlternatingMap.map_swap`), the linearised identity from F1 with `hb.2`. -/
theorem covForm_phi_frame (P : NearlyParallelG2 M) {x : M}
    {b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)} (hb : IsG2Frame M P.o P.φ.val x b)
    (a i j k : Fin 7) :
    covForm P.φ.val x (b a) ![b i, b j, b k] = ∑ m, torsionMatrix P x b a m * psiR m i j k := by
  have := Alg.eq_iota_psi_of_linT1 (fun i j k ↦ covForm P.φ.val x (b a) ![b i, b j, b k])
    (fun i j k ↦ covForm_swap12 _ _ _ _) (fun i j k ↦ covForm_swap23 _ _ _ _)
    (fun a' c' ↦ by
      have h := covForm_linT1 P x b (b a) (b a') (b c')
      simpa [hb.2, phiR] using h) i j k
  rw [this]
  unfold torsionMatrix
  rfl

/-- **N1b (assembly).** `dφ = τ₀ψ` in a G₂ frame: the first hypothesis of
`Alg.torsion_eq_smul_id`. From D6 (`mextDeriv_eq_alt_covForm`, `n = 2`) at `![b a, b i, b j, b k]`,
`P.eqn`, H (`hodgeStar_g2Frame`) and N1a. -/
theorem alt_phi_frame (P : NearlyParallelG2 M) {x : M}
    {b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)} (hb : IsG2Frame M P.o P.φ.val x b)
    (a i j k : Fin 7) :
    (∑ m, torsionMatrix P x b a m * psiR m i j k) - (∑ m, torsionMatrix P x b i m * psiR m a j k)
      + (∑ m, torsionMatrix P x b j m * psiR m a i k)
      - (∑ m, torsionMatrix P x b k m * psiR m a i j) = P.τ₀ * psiR a i j k := by
  have h := mextDeriv_eq_alt_covForm P.φ x ![b a, b i, b j, b k]
  have hL : TauCeti.mextDeriv P.φ.val x ![b a, b i, b j, b k] = P.τ₀ * psiR a i j k := by
    rw [P.eqn]
    show P.τ₀ * TauCeti.RoughForm.hodgeStar P.o (by norm_num : 3 + 4 = 7) P.φ.val x _ = _
    rw [hodgeStar_g2Frame P.o P.φ.val x b hb]
  rw [hL] at h
  rw [h]
  have hs : ∀ f : Fin (2 + 2) → ℝ, ∑ i : Fin (2 + 2), f i = f 0 + f 1 + f 2 + f 3 :=
    fun f ↦ Fin.sum_univ_four f
  rw [hs]
  have e0 : (Fin.removeNth 0 ![b a, b i, b j, b k]) = ![b i, b j, b k] := by
    ext t; fin_cases t <;> rfl
  have e1 : (Fin.removeNth 1 ![b a, b i, b j, b k]) = ![b a, b j, b k] := by
    ext t; fin_cases t <;> rfl
  have e2 : (Fin.removeNth 2 ![b a, b i, b j, b k]) = ![b a, b i, b k] := by
    ext t; fin_cases t <;> rfl
  have e3 : (Fin.removeNth 3 ![b a, b i, b j, b k]) = ![b a, b i, b j] := by
    ext t; fin_cases t <;> rfl
  rw [e0, e1, e2, e3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one, smul_eq_mul]
  rw [covForm_phi_frame P hb, covForm_phi_frame P hb, covForm_phi_frame P hb,
    covForm_phi_frame P hb]
  norm_num
  ring

/-- In a G₂ frame, `(∇_{b_a}ψ)(b_i,b_j,b_k,b_l) = -∑_m T_{am} W_{mijkl}`: F2, N1a and the
table identity `Alg.phi_psi_contract_eq_neg_W`. -/
theorem covForm_psi_frame (P : NearlyParallelG2 M) {x : M}
    {b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)} (hb : IsG2Frame M P.o P.φ.val x b)
    (a i j k l : Fin 7) :
    covForm P.psi.val x (b a) ![b i, b j, b k, b l] = -(∑ m, torsionMatrix P x b a m * W m i j k l) := by
  rw [covForm_psi_eq_contract P x b]
  simp only [covForm_phi_frame P hb, hb.2]
  have : ∀ t : Fin 7, (∑ m, torsionMatrix P x b a m * psiR m i j t) * phiR k l t +
      phiR i j t * ∑ m, torsionMatrix P x b a m * psiR m k l t =
      ∑ m, torsionMatrix P x b a m * (psiR m i j t * phiR k l t + phiR i j t * psiR m k l t) := by
    intro t
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  simp only [phiR] at this
  simp only [this]
  rw [← Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h := phi_psi_contract_eq_neg_W m i j k l
  simp only [phiR] at h
  rw [← Finset.mul_sum, h]
  ring

/-- **N1c (assembly).** `dψ = 0` in a G₂ frame: the second hypothesis of
`Alg.torsion_eq_smul_id`. From D6 (`n = 3`) at `![b a, b i, b j, b k, b l]`,
`NearlyParallelG2.mextDeriv_psi` (here `τ₀ ≠ 0` is used), F2 in the frame `b`, N1a, `hb.2` and
`Alg.phi_psi_contract_eq_neg_W` (which turns `∑_l [ι_wψ φ + φ ι_wψ]` into `-W`). -/
theorem alt_psi_frame (P : NearlyParallelG2 M) (hτ : P.τ₀ ≠ 0) {x : M}
    {b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)} (hb : IsG2Frame M P.o P.φ.val x b)
    (a i j k l : Fin 7) :
    -(∑ m, torsionMatrix P x b a m * W m i j k l) + (∑ m, torsionMatrix P x b i m * W m a j k l)
      - (∑ m, torsionMatrix P x b j m * W m a i k l)
      + (∑ m, torsionMatrix P x b k m * W m a i j l)
      - (∑ m, torsionMatrix P x b l m * W m a i j k) = 0 := by
  have h := mextDeriv_eq_alt_covForm P.psi x ![b a, b i, b j, b k, b l]
  have hL : TauCeti.mextDeriv P.psi.val x ![b a, b i, b j, b k, b l] = 0 := by
    rw [NearlyParallelG2.mextDeriv_psi P hτ]; rfl
  rw [hL] at h
  have hs : ∀ f : Fin (3 + 2) → ℝ, ∑ i : Fin (3 + 2), f i = f 0 + f 1 + f 2 + f 3 + f 4 :=
    fun f ↦ Fin.sum_univ_five f
  rw [hs] at h
  have e0 : (Fin.removeNth 0 ![b a, b i, b j, b k, b l]) = ![b i, b j, b k, b l] := by
    ext t; fin_cases t <;> rfl
  have e1 : (Fin.removeNth 1 ![b a, b i, b j, b k, b l]) = ![b a, b j, b k, b l] := by
    ext t; fin_cases t <;> rfl
  have e2 : (Fin.removeNth 2 ![b a, b i, b j, b k, b l]) = ![b a, b i, b k, b l] := by
    ext t; fin_cases t <;> rfl
  have e3 : (Fin.removeNth 3 ![b a, b i, b j, b k, b l]) = ![b a, b i, b j, b l] := by
    ext t; fin_cases t <;> rfl
  have e4 : (Fin.removeNth 4 ![b a, b i, b j, b k, b l]) = ![b a, b i, b j, b k] := by
    ext t; fin_cases t <;> rfl
  rw [e0, e1, e2, e3, e4] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one, smul_eq_mul] at h
  rw [covForm_psi_frame P hb, covForm_psi_frame P hb, covForm_psi_frame P hb,
    covForm_psi_frame P hb, covForm_psi_frame P hb] at h
  norm_num at h
  linarith

/-- **N1d.** The torsion matrix is `(τ₀/4) Id` (from `Alg.torsion_eq_smul_id`). -/
theorem torsionMatrix_eq (P : NearlyParallelG2 M) (hτ : P.τ₀ ≠ 0) {x : M}
    {b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)} (hb : IsG2Frame M P.o P.φ.val x b)
    (a m : Fin 7) : torsionMatrix P x b a m = P.τ₀ / 4 * dl a m :=
  Alg.torsion_eq_smul_id (torsionMatrix P x b) P.τ₀ (alt_phi_frame P hb)
    (alt_psi_frame P hτ hb) a m

/-- **N1. `∇_v φ = (τ₀/4) ι_v ψ`** at every point, for all vectors.

Proof (assembly): take a G₂ frame `b` at `x` (`P.frame x`); by N1a and N1d,
`(∇_{b_a}φ)(b_i,b_j,b_k) = (τ₀/4) ψ_{aijk} = (τ₀/4) ψ(b_a,b_i,b_j,b_k)` (H); both sides are
linear in `v` and multilinear in `w`: conclude by expanding in the basis `b`
(`Basis.ext_multilinear`, `b.sum_repr`). -/
theorem covForm_phi_eq (P : NearlyParallelG2 M) (hτ : P.τ₀ ≠ 0) (x : M)
    (v : TangentSpace 𝓘(ℝ, E7) x) (w : Fin 3 → TangentSpace 𝓘(ℝ, E7) x) :
    covForm P.φ.val x v w = P.τ₀ / 4 * P.psi.val x (Fin.cons v w) := by
  obtain ⟨b, hb⟩ := P.frame x
  have hbas : ∀ a, ∀ w : Fin 3 → TangentSpace 𝓘(ℝ, E7) x,
      covForm P.φ.val x (b a) w = P.τ₀ / 4 * P.psi.val x (Fin.cons (b a) w) := by
    intro a
    let g : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ TangentSpace 𝓘(ℝ, E7) x) ℝ :=
      (P.τ₀ / 4) • ((P.psi.val x).curryLeft (b a)).toContinuousMultilinearMap
    have hg : ∀ w, g w = P.τ₀ / 4 * P.psi.val x (Fin.cons (b a) w) := by
      intro w; simp [g]
    have hmain : (covForm P.φ.val x (b a)).toMultilinearMap = g.toMultilinearMap := by
      refine Module.Basis.ext_multilinear (fun _ ↦ b.toBasis) fun idx ↦ ?_
      have e : (fun t ↦ b.toBasis (idx t)) = ![b (idx 0), b (idx 1), b (idx 2)] := by
        ext t; fin_cases t <;> simp
      rw [e]
      show covForm P.φ.val x (b a) _ = g _
      rw [hg, covForm_phi_frame P hb]
      have e2 : (Fin.cons (b a) ![b (idx 0), b (idx 1), b (idx 2)] :
          Fin 4 → TangentSpace 𝓘(ℝ, E7) x) = ![b a, b (idx 0), b (idx 1), b (idx 2)] := by
        ext t; fin_cases t <;> rfl
      rw [e2, NearlyParallelG2.psi_val, hodgeStar_g2Frame P.o P.φ.val x b hb]
      simp [torsionMatrix_eq P hτ hb, dl, Finset.sum_ite_eq]
    intro w
    rw [ContinuousMultilinearMap.toMultilinearMap_injective hmain, hg]
  have hv : v = ∑ a, ⟪b a, v⟫ • b a := (b.sum_repr' v).symm
  have hψ : P.psi.val x (Fin.cons v w) = ∑ a, ⟪b a, v⟫ * P.psi.val x (Fin.cons (b a) w) := by
    have h1 : ∀ u : TangentSpace 𝓘(ℝ, E7) x, P.psi.val x (Fin.cons u w) =
        (P.psi.val x).curryLeft u w := fun u ↦
      (ContinuousAlternatingMap.curryLeft_apply_apply (P.psi.val x) u w).symm
    rw [h1]
    conv_lhs => rw [hv]
    simp [h1]
  rw [hψ, Finset.mul_sum]
  conv_lhs => rw [hv]
  unfold covForm
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have := hbas a w
  unfold covForm at this
  rw [this]
  ring

/-- **N2. `∇_v ψ = -(τ₀/4) v♭ ∧ φ`** at every point.

Proof (assembly): F2 with a G₂ frame `b`, N1 for the two `∇φ` factors, then I6
(`phi_psi_contract_g2Frame`). -/
theorem covForm_psi_eq (P : NearlyParallelG2 M) (hτ : P.τ₀ ≠ 0) (x : M)
    (v a₁ a₂ c₁ c₂ : TangentSpace 𝓘(ℝ, E7) x) :
    covForm P.psi.val x v ![a₁, a₂, c₁, c₂] =
      -(P.τ₀ / 4) * wedgePhi P.φ.val x v ![a₁, a₂, c₁, c₂] := by
  obtain ⟨b, hb⟩ := P.frame x
  rw [covForm_psi_eq_contract P x b]
  have h := phi_psi_contract_g2Frame hb v a₁ a₂ c₁ c₂
  simp only [covForm_phi_eq P hτ x, NearlyParallelG2.psi_val] at h ⊢
  rw [neg_mul, ← mul_neg, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have e1 : (Fin.cons v ![a₁, a₂, b l] : Fin 4 → TangentSpace 𝓘(ℝ, E7) x) = ![v, a₁, a₂, b l] := by
    ext i; fin_cases i <;> rfl
  have e2 : (Fin.cons v ![c₁, c₂, b l] : Fin 4 → TangentSpace 𝓘(ℝ, E7) x) = ![v, c₁, c₂, b l] := by
    ext i; fin_cases i <;> rfl
  rw [e1, e2]
  ring

end NearlyParallel
end EinsteinSmallDiameter
