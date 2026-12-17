import EinsteinSmallDiameter.NearlyParallel.Derivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# L1: curvature

* Step 6 `derivation_curv_eq_zero`: `R(u,v) - (τ₀/4)² S_{uv}` annihilates `φ` as a derivation
  (Ricci identity on forms + N1 + N2), where `S_{uv}a = ⟨v,a⟩u - ⟨u,a⟩v`.
* Step 7 `ricci_eq`: hence `Ric = 6 (τ₀/4)² g = (3/8) τ₀² g` (via `Alg.g2_contract_of_derivation`,
  `Alg.ricci_eq_zero_of_g2` in a G₂ frame).

Lemmas: D10 `formCov_curryLeft_of_parallelAt` (differential geometry), `curvCoord_symm`
(differential geometry, easy, library symmetries), `ricci_frame` (assembly in coordinates).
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

/-- **D10. Covariant derivative of an interior product along a field parallel at `x`.** For a
smooth 4-form `ψ` and a smooth field `V` with `∇V(x) = 0`, the 3-tensor section
`y ↦ ι_{V y} ψ_y` (`curryLeft`) satisfies `(∇_u (ι_V ψ))(w) = (∇_u ψ)(V x, w)`.

Proof idea: the section is differentiable at `x` (smoothness of `toMult ψ` (D1) and of `V`,
`ContMDiff.continuousMultilinearMap_bundle_apply`-type lemma for the partial application, or
via `TauCeti.Manifold.contMDiff_continuousMultilinearMap_iff`). Evaluate with
`CovariantDerivative.continuousMultilinearMap_apply` on fields `W` parallel at `x` through `w`
(D2): both sides equal `u(ψ(V, W₀, W₁, W₂))` by D4 (`covForm_apply_of_parallelAt` with the four
parallel fields `Fin.cons V W`). -/
theorem formCov_curryLeft_of_parallelAt (ψ : TauCeti.SmoothForm 𝓘(ℝ, E7) M ℝ 4) {x : M}
    {V : Π y : M, TangentSpace 𝓘(ℝ, E7) y}
    (hV : ContMDiff 𝓘(ℝ, E7) (𝓘(ℝ, E7).prod 𝓘(ℝ, E7)) ∞
      (fun y ↦ TotalSpace.mk' E7 (E := TangentSpace 𝓘(ℝ, E7)) y (V y)))
    (hV0 : leviCivitaConnection 𝓘(ℝ, E7) M V x = 0) (u : TangentSpace 𝓘(ℝ, E7) x)
    (w : Fin 3 → TangentSpace 𝓘(ℝ, E7) x) :
    formCov M 3 (fun y ↦ (toMult ψ.val y).curryLeft (V y)) x u w =
      covForm ψ.val x u (Fin.cons (V x) w) := by
  classical
  have hA : ContMDiff 𝓘(ℝ, E7)
      (𝓘(ℝ, E7).prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E7) ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E7) ℝ)
        (E := MultFib M 3) y ((toMult ψ.val y).curryLeft (V y))) := by
    rw [TauCeti.Manifold.contMDiff_continuousMultilinearMap_iff]
    intro s hs
    have h := (contMDiff_toMult ψ).continuousMultilinearMap_bundle_apply
      (v := fun (i : Fin 4) (y : M) ↦
        (Fin.cons (V y) (fun j ↦ s j y) : Fin 4 → TangentSpace 𝓘(ℝ, E7) y) i) (b := id) (by
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa using hV
        · simpa using hs j)
    exact h
  choose W hWs hWx hW0 using fun i : Fin 3 ↦ exists_parallelAt x (w i)
  have hw : w = fun i ↦ W i x := funext fun i ↦ (hWx i).symm
  rw [hw]
  have hAd := hA.mdifferentiableAt (x := x) (by simp)
  have hWd : ∀ i, MDifferentiableAt 𝓘(ℝ, E7) (𝓘(ℝ, E7).prod 𝓘(ℝ, E7))
      (fun y ↦ TotalSpace.mk' E7 (E := TangentSpace 𝓘(ℝ, E7)) y (W i y)) x :=
    fun i ↦ (hWs i).mdifferentiableAt (by simp)
  have hL : formCov M 3 (fun y ↦ (toMult ψ.val y).curryLeft (V y)) x u (fun i ↦ W i x) =
      mvfderiv 𝓘(ℝ, E7) (fun y ↦ ψ.val y (Fin.cons (V y) (fun j ↦ W j y))) x u := by
    have := CovariantDerivative.continuousMultilinearMap_apply
      (leviCivitaConnection 𝓘(ℝ, E7) M) (CovariantDerivative.trivial (I := 𝓘(ℝ, E7)) (M := M) ℝ)
      hAd hWd u
    simp only [hW0, zero_apply] at this
    rw [Finset.sum_eq_zero fun i _ ↦ ContinuousMultilinearMap.map_coord_zero _ i (by simp),
      sub_zero] at this
    exact this
  rw [hL]
  have hY : ∀ i : Fin 4, MDifferentiableAt 𝓘(ℝ, E7) (𝓘(ℝ, E7).prod 𝓘(ℝ, E7))
      (fun y ↦ TotalSpace.mk' E7 (E := TangentSpace 𝓘(ℝ, E7)) y
        ((Fin.cons (V y) (fun j ↦ W j y) : Fin 4 → TangentSpace 𝓘(ℝ, E7) y) i)) x := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hV.mdifferentiableAt (by simp)
    · simpa using hWd j
  have hY0 : ∀ i : Fin 4, leviCivitaConnection 𝓘(ℝ, E7) M
      (fun y ↦ (Fin.cons (V y) (fun j ↦ W j y) : Fin 4 → TangentSpace 𝓘(ℝ, E7) y) i) x = 0 := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hV0
    · simpa using hW0 j
  exact (covForm_apply_of_parallelAt ψ hY hY0 u).symm

/-- Second covariant derivative of `φ` along a vector: `∇²φ(u,v)(w) = -(τ₀/4)² (u♭∧φ)(v,w)`
(from N1, N2, D10 and `covForm_smul`; `v` is extended by a field parallel at `x`). -/
theorem secondCov_phi_eq (P : NearlyParallelG2 M) (hτ : P.τ₀ ≠ 0) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E7) x) (w : Fin 3 → TangentSpace 𝓘(ℝ, E7) x) :
    (formCov M 3).secondCovariantDerivative (leviCivitaConnection 𝓘(ℝ, E7) M) (toMult P.φ.val)
        x u v w = -(P.τ₀ / 4) ^ 2 * wedgePhi P.φ.val x u (Fin.cons v w) := by
  obtain ⟨V, hV, hVx, hV0⟩ := exists_parallelAt x v
  rw [← hVx, secondCov_apply_of_parallelAt P.φ x hV hV0 u]
  have hsec : (fun y ↦ formCov M 3 (toMult P.φ.val) y (V y)) =
      fun y ↦ (toMult ((P.τ₀ / 4) • P.psi).val y).curryLeft (V y) := by
    funext y
    ext w'
    show covForm P.φ.val y (V y) w' = _
    rw [covForm_phi_eq P hτ]
    rfl
  rw [hsec, formCov_curryLeft_of_parallelAt ((P.τ₀ / 4) • P.psi) hV hV0 u w, covForm_smul]
  have hcons : (Fin.cons (V x) w : Fin 4 → TangentSpace 𝓘(ℝ, E7) x) = ![V x, w 0, w 1, w 2] := by
    ext i; fin_cases i <;> rfl
  rw [hcons, smul_apply, covForm_psi_eq P hτ x u, smul_eq_mul, ← hcons]
  ring

/-- **Step 6.** For a nearly parallel G₂-structure with `τ₀ ≠ 0`, at every point, the
skew endomorphism `R(u,v) - (τ₀/4)² S_{uv}` (`S_{uv}a = ⟨v,a⟩u - ⟨u,a⟩v`) annihilates `φ`:
`∑ᵢ φ(w with wᵢ replaced by (R(u,v) - (τ₀/4)² S_{uv}) wᵢ) = 0`.

Proof (assembly): extend `v` to `V` parallel at `x` (D2). By `secondCov_apply_of_parallelAt`,
N1 at every point (so `∇_V φ = ι_V ((τ₀/4) ψ)` as sections), D10 and `covForm_smul`, N2:
`∇²φ(u,v)(w) = -(τ₀/4)² (u♭∧φ)(v,w)`; the same with `u ↔ v`. The Ricci identity
`secondCov_sub_swap_apply` and `wedgePhi_sub_swap` give the claim after multilinearity in the
replaced slot (`ContinuousAlternatingMap.map_update_sub`, `map_update_smul`). -/
theorem derivation_curv_eq_zero (P : NearlyParallelG2 M) (hτ : P.τ₀ ≠ 0) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E7) x) (w : Fin 3 → TangentSpace 𝓘(ℝ, E7) x) :
    ∑ i : Fin 3, P.φ.val x (Function.update w i
      ((leviCivitaConnection 𝓘(ℝ, E7) M).curvatureTensor x u v (w i) -
        (P.τ₀ / 4) ^ 2 • (⟪v, w i⟫ • u - ⟪u, w i⟫ • v))) = 0 := by
  have h1 := secondCov_sub_swap_apply P.φ x u v w
  rw [secondCov_phi_eq P hτ, secondCov_phi_eq P hτ] at h1
  have h2 := wedgePhi_sub_swap P.φ.val x u v w
  have h3 : ∀ i : Fin 3, P.φ.val x (Function.update w i
      ((leviCivitaConnection 𝓘(ℝ, E7) M).curvatureTensor x u v (w i) -
        (P.τ₀ / 4) ^ 2 • (⟪v, w i⟫ • u - ⟪u, w i⟫ • v))) =
      P.φ.val x (Function.update w i ((leviCivitaConnection 𝓘(ℝ, E7) M).curvatureTensor x u v (w i)))
        - (P.τ₀ / 4) ^ 2 * P.φ.val x (Function.update w i (⟪v, w i⟫ • u - ⟪u, w i⟫ • v)) := by
    intro i
    rw [ContinuousAlternatingMap.map_update_sub, ContinuousAlternatingMap.map_update_smul]
    rfl
  simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination h1 + (P.τ₀ / 4) ^ 2 * h2

/-- Coordinates in an orthonormal basis `b` of the algebraic curvature tensor
`R' = Rm - (τ₀/4)² S`: `R' i j k l = ⟨R(b_i,b_j)b_k - (τ₀/4)² S_{b_i b_j} b_k, b_l⟩`. -/
noncomputable def curvCoord (P : NearlyParallelG2 M) {x : M}
    (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)) (i j k l : Fin 7) : ℝ :=
  ⟪(leviCivitaConnection 𝓘(ℝ, E7) M).curvatureTensor x (b i) (b j) (b k) -
      (P.τ₀ / 4) ^ 2 • (⟪b j, b k⟫ • b i - ⟪b i, b k⟫ • b j), b l⟫

/-- `curvCoord` in terms of the library's `riemannCurvatureTensor`: `Rm(b_i,b_j,b_k,b_l) -
(τ₀/4)² (δ_{jk}δ_{il} - δ_{ik}δ_{jl})`. -/
theorem curvCoord_eq (P : NearlyParallelG2 M) {x : M}
    (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)) (i j k l : Fin 7) :
    curvCoord P b i j k l =
      (leviCivitaConnection 𝓘(ℝ, E7) M).riemannCurvatureTensor x (b i) (b j) (b k) (b l) -
        (P.τ₀ / 4) ^ 2 * (⟪b j, b k⟫ * ⟪b i, b l⟫ - ⟪b i, b k⟫ * ⟪b j, b l⟫) := by
  unfold curvCoord
  rw [riemannCurvatureTensor_apply, inner_sub_left, inner_smul_left, inner_sub_left,
    inner_smul_left, inner_smul_left]
  simp only [conj_trivial]

/-- **7a.** `curvCoord` has the symmetries of an algebraic curvature tensor. From
`CovariantDerivative.curvatureTensor_antisymm`,
`CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last`,
`CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs`,
`CovariantDerivative.riemannCurvatureTensor_cyclic_eq_zero` (unfold
`riemannCurvatureTensor`), `isMetricCompatible_leviCivitaConnection`,
`torsion_leviCivitaConnection_eq_zero`; the `S` part by `inner_sub_left`, `real_inner_smul_left`,
`real_inner_comm`, `ring`. -/
theorem curvCoord_symm (P : NearlyParallelG2 M) {x : M}
    (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)) :
    (∀ i j k l, curvCoord P b j i k l = -curvCoord P b i j k l) ∧
    (∀ i j k l, curvCoord P b i j l k = -curvCoord P b i j k l) ∧
    (∀ i j k l, curvCoord P b k l i j = curvCoord P b i j k l) ∧
    (∀ i j k l, curvCoord P b i j k l + curvCoord P b j k i l + curvCoord P b k i j l = 0) := by
  have hm := isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, E7)) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) 𝓘(ℝ, E7)
  refine ⟨fun i j k l ↦ ?_, fun i j k l ↦ ?_, fun i j k l ↦ ?_, fun i j k l ↦ ?_⟩
  · simp only [curvCoord_eq]
    rw [riemannCurvatureTensor_antisymm_first _ x (b j) (b i)]
    ring
  · simp only [curvCoord_eq]
    rw [IsMetricCompatible.riemannCurvatureTensor_antisymm_last _ hm x (b i) (b j) (b l) (b k)]
    ring
  · simp only [curvCoord_eq]
    rw [IsMetricCompatible.riemannCurvatureTensor_swap_pairs _ hm ht x (b k) (b l) (b i) (b j)]
    simp only [real_inner_comm (b i) (b k), real_inner_comm (b j) (b l), real_inner_comm (b j) (b k), real_inner_comm (b i) (b l)]
    ring
  · simp only [curvCoord_eq]
    have := riemannCurvatureTensor_cyclic_eq_zero _ ht x (b i) (b j) (b k) (b l)
    simp only [real_inner_comm (b i) (b j), real_inner_comm (b i) (b k), real_inner_comm (b j) (b k)]
    linear_combination this

/-- Expansion of a 3-form in one slot in an orthonormal basis: `φ(…,X,…) = ∑ₘ ⟨b_m,X⟩ φ(…,b_m,…)`. -/
theorem phi_update_expand (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) {x : M}
    (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x))
    (w : Fin 3 → TangentSpace 𝓘(ℝ, E7) x) (t : Fin 3) (X : TangentSpace 𝓘(ℝ, E7) x) :
    φ x (Function.update w t X) = ∑ m, ⟪b m, X⟫ * φ x (Function.update w t (b m)) := by
  conv_lhs => rw [← b.sum_repr' X]
  have := (φ x).toContinuousMultilinearMap.toMultilinearMap.map_update_sum Finset.univ t
    (fun m ↦ ⟪b m, X⟫ • b m) w
  refine this.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  exact (φ x).map_update_smul w t _ _

/-- **7b.** In a G₂ frame, each `R'(b_i,b_j)` lies in `g₂`: `∑_{k,l} R'_{ijkl} φ_{klm} = 0`.
From Step 6 with `u = b_i, v = b_j, w = ![b_a, b_b, b_c]` (expanding the replaced vector in the
basis `b`: `b.sum_repr`, `hb.2`) and `Alg.g2_contract_of_derivation` with
`A m a = R' i j a m` (skew by 7a). -/
theorem curvCoord_g2 (P : NearlyParallelG2 M) (hτ : P.τ₀ ≠ 0) {x : M}
    {b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)} (hb : IsG2Frame M P.o P.φ.val x b)
    (i j m : Fin 7) : ∑ k, ∑ l, curvCoord P b i j k l * phiR k l m = 0 := by
  have hsymm := curvCoord_symm P b
  have hder : ∀ a c d : Fin 7, ∑ m, (curvCoord P b i j a m * phiR m c d +
      curvCoord P b i j c m * phiR a m d + curvCoord P b i j d m * phiR a c m) = 0 := by
    intro a c d
    have h6 := derivation_curv_eq_zero P hτ x (b i) (b j) ![b a, b c, b d]
    rw [Fin.sum_univ_three] at h6
    rw [phi_update_expand P.φ.val b _ 0, phi_update_expand P.φ.val b _ 1,
      phi_update_expand P.φ.val b _ 2] at h6
    have e0 : ∀ n, Function.update ![b a, b c, b d] 0 (b n) = ![b n, b c, b d] := by
      intro n; ext s; fin_cases s <;> simp
    have e1 : ∀ n, Function.update ![b a, b c, b d] 1 (b n) = ![b a, b n, b d] := by
      intro n; ext s; fin_cases s <;> simp
    have e2 : ∀ n, Function.update ![b a, b c, b d] 2 (b n) = ![b a, b c, b n] := by
      intro n; ext s; fin_cases s <;> simp
    have hX : ∀ (p : Fin 7) n, ⟪b n, (leviCivitaConnection 𝓘(ℝ, E7) M).curvatureTensor x (b i) (b j) (b p) -
        (P.τ₀ / 4) ^ 2 • (⟪b j, b p⟫ • b i - ⟪b i, b p⟫ • b j)⟫ = curvCoord P b i j p n := by
      intro p n; unfold curvCoord; rw [real_inner_comm]
    simp only [e0, e1, e2, hb.2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hX] at h6
    rw [← h6, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rfl
  have := Alg.g2_contract_of_derivation (fun p q ↦ curvCoord P b i j q p)
    (fun p q ↦ hsymm.2.1 i j q p) hder m
  have h2 : ∑ k, ∑ l, curvCoord P b i j l k * phiR k l m =
      -∑ k, ∑ l, curvCoord P b i j k l * phiR k l m := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hsymm.2.1 i j k l]; ring
  rw [h2, neg_eq_zero] at this
  exact this

/-- **7c.** Ricci in a G₂ frame: `Ric(b_j, b_p) = 6 (τ₀/4)² δ_{jp}`. From
`CovariantDerivative.ricciTensor_eq_sum_inner` with the basis `b`, the splitting
`R = R' + (τ₀/4)² S` (`curvCoord`), `Alg.ricci_eq_zero_of_g2` (7a, 7b) for `R'`, and
`∑ᵢ ⟨b_i, S_{b_i b_j} b_p⟩ = 7δ_{jp} - δ_{jp}` (orthonormality). -/
theorem ricci_frame (P : NearlyParallelG2 M) (hτ : P.τ₀ ≠ 0) {x : M}
    {b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)} (hb : IsG2Frame M P.o P.φ.val x b)
    (j p : Fin 7) :
    (leviCivitaConnection 𝓘(ℝ, E7) M).ricciTensor x (b j) (b p) =
      6 * (P.τ₀ / 4) ^ 2 * ⟪b j, b p⟫ := by
  have hsymm := curvCoord_symm P b
  have hflat : ∑ i, curvCoord P b i j p i = 0 :=
    Alg.ricci_eq_zero_of_g2 (curvCoord P b) hsymm.1 (fun i j k l ↦ hsymm.2.1 i j k l)
      (fun i j k l ↦ hsymm.2.2.1 i j k l) (fun i j k l ↦ hsymm.2.2.2 i j k l)
      (fun i j m ↦ curvCoord_g2 P hτ hb i j m) j p
  rw [(leviCivitaConnection 𝓘(ℝ, E7) M).ricciTensor_eq_sum_inner x b (b j) (b p)]
  have hterm : ∀ i, ⟪b i, (leviCivitaConnection 𝓘(ℝ, E7) M).curvatureTensor x (b i) (b j) (b p)⟫ =
      curvCoord P b i j p i + (P.τ₀ / 4) ^ 2 * (⟪b j, b p⟫ * ⟪b i, b i⟫ - ⟪b i, b p⟫ * ⟪b j, b i⟫) := by
    intro i
    rw [curvCoord_eq, real_inner_comm, ← riemannCurvatureTensor_apply]
    ring
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_add_distrib, hflat, zero_add,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ i, ⟪b i, b i⟫ = 7 := by simp
  have h2 : ∑ i, ⟪b i, b p⟫ * ⟪b j, b i⟫ = ⟪b j, b p⟫ := by
    simp [b.inner_eq_ite, Finset.sum_ite_eq]
  rw [h1, h2]; ring

/-- **Step 7: `Ric = (3/8) τ₀² g`** at every point (`τ₀ ≠ 0`). Both sides are bilinear; they
agree on the G₂ frame `b` by 7c, hence everywhere (`b.toBasis.ext` twice). -/
theorem ricci_eq (P : NearlyParallelG2 M) (hτ : P.τ₀ ≠ 0) (x : M) :
    (leviCivitaConnection 𝓘(ℝ, E7) M).ricciTensor x =
      ((3 / 8) * P.τ₀ ^ 2) • innerₗ (TangentSpace 𝓘(ℝ, E7) x) := by
  obtain ⟨b, hb⟩ := P.frame x
  refine b.toBasis.ext fun j ↦ b.toBasis.ext fun p ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul]
  rw [ricci_frame P hτ hb j p]
  ring

end NearlyParallel
end EinsteinSmallDiameter
