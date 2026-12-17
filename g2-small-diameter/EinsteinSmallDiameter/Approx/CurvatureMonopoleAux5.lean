import EinsteinSmallDiameter.Approx.CurvatureClosedAux5
import EinsteinSmallDiameter.Construction.PrequantumAnalytic

/-!
# `curvF_monopoleClause`: the solid-angle form `X^*Ω` is closed

`monoForm X = Σ_k (X_k/|X|³) dX_{k+1} ∧ dX_{k+2}` (the pull-back of `Ω = ⟨x, dx × dx⟩/|x|³` by `X = (X₀, X₁, X₂)`)
is closed where `X ≠ 0` (`extDeriv_monoForm`), and `monoVal` of `PrequantumAnalytic` is its value (`monoVal_eq_monoForm`).
Proof: Leibniz rule `D4.extDeriv_wedge2_apply` on a triple, symmetry of second derivatives, `∂_k(X_k/|X|³)` summed.
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CM
open Construction Nil Curv.CS Curv.CD Construction.PrequantumCert

/-- `|X|²` of the coordinate functions. -/
noncomputable def S3 (X : Fin 3 → E6 → ℝ) (z : E6) : ℝ := X 0 z ^ 2 + X 1 z ^ 2 + X 2 z ^ 2

/-- `X_k/|X|³`. -/
noncomputable def gk (X : Fin 3 → E6 → ℝ) (k : Fin 3) (z : E6) : ℝ := (Real.sqrt (S3 X z) ^ 3)⁻¹ * X k z

/-- derivative of `|X|²`. -/
lemma hasFDerivAt_S3 (X : Fin 3 → E6 → ℝ) (hX : ∀ i, ContDiff ℝ ∞ (X i)) (w : E6) :
    HasFDerivAt (S3 X) (((2 : ℝ) * X 0 w) • fderiv ℝ (X 0) w + ((2 : ℝ) * X 1 w) • fderiv ℝ (X 1) w +
      ((2 : ℝ) * X 2 w) • fderiv ℝ (X 2) w) w := by
  have hd : ∀ i, HasFDerivAt (X i) (fderiv ℝ (X i) w) w :=
    fun i => (((hX i).differentiable (by simp)) w).hasFDerivAt
  have h0 := ((hd 0).pow 2)
  have h1 := ((hd 1).pow 2)
  have h2 := ((hd 2).pow 2)
  have := (h0.add h1).add h2
  refine HasFDerivAt.congr_fderiv this ?_
  ext x
  simp

/-- derivative of `X_k/|X|³`. -/
lemma fderiv_gk (X : Fin 3 → E6 → ℝ) (hX : ∀ i, ContDiff ℝ ∞ (X i)) (w : E6) (hS : S3 X w ≠ 0) (k : Fin 3) :
    fderiv ℝ (gk X k) w = ((Real.sqrt (S3 X w) ^ 3)⁻¹) • fderiv ℝ (X k) w -
      ((3 * (Real.sqrt (S3 X w) ^ 5)⁻¹ * X k w)) • (X 0 w • fderiv ℝ (X 0) w + X 1 w • fderiv ℝ (X 1) w + X 2 w • fderiv ℝ (X 2) w) := by
  have hd : ∀ i, HasFDerivAt (X i) (fderiv ℝ (X i) w) w :=
    fun i => (((hX i).differentiable (by simp)) w).hasFDerivAt
  have hs := (hasFDerivAt_S3 X hX w).sqrt hS
  have hr0 : Real.sqrt (S3 X w) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (by unfold S3; positivity) (Ne.symm hS))).ne'
  have hi := (hasDerivAt_inv hr0).comp_hasFDerivAt w hs
  have h3 := hi.pow 3
  have h4 := ((h3).mul (hd k))
  have e : gk X k = (fun x => ((fun y => y⁻¹) ∘ fun y => √(S3 X y)) x ^ 3) * X k := by
    funext y; simp [gk, inv_pow]
  rw [e]
  refine (h4.congr_fderiv ?_).fderiv
  ext x
  simp
  field_simp
  ring


lemma contDiffAt_gk (X : Fin 3 → E6 → ℝ) (hX : ∀ i, ContDiff ℝ ∞ (X i)) (w : E6) (hS : S3 X w ≠ 0) (k : Fin 3) :
    ContDiffAt ℝ ∞ (gk X k) w := by
  have hs : ContDiffAt ℝ ∞ (S3 X) w := by
    unfold S3
    exact (((hX 0).pow 2).add ((hX 1).pow 2)).add ((hX 2).pow 2) |>.contDiffAt
  have hr0 : Real.sqrt (S3 X w) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (by unfold S3; positivity) (Ne.symm hS))).ne'
  have h1 := (hs.sqrt hS).pow 3
  have h2 := h1.inv (pow_ne_zero 3 hr0)
  exact h2.mul (hX k).contDiffAt

/-- The pull-back of the solid-angle form by `X`: `Σ_k (X_k/|X|³) dX_{k+1} ∧ dX_{k+2}`. -/
noncomputable def monoForm (X : Fin 3 → E6 → ℝ) (z : E6) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  gk X 0 z • wedge2 (fderiv ℝ (X 1) z) (fderiv ℝ (X 2) z) + gk X 1 z • wedge2 (fderiv ℝ (X 2) z) (fderiv ℝ (X 0) z) +
    gk X 2 z • wedge2 (fderiv ℝ (X 0) z) (fderiv ℝ (X 1) z)

lemma sd_symm (f : E6 → ℝ) (hf : ContDiff ℝ ∞ f) (w x y : E6) :
    fderiv ℝ (fun z => fderiv ℝ f z y) w x = fderiv ℝ (fun z => fderiv ℝ f z x) w y := by
  have hsym := (hf.contDiffAt (x := w)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd : DifferentiableAt ℝ (fderiv ℝ f) w :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) w
  have e1 : ∀ x' y' : E6, fderiv ℝ (fun z => fderiv ℝ f z y') w x' = fderiv ℝ (fderiv ℝ f) w x' y' := by
    intro x' y'
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e1, e1]; exact hsym x y

lemma extDeriv_term (X : Fin 3 → E6 → ℝ) (hX : ∀ i, ContDiff ℝ ∞ (X i)) (w : E6) (hS : S3 X w ≠ 0)
    (k a b : Fin 3) (u v t : E6) :
    extDeriv (fun z => gk X k z • wedge2 (fderiv ℝ (X a) z) (fderiv ℝ (X b) z)) w ![u, v, t] =
      ((fderiv ℝ (X a) w v * fderiv ℝ (gk X k) w u - fderiv ℝ (X a) w u * fderiv ℝ (gk X k) w v) * fderiv ℝ (X b) w t
        - (fderiv ℝ (X a) w t * fderiv ℝ (gk X k) w u - fderiv ℝ (X a) w u * fderiv ℝ (gk X k) w t) * fderiv ℝ (X b) w v
        + (fderiv ℝ (X a) w t * fderiv ℝ (gk X k) w v - fderiv ℝ (X a) w v * fderiv ℝ (gk X k) w t) * fderiv ℝ (X b) w u) := by
  have hg : DifferentiableAt ℝ (gk X k) w := (contDiffAt_gk X hX w hS k).differentiableAt (by simp)
  have hdX : ∀ i, DifferentiableAt ℝ (fun z => fderiv ℝ (X i) z) w := fun i =>
    ((hX i).fderiv_right (m := ∞) (by simp)).differentiable (by simp) w
  have hA : DifferentiableAt ℝ (fun z => gk X k z • fderiv ℝ (X a) z) w := hg.smul (hdX a)
  have e : (fun z => gk X k z • wedge2 (fderiv ℝ (X a) z) (fderiv ℝ (X b) z)) =
      fun z => wedge2 (gk X k z • fderiv ℝ (X a) z) (fderiv ℝ (X b) z) := by
    funext z; rw [wedge2_smul_left]
  rw [e, D4.extDeriv_wedge2_apply _ _ w u v t hA (hdX b)]
  have hc : ∀ (i : Fin 3) (y : E6), DifferentiableAt ℝ (fun z => fderiv ℝ (X i) z y) w := fun i y =>
    (hdX i).clm_apply (differentiableAt_const _)
  have fa : ∀ (y x : E6), fderiv ℝ (fun z => (gk X k z • fderiv ℝ (X a) z) y) w x =
      gk X k w * fderiv ℝ (fun z => fderiv ℝ (X a) z y) w x + fderiv ℝ (X a) w y * fderiv ℝ (gk X k) w x := by
    intro y x
    have : (fun z => (gk X k z • fderiv ℝ (X a) z) y) = fun z => gk X k z * fderiv ℝ (X a) z y := by
      funext z; simp
    rw [this, fderiv_fun_mul hg (hc a y)]
    simp
  have fb : ∀ (y x : E6), fderiv ℝ (fun z => fderiv ℝ (X b) z y) w x = fderiv ℝ (fun z => fderiv ℝ (X b) z y) w x := fun _ _ => rfl
  simp only [fa, sd_symm (X a) (hX a) w, sd_symm (X b) (hX b) w]
  ring


lemma extDeriv_monoForm (X : Fin 3 → E6 → ℝ) (hX : ∀ i, ContDiff ℝ ∞ (X i)) (w : E6) (hS : S3 X w ≠ 0) :
    extDeriv (monoForm X) w = 0 := by
  have hdc : ∀ k a b : Fin 3, ContDiffAt ℝ ∞ (fun z => gk X k z • wedge2 (fderiv ℝ (X a) z) (fderiv ℝ (X b) z)) w := by
    intro k a b
    have hd : ∀ i, ContDiffAt ℝ ∞ (fun z => fderiv ℝ (X i) z) w := fun i =>
      ((hX i).fderiv_right (m := ∞) (by simp)).contDiffAt
    exact (contDiffAt_gk X hX w hS k).smul (contDiffAt_wedge2 (hd a) (hd b))
  have hdd := fun k a b => (hdc k a b).differentiableAt (by simp)
  have e : extDeriv (monoForm X) w =
      extDeriv (fun z => gk X 0 z • wedge2 (fderiv ℝ (X 1) z) (fderiv ℝ (X 2) z)) w +
      extDeriv (fun z => gk X 1 z • wedge2 (fderiv ℝ (X 2) z) (fderiv ℝ (X 0) z)) w +
      extDeriv (fun z => gk X 2 z • wedge2 (fderiv ℝ (X 0) z) (fderiv ℝ (X 1) z)) w := by
    unfold monoForm
    rw [extDeriv_fun_add ((hdd 0 1 2).fun_add (hdd 1 2 0)) (hdd 2 0 1), extDeriv_fun_add (hdd 0 1 2) (hdd 1 2 0)]
  rw [e]
  apply ContinuousAlternatingMap.ext
  intro x
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hx]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  rw [extDeriv_term X hX w hS 0 1 2, extDeriv_term X hX w hS 1 2 0, extDeriv_term X hX w hS 2 0 1]
  simp only [fderiv_gk X hX w hS, sub_apply, smul_apply, add_apply, smul_eq_mul]
  have hr0 : Real.sqrt (S3 X w) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (by unfold S3; positivity) (Ne.symm hS))).ne'
  have hr2 : Real.sqrt (S3 X w) ^ 2 = X 0 w ^ 2 + X 1 w ^ 2 + X 2 w ^ 2 := Real.sq_sqrt (by unfold S3; positivity)
  generalize Real.sqrt (S3 X w) = r at hr0 hr2 ⊢
  have h3 : (r ^ 3)⁻¹ = r ^ 2 * (r ^ 5)⁻¹ := by field_simp
  rw [h3]
  generalize (r ^ 5)⁻¹ = ρ
  set x0 := X 0 w
  set x1 := X 1 w
  set x2 := X 2 w
  set u := x 0
  set v := x 1
  set t := x 2
  set a0 := fderiv ℝ (X 0) w u
  set a1 := fderiv ℝ (X 1) w u
  set a2 := fderiv ℝ (X 2) w u
  set b0 := fderiv ℝ (X 0) w v
  set b1 := fderiv ℝ (X 1) w v
  set b2 := fderiv ℝ (X 2) w v
  set c0 := fderiv ℝ (X 0) w t
  set c1 := fderiv ℝ (X 1) w t
  set c2 := fderiv ℝ (X 2) w t
  linear_combination (3 * ρ * (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0))) * hr2


lemma monoVal_eq_monoForm (Xp : H → (Fin 3 → ℝ)) (hX : ∀ i, ContDiff ℝ ∞ (fun w : E6 => Xp (toE6.symm w) i))
    (w u v : E6) :
    monoVal Xp (toE6.symm w) u v = monoForm (fun i w => Xp (toE6.symm w) i) w ![u, v] := by
  have hd : ∀ x : E6, ∀ i : Fin 3, fderiv ℝ (Xp ∘ toE6.symm) w x i =
      fderiv ℝ (fun w' => Xp (toE6.symm w') i) w x := by
    intro x i
    exact congrArg (fun L => L x i) (fderiv_pi (fun i => ((hX i).differentiable (by simp)) w))
  have hS : (Xp (toE6.symm w) ⬝ᵥ Xp (toE6.symm w)) = S3 (fun i w => Xp (toE6.symm w) i) w := by
    simp [dotProduct, Fin.sum_univ_three, S3, sq]
  unfold monoVal monoForm
  simp only [Equiv.apply_symm_apply, hS]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, wedge2_apply, smul_eq_mul, hd,
    gk, dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [div_eq_inv_mul]
  simp only [S3]
  ring

end CM
end Curv
end Approx
end EinsteinSmallDiameter
