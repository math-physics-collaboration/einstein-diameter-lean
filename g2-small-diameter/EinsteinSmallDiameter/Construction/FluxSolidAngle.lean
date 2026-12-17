import EinsteinSmallDiameter.Construction.FluxStokes
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Flux node, part 2: point monopoles in a tetrahedron

In the parameter space `R3` of a tetrahedron, a 2-form `w` that is smooth on an
open set `O` covering the closed simplex up to finitely many interior points `z_j`, near each of which
`w = β − 2 g_s Y^*Ω` (`Monopole3`: `β` smooth, `Y` a local diffeomorphism with `Y(z_j) = 0`, `Ω` the solid-angle
form), satisfies (`bdry3_eq`)
`bdry3 w = ∫_{stdTet} dw(e₀,e₁,e₂) − 8π g_s Σ_j ε_j`,   `ε_j = sign det DY(z_j)`.
No excision: near `z_j` the singular term is replaced by `−2g_s Y^*(χ(|x|)Ω)` with a radial cut-off `χ` (zero near
`0`, one outside a small ball), which changes `dw` by `−2g_s ψ(Y)·det DY`, `ψ = χ'(|x|)/|x|²`, an integrable
function of integral `−8π g_s ε_j` (`remove_hit`); induction on the list of points (`bdry3_eq`).
Constants and signs: `d(χΩ) = χ'(|x|)/|x|² vol`, the radial
integral `4π`, and the resulting flux `−8π g_s sign`.

Norms: `R3 = Fin 3 → ℝ` carries the sup norm; the Euclidean length is `euc3 x = √(x ⬝ᵥ x)`.
-/

open scoped ContDiff
open MeasureTheory Metric

namespace EinsteinSmallDiameter.Construction.PrequantumCert.Flux

/-- The Euclidean length `√(x ⬝ᵥ x)` on `R3` (the norm of `R3` is the sup norm). -/
noncomputable def euc3 (x : R3) : ℝ := Real.sqrt (x ⬝ᵥ x)

/-- The volume form of `R3`: `vol3 (v₀, v₁, v₂) = det` of the matrix with rows `v₀, v₁, v₂`. -/
noncomputable def vol3 : R3 [⋀^Fin 3]→L[ℝ] ℝ :=
  { Matrix.detRowAlternating with
    cont := by
      show Continuous fun v : Fin 3 → R3 => Matrix.det (Matrix.of v)
      exact continuous_id.matrix_det }

/-- `χ(|x|)·Ω` at `x`, where `Ω(x)(u, v) = det(x, u, v)/|x|³ = x ⬝ (u × v)/|x|³` is the solid-angle form
(`∫_{S²} Ω = 4π`); with `χ = 1` this is `Ω` itself, the form of `monoVal`. -/
noncomputable def solidForm (χ : ℝ → ℝ) (x : R3) : R3 [⋀^Fin 2]→L[ℝ] ℝ :=
  (χ (euc3 x) / euc3 x ^ 3) • vol3.curryLeft x

/-- The pull-back `Y^*θ` of a 2-form `θ` by a map `Y : R3 → R3`. -/
noncomputable def pullForm (Y : R3 → R3) (θ : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ) (z : R3) : R3 [⋀^Fin 2]→L[ℝ] ℝ :=
  (θ (Y z)).compContinuousLinearMap (fderiv ℝ Y z)

/-- **A point monopole of charge `ε` (`= ±1`) at `z0`** for the 2-form `w`, which is smooth on `O`: on a punctured
ball around `z0` (contained in `O`), `w = β − 2 g_s Y^*Ω` with `β` smooth, `Y` smooth, `Y(z) = 0 ↔ z = z0`, and
`ε · det DY(z0) > 0` (so `DY(z0)` is invertible and `ε` is its sign). This is what `MonopoleChart` gives after
pulling back by the affine parametrisation of a tetrahedron (`FluxCone.pullF_monopole`). Closedness of `β` is not
needed. -/
def Monopole3 (gs : ℝ) (w : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ) (O : Set R3) (z0 : R3) (ε : ℤ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ ∃ ρ > 0, ∃ (β : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ) (Y : R3 → R3),
    ContDiffOn ℝ ∞ β (ball z0 ρ) ∧ ContDiffOn ℝ ∞ Y (ball z0 ρ) ∧ Y z0 = 0 ∧
    (∀ z ∈ ball z0 ρ, z ≠ z0 → z ∈ O ∧ Y z ≠ 0) ∧
    0 < (ε : ℝ) * (fderiv ℝ Y z0).det ∧
    ∀ z ∈ ball z0 ρ, z ≠ z0 → ∀ u v : R3,
      w z ![u, v] = β z ![u, v] -
        2 * gs * (Y z ⬝ᵥ crossProduct (fderiv ℝ Y z u) (fderiv ℝ Y z v)) / euc3 (Y z) ^ 3

/-! ### Lemmas on the solid-angle form -/

/-- **Ω0.** Smooth radial cut-offs exist: `χ = 0` on `(−∞, r₁]`, `χ = 1` on `[r₂, ∞)`.
Proof plan: `χ t = Real.smoothTransition ((t − r₁)/(r₂ − r₁))` (`Real.smoothTransition.contDiff`,
`zero_of_nonpos`, `one_of_one_le`). -/
theorem exists_cutoff {r₁ r₂ : ℝ} (h : r₁ < r₂) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t ≤ r₁, χ t = 0) ∧ ∀ t, r₂ ≤ t → χ t = 1 := by
  refine ⟨fun t => Real.smoothTransition ((t - r₁) / (r₂ - r₁)), ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)
  · intro t ht
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · intro t ht
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by linarith)]; linarith

/-- **Ω3.** The value of `solidForm`: `χ(|x|)·(x ⬝ (u × v))/|x|³`. Proof plan: `vol3.curryLeft x ![u,v]
= det ![x, u, v]` (`ContinuousAlternatingMap.curryLeft_apply`, `Matrix.detRowAlternating`, `Fin.cons`), then
`triple_product_eq_det`. -/
theorem solidForm_apply (χ : ℝ → ℝ) (x u v : R3) :
    solidForm χ x ![u, v] = χ (euc3 x) * (x ⬝ᵥ crossProduct u v) / euc3 x ^ 3 := by
  have : vol3.curryLeft x ![u, v] = x ⬝ᵥ crossProduct u v := by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
    show Matrix.det (Matrix.of (Fin.cons x ![u, v])) = _
    have e : (Matrix.of (Fin.cons x ![u, v]) : Matrix (Fin 3) (Fin 3) ℝ) = ![x, u, v] := by
      ext i j; fin_cases i <;> rfl
    rw [e, ← triple_product_eq_det]
  show (χ (euc3 x) / euc3 x ^ 3) * (vol3.curryLeft x ![u, v]) = _
  rw [this]; ring

/-! Helpers for smoothness of `euc3`. -/

theorem fsa_dot_self_eq (x : R3) : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [dotProduct, Fin.sum_univ_three, sq]

theorem fsa_contDiff_dot : ContDiff ℝ ∞ (fun x : R3 => x ⬝ᵥ x) := by
  simp only [dotProduct]
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i)

theorem fsa_dot_pos {x : R3} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have h0 : 0 ≤ x ⬝ᵥ x := by rw [fsa_dot_self_eq]; positivity
  rcases h0.lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.1 h.symm) hx

theorem fsa_euc3_pos {x : R3} (hx : x ≠ 0) : 0 < euc3 x := Real.sqrt_pos.2 (fsa_dot_pos hx)

theorem fsa_euc3_zero : euc3 0 = 0 := by simp [euc3]

theorem fsa_contDiffAt_euc3 {x : R3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ euc3 x :=
  (fsa_contDiff_dot.contDiffAt).sqrt (fsa_dot_pos hx).ne'

theorem fsa_continuous_euc3 : Continuous euc3 :=
  Real.continuous_sqrt.comp fsa_contDiff_dot.continuous

/-- **Ω1.** Off the origin, `solidForm χ` is smooth for smooth `χ` (`euc3` is smooth on `x ≠ 0`:
`Real.contDiffAt_sqrt`/`ContDiffAt.sqrt` with `x ⬝ᵥ x > 0`; `curryLeft` is a continuous linear map of `x`). -/
theorem contDiffAt_solidForm {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {x : R3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (solidForm χ) x := by
  have he := fsa_contDiffAt_euc3 hx
  have h1 : ContDiffAt ℝ ∞ (fun y => χ (euc3 y) / euc3 y ^ 3) x :=
    (hχ.contDiffAt.comp x he).div (he.pow 3) (pow_ne_zero 3 (fsa_euc3_pos hx).ne')
  have h2 : ContDiffAt ℝ ∞ (fun y : R3 => vol3.curryLeft y) x :=
    (ContinuousAlternatingMap.curryLeft vol3).contDiff.contDiffAt
  exact h1.smul h2

/-- **Ω1'.** If `χ` vanishes on `(−∞, r₁]`, `r₁ > 0`, then `solidForm χ` is smooth everywhere
(it vanishes on the ball `euc3 x < r₁`; use `contDiffAt_solidForm` elsewhere and
`ContDiffAt.congr_of_eventuallyEq` with the zero form near `0`). -/
theorem contDiff_solidForm {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (h0 : ∀ t ≤ r₁, χ t = 0) : ContDiff ℝ ∞ (solidForm χ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ≠ 0
  · exact contDiffAt_solidForm hχ hx
  · simp only [not_not] at hx
    subst hx
    have : solidForm χ =ᶠ[nhds (0 : R3)] fun _ => 0 := by
      have hn : ∀ᶠ y in nhds (0 : R3), euc3 y < r₁ :=
        (fsa_continuous_euc3.tendsto 0).eventually (gt_mem_nhds (by rw [fsa_euc3_zero]; exact hr₁))
      filter_upwards [hn] with y hy
      simp [solidForm, h0 _ hy.le]
    exact (contDiffAt_const).congr_of_eventuallyEq this

/-! Helpers for the exterior derivative of `solidForm`. -/

theorem fsa_euc3_sq (x : R3) : euc3 x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [euc3, Real.sq_sqrt (by rw [fsa_dot_self_eq]; positivity), fsa_dot_self_eq]

theorem fsa_vol3_vE : vol3 vE = 1 := by
  show Matrix.det (Matrix.of vE) = 1
  have : (Matrix.of vE : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [vE, eR, Matrix.one_apply]
  rw [this, Matrix.det_one]

theorem fsa_alt3_ext (A B : R3 [⋀^Fin 3]→L[ℝ] ℝ) (h : A vE = B vE) : A = B := by
  have hb : (⇑(Pi.basisFun ℝ (Fin 3)) : Fin 3 → R3) = vE := by
    funext i; fin_cases i <;> ext j <;> simp [vE, eR, Pi.single_apply]
  have hA := AlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin 3)) A.toAlternatingMap
  have hB := AlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin 3)) B.toAlternatingMap
  ext v
  have a1 := congrArg (fun f => f v) hA
  have b1 := congrArg (fun f => f v) hB
  simp only [AlternatingMap.smul_apply] at a1 b1
  have h' : A.toAlternatingMap (⇑(Pi.basisFun ℝ (Fin 3))) = B.toAlternatingMap (⇑(Pi.basisFun ℝ (Fin 3))) := by
    rw [hb]; exact h
  show A.toAlternatingMap v = B.toAlternatingMap v
  rw [a1, b1, h']

theorem fsa_hasFDerivAt_euc3 {x : R3} (hx : x ≠ 0) :
    ∃ L : R3 →L[ℝ] ℝ, HasFDerivAt euc3 L x ∧ ∀ i, L (eR i) = x i / euc3 x := by
  have p : ∀ j : Fin 3, HasFDerivAt (fun y : R3 => y j) (ContinuousLinearMap.proj j : R3 →L[ℝ] ℝ) x :=
    fun j => hasFDerivAt_apply j x
  have hq := (((p 0).mul (p 0)).add ((p 1).mul (p 1))).add ((p 2).mul (p 2))
  have e : euc3 = fun y : R3 => Real.sqrt (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) := by
    funext y; simp [euc3, dotProduct, Fin.sum_univ_three]
  have hpos := fsa_euc3_pos hx
  have h2 := fsa_euc3_sq x
  have hne : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 ≠ 0 := by
    intro h; nlinarith [sq_pos_of_pos hpos]
  refine ⟨(1 / (2 * Real.sqrt (x 0 * x 0 + x 1 * x 1 + x 2 * x 2))) •
    (x 0 • ContinuousLinearMap.proj 0 + x 0 • ContinuousLinearMap.proj 0 +
        (x 1 • ContinuousLinearMap.proj 1 + x 1 • ContinuousLinearMap.proj 1) +
      (x 2 • ContinuousLinearMap.proj 2 + x 2 • ContinuousLinearMap.proj 2) : R3 →L[ℝ] ℝ),
    by rw [e]; exact hq.sqrt hne, fun i => ?_⟩
  have hr : Real.sqrt (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) = euc3 x := by rw [e]
  rw [hr]
  fin_cases i <;> simp [eR, Pi.single_apply] <;> field_simp <;> ring

theorem fsa_G_deriv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {x : R3} (hx : x ≠ 0) (i : Fin 3) :
    ∃ L : R3 →L[ℝ] ℝ, HasFDerivAt (fun y : R3 => χ (euc3 y) / euc3 y ^ 3 * y i) L x ∧
      L (eR i) = (deriv χ (euc3 x) * euc3 x ^ 3 - χ (euc3 x) * (3 * euc3 x ^ 2)) / (euc3 x ^ 3) ^ 2 *
        (x i / euc3 x) * x i + χ (euc3 x) / euc3 x ^ 3 := by
  obtain ⟨L, hL, hLi⟩ := fsa_hasFDerivAt_euc3 hx
  have hr := (fsa_euc3_pos hx).ne'
  have h1 : HasDerivAt χ (deriv χ (euc3 x)) (euc3 x) :=
    ((hχ.differentiable (by simp)).differentiableAt (x := euc3 x)).hasDerivAt
  have h2 : HasDerivAt (fun r : ℝ => r ^ 3) (3 * euc3 x ^ 2) (euc3 x) := by
    simpa using hasDerivAt_pow 3 (euc3 x)
  have hF := h1.div h2 (pow_ne_zero 3 hr)
  have hc := hF.comp_hasFDerivAt x hL
  have hp : HasFDerivAt (fun y : R3 => y i) (ContinuousLinearMap.proj i : R3 →L[ℝ] ℝ) x := hasFDerivAt_apply i x
  have h3 := hc.mul hp
  refine ⟨_, h3, ?_⟩
  simp [hLi, show eR i i = 1 by simp [eR]]
  ring

theorem fsa_alg (a c r p q s : ℝ) (hr : r ≠ 0) (h : r ^ 2 = p ^ 2 + q ^ 2 + s ^ 2) :
    (a * r ^ 3 - c * (3 * r ^ 2)) / (r ^ 3) ^ 2 * (p / r) * p + c / r ^ 3 +
    ((a * r ^ 3 - c * (3 * r ^ 2)) / (r ^ 3) ^ 2 * (q / r) * q + c / r ^ 3) +
    ((a * r ^ 3 - c * (3 * r ^ 2)) / (r ^ 3) ^ 2 * (s / r) * s + c / r ^ 3) = a / r ^ 2 := by
  have e : (a * r ^ 3 - c * (3 * r ^ 2)) / (r ^ 3) ^ 2 * (p / r) * p + c / r ^ 3 +
    ((a * r ^ 3 - c * (3 * r ^ 2)) / (r ^ 3) ^ 2 * (q / r) * q + c / r ^ 3) +
    ((a * r ^ 3 - c * (3 * r ^ 2)) / (r ^ 3) ^ 2 * (s / r) * s + c / r ^ 3) =
    (a * r ^ 3 - c * (3 * r ^ 2)) / (r ^ 3) ^ 2 / r * (p ^ 2 + q ^ 2 + s ^ 2) + 3 * (c / r ^ 3) := by ring
  rw [e, ← h]
  field_simp
  ring

/-- **Lemma Ω2 (computation).** `d(χ(|x|)Ω) = χ'(|x|)/|x|² · vol` (Mathlib's `extDeriv`), at every
`x ≠ 0`, and also at `x = 0` when `χ` vanishes near `0` (both sides are `0` there: `deriv χ 0 / 0 = 0`).
In particular (`χ = 1`) `dΩ = 0` off the origin.

Proof plan: `solidForm χ x = h(x) • vol3.curryLeft x` with `h = χ(|x|)/|x|³`; `extDeriv_apply`, product rule;
`Σᵢ (−1)ⁱ (Dh(x)vᵢ)·det(x, v̂ᵢ) = Dh(x)x · det(v)` (Laplace expansion, `Matrix.det_succ_row_zero`) and
`Σᵢ (−1)ⁱ det(vᵢ, v̂ᵢ) = 3 det(v)`; `Dh(x)x = |x| h'(|x|) = χ'(|x|)/|x|² − 3h(x)`. -/
theorem extDeriv_solidForm {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {x : R3}
    (hx : x ≠ 0 ∨ ∃ r₁ > 0, ∀ t ≤ r₁, χ t = 0) :
    extDeriv (solidForm χ) x = (deriv χ (euc3 x) / euc3 x ^ 2) • vol3 := by
  rcases em (x = 0) with hx0 | hx0
  · subst hx0
    have hx' : ∃ r₁ > 0, ∀ t ≤ r₁, χ t = 0 := hx.resolve_left (by simp)
    obtain ⟨r₁, hr₁, h0⟩ := hx'
    have : solidForm χ =ᶠ[nhds (0 : R3)] fun _ => 0 := by
      have hn : ∀ᶠ y in nhds (0 : R3), euc3 y < r₁ :=
        (fsa_continuous_euc3.tendsto 0).eventually (gt_mem_nhds (by rw [fsa_euc3_zero]; exact hr₁))
      filter_upwards [hn] with y hy
      simp [solidForm, h0 _ hy.le]
    rw [this.extDeriv_eq, fsa_euc3_zero]
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · apply fsa_alt3_ext
    rw [ContinuousAlternatingMap.smul_apply, fsa_vol3_vE]
    have hdiff : DifferentiableAt ℝ (solidForm χ) x :=
      (contDiffAt_solidForm hχ hx0).differentiableAt (by simp)
    rw [extDeriv_vE hdiff]
    have cr : ∀ y : R3, y ⬝ᵥ crossProduct (eR 1) (eR 2) = y 0 := by
      intro y; simp [crossProduct, eR, dotProduct, Fin.sum_univ_three]
    have cr' : ∀ y : R3, y ⬝ᵥ crossProduct (eR 0) (eR 2) = - y 1 := by
      intro y; simp [crossProduct, eR, dotProduct, Fin.sum_univ_three]
    have cr'' : ∀ y : R3, y ⬝ᵥ crossProduct (eR 0) (eR 1) = y 2 := by
      intro y; simp [crossProduct, eR, dotProduct, Fin.sum_univ_three]
    have f0 : (fun y => solidForm χ y ![eR 1, eR 2]) = fun y => χ (euc3 y) / euc3 y ^ 3 * y 0 := by
      funext y; rw [solidForm_apply, cr]; ring
    have f1 : (fun y => solidForm χ y ![eR 0, eR 2]) = fun y => -(χ (euc3 y) / euc3 y ^ 3 * y 1) := by
      funext y; rw [solidForm_apply, cr']; ring
    have f2 : (fun y => solidForm χ y ![eR 0, eR 1]) = fun y => χ (euc3 y) / euc3 y ^ 3 * y 2 := by
      funext y; rw [solidForm_apply, cr'']; ring
    obtain ⟨L0, hL0, hv0⟩ := fsa_G_deriv hχ hx0 0
    obtain ⟨L1, hL1, hv1⟩ := fsa_G_deriv hχ hx0 1
    obtain ⟨L2, hL2, hv2⟩ := fsa_G_deriv hχ hx0 2
    have hn : HasFDerivAt (fun y : R3 => -(χ (euc3 y) / euc3 y ^ 3 * y 1)) (-L1) x := hL1.neg
    rw [f0, f1, f2, hL0.fderiv, hn.fderiv, hL2.fderiv]
    simp only [ContinuousLinearMap.neg_apply, hv0, hv1, hv2]
    have := fsa_alg (deriv χ (euc3 x)) (χ (euc3 x)) (euc3 x) (x 0) (x 1) (x 2) (fsa_euc3_pos hx0).ne'
      (fsa_euc3_sq x)
    simp only [smul_eq_mul, mul_one]
    linarith

/-- **Ω6.** `vol3(De₀, De₁, De₂) = det D`. Proof plan: the matrix with rows `D eᵢ` is the
transpose of `LinearMap.toMatrix' D` (`LinearMap.toMatrix'_apply`), `Matrix.det_transpose`,
`LinearMap.det_toMatrix'`, `ContinuousLinearMap.det`. -/
theorem vol3_comp_vE (D : R3 →L[ℝ] R3) : (vol3.compContinuousLinearMap D) vE = D.det := by
  have e : (vol3.compContinuousLinearMap D) vE = Matrix.det (Matrix.of fun i => D (vE i)) := rfl
  have e2 : (Matrix.of fun i => D (vE i)) = (LinearMap.toMatrix' (D : R3 →ₗ[ℝ] R3)).transpose := by
    ext i j
    simp [LinearMap.toMatrix'_apply, vE, eR]
    fin_cases i <;> rfl
  rw [e, e2, Matrix.det_transpose, LinearMap.det_toMatrix']

/-! Helpers for the radial integral. -/

theorem fsa_deriv_zero_right {χ : ℝ → ℝ} {r₂ : ℝ} (h1 : ∀ t, r₂ ≤ t → χ t = 1) {t : ℝ} (ht : r₂ < t) :
    deriv χ t = 0 := by
  have : χ =ᶠ[nhds t] fun _ => 1 :=
    Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs => h1 s (le_of_lt hs)
  rw [this.deriv_eq]; simp

theorem fsa_euc3_eq_norm (y : EuclideanSpace ℝ (Fin 3)) : euc3 (WithLp.ofLp y) = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, euc3]
  simp [dotProduct, Fin.sum_univ_three, sq]

/-- **Ω4.** `∫_{ℝ³} χ'(|x|)/|x|² dx = 4π` for a cut-off going from `0` (on `t ≤ r₁`, `r₁ > 0`) to `1`
(on `t ≥ r₂`). Proof plan: transfer to `EuclideanSpace ℝ (Fin 3)` (`EuclideanSpace.volume_preserving_measurableEquiv`,
`euc3` = the Euclidean norm there: `EuclideanSpace.norm_eq`), `integral_fun_norm_addHaar` (dimension 3,
`volume_ball_fin_three`: `volume (ball 0 1) = 4π/3`), so the integral is `3 · (4π/3) · ∫_{0}^{∞} r² · χ'(r)/r² dr`,
and `∫₀^∞ χ' = χ(r₂) − χ(0) = 1` (`intervalIntegral.integral_deriv_eq_sub`, support of `χ'` in `[r₁, r₂]`). -/
theorem integral_radial {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h0 : ∀ t ≤ r₁, χ t = 0) (h1 : ∀ t, r₂ ≤ t → χ t = 1) :
    ∫ x : R3, deriv χ (euc3 x) / euc3 x ^ 2 = 4 * Real.pi := by
  have hr : r₁ < r₂ := by
    by_contra h
    have a := h0 r₂ (not_lt.1 h)
    have b := h1 r₂ le_rfl
    rw [a] at b; norm_num at b
  set f : ℝ → ℝ := fun r => deriv χ r / r ^ 2 with hf
  have step1 : ∫ x : R3, deriv χ (euc3 x) / euc3 x ^ 2 = ∫ y : EuclideanSpace ℝ (Fin 3), f ‖y‖ := by
    have := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
      (g := fun x : R3 => deriv χ (euc3 x) / euc3 x ^ 2)
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show deriv χ (euc3 (WithLp.ofLp y)) / euc3 (WithLp.ofLp y) ^ 2 = f ‖y‖
    rw [fsa_euc3_eq_norm]
  rw [step1, integral_fun_norm_addHaar volume f]
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]; ring
  have hr₂ : 0 < r₂ := by linarith
  have hint : ∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) • f y = 1 := by
    rw [hd]
    have e1 : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • f y = ∫ y in Set.Ioi (0 : ℝ), deriv χ y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have : y ≠ 0 := (Set.mem_Ioi.1 hy).ne'
      simp only [hf, smul_eq_mul]
      field_simp
      norm_num
      ring
    rw [e1]
    have e2 : ∫ y in Set.Ioi (0 : ℝ), deriv χ y = ∫ y in Set.Ioc (0 : ℝ) r₂, deriv χ y := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Set.Ioc_subset_Ioi_self fun y hy => ?_
      exact fsa_deriv_zero_right h1 (by
        by_contra hh; exact hy.2 ⟨hy.1, not_lt.1 hh⟩)
    rw [e2, ← intervalIntegral.integral_of_le hr₂.le,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => (hχ.differentiable (by simp)) x)
        ((hχ.continuous_deriv (by simp)).intervalIntegrable _ _), h1 r₂ le_rfl, h0 0 hr₁.le]
    norm_num
  rw [hint, hd, hvol]
  simp
  ring

/-! Helpers for the local degree: inverse function theorem, annulus bound, change of variables. -/

theorem fsa_norm_le_euc3 (x : R3) : ‖x‖ ≤ euc3 x := by
  show ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x)
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  rw [fsa_dot_self_eq]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem fsa_ld_A {Y : R3 → R3} {z0 : R3} {ρ : ℝ} (hρ : 0 < ρ) (hY : ContDiffOn ℝ ∞ Y (ball z0 ρ))
    (hY0 : Y z0 = 0) {e : ℝ} (hdet : 0 < e * (fderiv ℝ Y z0).det) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ₂, 0 < ρ₂ ∧ ρ₂ < ρ₀ ∧ ρ₂ < ρ ∧ Set.InjOn Y (ball z0 ρ₂) ∧
      (∀ z ∈ ball z0 ρ₂, 0 < e * (fderiv ℝ Y z).det) ∧
      ∀ ρ' > 0, ∃ δ > 0, ∀ x : R3, ‖x‖ < δ → ∃ z ∈ ball z0 ρ', Y z = x := by
  have hcd : ContDiffAt ℝ ∞ Y z0 := hY.contDiffAt (ball_mem_nhds _ hρ)
  have hd : HasFDerivAt Y (fderiv ℝ Y z0) z0 := (hcd.differentiableAt (by simp)).hasFDerivAt
  have hs : HasStrictFDerivAt Y (fderiv ℝ Y z0) z0 := hcd.hasStrictFDerivAt hd (by simp)
  have hne : (fderiv ℝ Y z0).det ≠ 0 := by
    intro h; rw [h, mul_zero] at hdet; exact lt_irrefl _ hdet
  have hs' : HasStrictFDerivAt Y
      ((ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ hne : R3 ≃L[ℝ] R3) : R3 →L[ℝ] R3) z0 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact hs
  set φ := hs'.toOpenPartialHomeomorph Y with hφ
  obtain ⟨ρs, hρs, hsub⟩ := Metric.isOpen_iff.1 φ.open_source z0 hs'.mem_toOpenPartialHomeomorph_source
  have hcont : ContinuousOn (fun z => e * (fderiv ℝ Y z).det) (ball z0 ρ) :=
    continuousOn_const.mul (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hY.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)))
  have hopen := hcont.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := (0:ℝ)))
  obtain ⟨ρg, hρg, hgsub⟩ := Metric.isOpen_iff.1 hopen z0 ⟨mem_ball_self hρ, hdet⟩
  have hpos : 0 < min (min ρ₀ ρ) (min ρs ρg) := lt_min (lt_min hρ₀ hρ) (lt_min hρs hρg)
  refine ⟨min (min ρ₀ ρ) (min ρs ρg) / 2, half_pos hpos, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [min_le_left (min ρ₀ ρ) (min ρs ρg), min_le_left ρ₀ ρ]
  · linarith [min_le_left (min ρ₀ ρ) (min ρs ρg), min_le_right ρ₀ ρ]
  · have : ball z0 (min (min ρ₀ ρ) (min ρs ρg) / 2) ⊆ ball z0 ρs := by
      apply ball_subset_ball
      linarith [min_le_right (min ρ₀ ρ) (min ρs ρg), min_le_left ρs ρg]
    exact φ.injOn.mono (this.trans hsub)
  · intro z hz
    have : ball z0 (min (min ρ₀ ρ) (min ρs ρg) / 2) ⊆ ball z0 ρg := by
      apply ball_subset_ball
      linarith [min_le_right (min ρ₀ ρ) (min ρs ρg), min_le_right ρs ρg]
    exact (hgsub (this hz)).2
  · intro ρ' hρ'
    have h1 : Y '' ball z0 ρ' ∈ nhds (Y z0) := by
      rw [← hs'.map_nhds_eq_of_equiv]
      exact Filter.image_mem_map (ball_mem_nhds _ hρ')
    rw [hY0] at h1
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨δ, hδ, fun x hx => ?_⟩
    obtain ⟨z, hz, hzx⟩ := hb (mem_ball_zero_iff.2 hx)
    exact ⟨z, hz, hzx⟩

theorem fsa_ld_C {Y : R3 → R3} {z0 : R3} {ρ ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρρ : ρ₁ < ρ)
    (hY : ContDiffOn ℝ ∞ Y (ball z0 ρ)) (hYne : ∀ z ∈ ball z0 ρ, z ≠ z0 → Y z ≠ 0) :
    ∃ c > 0, ∀ z, ρ₁ / 2 ≤ dist z z0 → dist z z0 ≤ ρ₁ → c ≤ euc3 (Y z) := by
  set K : Set R3 := closedBall z0 ρ₁ ∩ {z | ρ₁ / 2 ≤ dist z z0} with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall z0 ρ₁).inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hKs : K ⊆ ball z0 ρ := fun z hz => by
    rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.1 hz.1) hρρ
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun z h1 h2 => absurd (h ▸ (⟨mem_closedBall.2 h2, h1⟩ : z ∈ K)) (Set.notMem_empty z)⟩
  · have hc : ContinuousOn (fun z => euc3 (Y z)) K :=
      fsa_continuous_euc3.comp_continuousOn (hY.continuousOn.mono hKs)
    obtain ⟨z1, hz1, hmin⟩ := hKc.exists_isMinOn h hc
    have hz1' : z1 ≠ z0 := by
      intro e
      have := hz1.2
      simp only [Set.mem_ofPred_eq, e, dist_self] at this
      linarith
    have hpos : 0 < euc3 (Y z1) := by
      apply fsa_euc3_pos
      exact hYne z1 (hKs hz1) hz1'
    refine ⟨euc3 (Y z1), hpos, fun z h1 h2 => ?_⟩
    exact hmin (show z ∈ K from ⟨mem_closedBall.2 h2, h1⟩)

theorem fsa_ld_D {Y : R3 → R3} {z0 : R3} {ρ₁ : ℝ} {e : ℝ} (he : e = 1 ∨ e = -1)
    (hYd : ∀ z ∈ ball z0 ρ₁, HasFDerivAt Y (fderiv ℝ Y z) z) (hinj : Set.InjOn Y (ball z0 ρ₁))
    (hsg : ∀ z ∈ ball z0 ρ₁, 0 < e * (fderiv ℝ Y z).det) {r : ℝ}
    (hr : ∀ x : R3, euc3 x < r → ∃ z ∈ ball z0 ρ₁, Y z = x) (ψ : R3 → ℝ)
    (hψ0 : ∀ x, r ≤ euc3 x → ψ x = 0) :
    ∫ z in ball z0 ρ₁, ψ (Y z) * (fderiv ℝ Y z).det = e * ∫ x, ψ x := by
  have hCV := integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_ball (x := z0) (ε := ρ₁))
    (fun z hz => (hYd z hz).hasFDerivWithinAt) hinj ψ
  have h1 : ∫ x in Y '' ball z0 ρ₁, ψ x = ∫ x, ψ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hψ0 x ?_
    by_contra h
    obtain ⟨z, hz, hzx⟩ := hr x (not_le.1 h)
    exact hx ⟨z, hz, hzx⟩
  have h2 : ∫ z in ball z0 ρ₁, ψ (Y z) * (fderiv ℝ Y z).det =
      ∫ z in ball z0 ρ₁, e * (|(fderiv ℝ Y z).det| • ψ (Y z)) := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have := hsg z hz
    simp only [smul_eq_mul]
    rcases he with rfl | rfl
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  rw [h2, integral_const_mul, ← hCV, h1]

/-- **Ω5: the local degree.** Let `Y` be smooth on `B(z0, ρ)`, `Y(z) = 0 ↔ z = z0` there, and
`ε · det DY(z0) > 0` (`ε = ±1`). Then for every `ρ₀ > 0` there are `0 < ρ₁ < min ρ₀ ρ` and `r > 0` such that
`|Y| ≥ r` on the half-annulus `ρ₁/2 ≤ |z − z0| < ρ₁`, and for every continuous `ψ` vanishing on `|x| ≥ r`:
`∫_{B(z0,ρ₁)} ψ(Y z) · det DY(z) dz = ε ∫_{ℝ³} ψ`.

Proof plan: inverse function theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph` at `z0`, `ContDiffAt.hasStrictFDerivAt`)
gives a ball `B(z0, ρ₁)` on which `Y` is injective with `ε det DY > 0` (continuity of `fderiv`, `ContDiffOn.continuousOn_fderiv_of_isOpen`)
and whose image is open; `r` smaller than the minimum of `euc3 ∘ Y` on the compact half-annulus
`ρ₁/2 ≤ |z − z0| ≤ ρ₁·(3/4)`… (any closed half-annulus inside the ball; `IsCompact.exists_isMinOn`) and than the radius of a
Euclidean ball around `0` inside `Y(B(z0, ρ₁/2))`. Then `ψ ∘ Y` vanishes on `B(z0,ρ₁) ∖ B(z0, ρ₁/2)` and
`|det DY| = ε det DY`, so the change of variables `integral_image_eq_integral_abs_det_fderiv_smul` on `s = B(z0, ρ₁)`
(`hasFDerivAt` → `HasFDerivWithinAt`) gives `ε ∫_{Y(s)} ψ = ε ∫ ψ` (`ψ = 0` off `Y(s)`;
`setIntegral_eq_integral_of_forall_compl_eq_zero`). -/
theorem local_degree {Y : R3 → R3} {z0 : R3} {ρ : ℝ} (hρ : 0 < ρ) (hY : ContDiffOn ℝ ∞ Y (ball z0 ρ))
    (hY0 : Y z0 = 0) (hYne : ∀ z ∈ ball z0 ρ, z ≠ z0 → Y z ≠ 0) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hdet : 0 < (ε : ℝ) * (fderiv ℝ Y z0).det) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ₁, 0 < ρ₁ ∧ ρ₁ < ρ₀ ∧ ρ₁ < ρ ∧ ∃ r > 0,
      (∀ z, ρ₁ / 2 ≤ dist z z0 → dist z z0 < ρ₁ → r ≤ euc3 (Y z)) ∧
      ∀ ψ : R3 → ℝ, Continuous ψ → (∀ x, r ≤ euc3 x → ψ x = 0) →
        ∫ z in ball z0 ρ₁, ψ (Y z) * (fderiv ℝ Y z).det = ε * ∫ x, ψ x := by
  obtain ⟨ρ₂, hρ₂, hρ₂₀, hρ₂ρ, hinj, hsg, hP⟩ := fsa_ld_A hρ hY hY0 hdet hρ₀
  have hρ₁ : 0 < ρ₂ / 2 := half_pos hρ₂
  obtain ⟨c, hc, hcb⟩ := fsa_ld_C hρ₁ (by linarith) hY hYne
  obtain ⟨δ, hδ, hδb⟩ := hP (ρ₂ / 2) hρ₁
  have hsub : ball z0 (ρ₂ / 2) ⊆ ball z0 ρ₂ := ball_subset_ball (by linarith)
  have hsub' : ball z0 ρ₂ ⊆ ball z0 ρ := ball_subset_ball hρ₂ρ.le
  have he : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by
    rcases hε with h | h <;> simp [h]
  refine ⟨ρ₂ / 2, hρ₁, by linarith, by linarith, min c δ, lt_min hc hδ, ?_, ?_⟩
  · intro z h1 h2
    exact (min_le_left _ _).trans (hcb z h1 h2.le)
  · intro ψ _ hψ0
    refine fsa_ld_D he (fun z hz => ?_) (hinj.mono hsub) (fun z hz => hsg z (hsub hz)) (fun x hx => ?_) ψ
      (fun x hx => hψ0 x hx)
    · exact ((hY.differentiableOn (by simp)) z (hsub' (hsub hz))).differentiableAt
        (isOpen_ball.mem_nhds (hsub' (hsub hz))) |>.hasFDerivAt
    · exact hδb x ((fsa_norm_le_euc3 x).trans_lt (hx.trans_le (min_le_right _ _)))

/-! ### Removing one monopole, and the induction -/

/-! Helpers for `remove_hit`: smoothness and exterior derivative of pull-backs. -/

theorem fsa_contDiffOn_pull {Y : R3 → R3} {θ : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ} {s : Set R3}
    (hθY : ContDiffOn ℝ ∞ (fun z => θ (Y z)) s) (hDY : ContDiffOn ℝ ∞ (fderiv ℝ Y) s) :
    ContDiffOn ℝ ∞ (pullForm Y θ) s := by
  have hC : ContDiff ℝ ∞ (ContinuousAlternatingMap.compContinuousLinearMapCLM :
      (R3 →L[ℝ] R3) → (R3 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (R3 [⋀^Fin 2]→L[ℝ] ℝ)) := by
    rw [← contDiffOn_univ]
    exact (ContinuousAlternatingMap.analyticOnNhd_compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin 2) (E := R3) (F := R3) (G := ℝ) Set.univ).contDiffOn uniqueDiffOn_univ
  exact (hC.comp_contDiffOn hDY).clm_apply hθY

theorem fsa_pull_solid {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {Y : R3 → R3} {z : R3}
    (hYz : ContDiffAt ℝ ∞ Y z) (hx : Y z ≠ 0 ∨ ∃ r₁ > 0, ∀ t ≤ r₁, χ t = 0) :
    extDeriv (pullForm Y (solidForm χ)) z vE =
      (deriv χ (euc3 (Y z)) / euc3 (Y z) ^ 2) * (fderiv ℝ Y z).det := by
  have hdiff : DifferentiableAt ℝ (solidForm χ) (Y z) := by
    rcases hx with hx | ⟨r₁, hr₁, h0⟩
    · exact (contDiffAt_solidForm hχ hx).differentiableAt (by simp)
    · exact ((contDiff_solidForm hχ hr₁ h0).differentiable (by simp)) _
  have := extDeriv_pullback (r := ∞) hdiff hYz (by simp)
  show (extDeriv (fun x => (solidForm χ (Y x)).compContinuousLinearMap (fderiv ℝ Y x)) z) vE = _
  rw [this, ContinuousAlternatingMap.compContinuousLinearMap_apply, extDeriv_solidForm hχ hx]
  have e := vol3_comp_vE (fderiv ℝ Y z)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at e
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [e]

theorem fsa_deriv_zero_left {χ : ℝ → ℝ} {r₁ : ℝ} (h0 : ∀ t ≤ r₁, χ t = 0) {t : ℝ} (ht : t < r₁) :
    deriv χ t = 0 := by
  have : χ =ᶠ[nhds t] fun _ => 0 :=
    Filter.mem_of_superset (Iio_mem_nhds ht) fun s hs => h0 s (le_of_lt hs)
  rw [this.deriv_eq]; simp

theorem fsa_rh_psi_cont {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {a : ℝ} (ha : 0 < a)
    (h0 : ∀ t ≤ a, χ t = 0) : Continuous (fun x : R3 => deriv χ (euc3 x) / euc3 x ^ 2) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hn : ∀ᶠ y in nhds (0 : R3), euc3 y < a :=
      (fsa_continuous_euc3.tendsto 0).eventually (gt_mem_nhds (by rw [fsa_euc3_zero]; exact ha))
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hn] with y hy
    simp [fsa_deriv_zero_left h0 hy]
  · exact ((hχ.continuous_deriv (by simp)).continuousAt.comp fsa_continuous_euc3.continuousAt).div
      ((fsa_continuous_euc3.continuousAt).pow 2) (pow_ne_zero 2 (fsa_euc3_pos hx).ne')

/-- **Lemma R1 (assembly of Ω0–Ω6 and Mathlib's `extDeriv_pullback`).** One monopole can be smoothed out:
there are `0 < ρ₁ < ρ₀`, a 2-form `w₁` smooth on `O ∪ {z0}` and equal to `w` on `O` outside `B(z0, ρ₁)`, and an
integrable `h`, zero outside `B(z0, ρ₁)`, with `∫ h = −8π g_s ε` and `dw₁ = dw + h·vol` on `O ∖ {z0}` (`z0 ∉ O`
unless `g_s = 0`, but excluding it saves that argument).

Proof plan: from `Monopole3` take `ρ, β, Y`; `local_degree` (with `min ρ₀ ρ`) gives `ρ₁, r`; `exists_cutoff` with
`0 < r/3 < r/2 ≤ r` gives `χ`; put `w₁ z = β z − 2g_s · pullForm Y (solidForm χ) z` for `dist z z0 < ρ₁` and
`w₁ z = w z` otherwise. On the half-annulus `|Y| ≥ r` so `χ(|Y|) = 1` and `w₁ = w` there (`solidForm_apply` and the
formula of `Monopole3`, which is `pullForm Y (solidForm 1)`); so `w₁` is smooth on the two open sets `B(z0, ρ₁)`
(`contDiff_solidForm`, `ContDiff.comp`, `ContDiffOn.fderiv_of_isOpen`) and `O ∖ closedBall(z0, ρ₁/2)`, which cover
`O ∪ {z0}`. On `B(z0, ρ₁) ∖ {z0}`: `dw₁ − dw = −2g_s (Y^*(d(χΩ)) − Y^*(dΩ))` (`extDeriv_pullback`, `extDeriv_sub`,
`extDeriv_smul`, `Filter.EventuallyEq.extDeriv_eq`) `= −2g_s ψ(Y)·Y^*vol` (`extDeriv_solidForm` twice, `deriv` of the
constant `1` is `0`), evaluated on `vE` with `vol3_comp_vE`; so `h z = −2g_s ψ(Y z) det DY(z)` on the ball, `0` outside,
`ψ x = deriv χ (euc3 x)/euc3 x ²` (continuous: `χ' = 0` near `0`). `∫ h = −2g_s ε ∫ψ = −2g_s ε · 4π` by `local_degree`
and `integral_radial`. Integrability: `h` is continuous with compact support. -/
theorem remove_hit {gs : ℝ} {w : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ} {O : Set R3} (hO : IsOpen O)
    (hw : ContDiffOn ℝ ∞ w O) {z0 : R3} {ε : ℤ} (hm : Monopole3 gs w O z0 ε) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < ρ₀ ∧ ∃ (w₁ : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ) (h : R3 → ℝ),
      ContDiffOn ℝ ∞ w₁ (insert z0 O) ∧ (∀ z ∈ O, ρ₁ ≤ dist z z0 → w₁ z = w z) ∧
      Integrable h ∧ (∀ z, ρ₁ ≤ dist z z0 → h z = 0) ∧ ∫ z, h z = -8 * Real.pi * gs * ε ∧
      ∀ z ∈ O, z ≠ z0 → extDeriv w₁ z vE = extDeriv w z vE + h z := by
  obtain ⟨hε, ρ, hρ, β, Y, hβ, hYs, hY0, hYO, hdet, hw'⟩ := hm
  have hYne : ∀ z ∈ ball z0 ρ, z ≠ z0 → Y z ≠ 0 := fun z hz hne => (hYO z hz hne).2
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hρ₁ρ, r, hr, hann, hLD⟩ := local_degree hρ hYs hY0 hYne hε hdet hρ₀
  obtain ⟨χ, hχ, hχ0, hχ1⟩ := exists_cutoff (r₁ := r / 3) (r₂ := r / 2) (by linarith)
  have hr3 : 0 < r / 3 := by positivity
  have hball : ball z0 ρ₁ ⊆ ball z0 ρ := ball_subset_ball hρ₁ρ.le
  have hψ0 : ∀ x : R3, r ≤ euc3 x → deriv χ (euc3 x) / euc3 x ^ 2 = 0 := by
    intro x hx
    rw [fsa_deriv_zero_right hχ1 (by linarith), zero_div]
  -- pull-back pieces
  have hw1 : ∀ z ∈ ball z0 ρ, z ≠ z0 →
      w z = β z + (-(2 * gs)) • pullForm Y (solidForm (fun _ => (1 : ℝ))) z := by
    intro z hz hne
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, hw' z hz hne (v 0) (v 1)]
    simp only [pullForm, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
    have : ((fderiv ℝ Y z : R3 → R3) ∘ ![v 0, v 1]) = ![fderiv ℝ Y z (v 0), fderiv ℝ Y z (v 1)] := by
      ext i; fin_cases i <;> rfl
    rw [this, solidForm_apply]
    ring
  obtain ⟨P, hP⟩ : ∃ P : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ, P = pullForm Y (solidForm χ) := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P1 : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ,
    P1 = pullForm Y (solidForm (fun _ => (1 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁d⟩ : ∃ w₁ : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ, w₁ = fun z =>
      if dist z z0 < ρ₁ then β z + (-(2 * gs)) • P z else w z := ⟨_, rfl⟩
  obtain ⟨h, hhd⟩ : ∃ h : R3 → ℝ, h = fun z =>
      if dist z z0 < ρ₁ then -(2 * gs) * ((deriv χ (euc3 (Y z)) / euc3 (Y z) ^ 2) * (fderiv ℝ Y z).det)
      else 0 := ⟨_, rfl⟩
  have hw₁ball : ∀ z ∈ ball z0 ρ₁, w₁ z = β z + (-(2 * gs)) • P z := fun z hz => by
    rw [hw₁d]; exact if_pos (mem_ball.1 hz)
  have hw₁out : ∀ z, ρ₁ ≤ dist z z0 → w₁ z = w z := fun z hz => by
    rw [hw₁d]; exact if_neg (not_lt.2 hz)
  have hPeq : ∀ z ∈ ball z0 ρ₁, ρ₁ / 2 ≤ dist z z0 → P z = P1 z := by
    intro z hz hz2
    have h1 : χ (euc3 (Y z)) = 1 := hχ1 _ (by linarith [hann z hz2 (mem_ball.1 hz)])
    rw [hP, hP1]
    simp only [pullForm, solidForm, h1]
  have hann_eq : ∀ z ∈ O, ρ₁ / 2 ≤ dist z z0 → w₁ z = w z := by
    intro z hzO hz2
    by_cases hz : dist z z0 < ρ₁
    · have hzb : z ∈ ball z0 ρ₁ := mem_ball.2 hz
      have hne : z ≠ z0 := by
        rintro rfl
        rw [dist_self] at hz2
        linarith
      rw [hw₁ball z hzb, hw1 z (hball hzb) hne, hPeq z hzb hz2, hP1]
    · exact hw₁out z (not_lt.1 hz)
  have hDY : ContDiffOn ℝ ∞ (fderiv ℝ Y) (ball z0 ρ₁) :=
    (hYs.fderiv_of_isOpen isOpen_ball (by simp)).mono hball
  have hPsm : ContDiffOn ℝ ∞ P (ball z0 ρ₁) := by
    rw [hP]
    exact fsa_contDiffOn_pull ((contDiff_solidForm hχ hr3 hχ0).comp_contDiffOn (hYs.mono hball)) hDY
  have hw₁1 : ContDiffOn ℝ ∞ w₁ (ball z0 ρ₁) :=
    ((hβ.mono hball).add (hPsm.const_smul (-(2 * gs)))).congr hw₁ball
  have hV2o : IsOpen (O ∩ {z | ρ₁ / 2 < dist z z0}) :=
    hO.inter (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have hw₁2 : ContDiffOn ℝ ∞ w₁ (O ∩ {z | ρ₁ / 2 < dist z z0}) :=
    (hw.mono Set.inter_subset_left).congr fun z hz => hann_eq z hz.1 hz.2.le
  have hsm : ContDiffOn ℝ ∞ w₁ (insert z0 O) := by
    intro x hx
    by_cases hxb : dist x z0 < ρ₁
    · exact (hw₁1.contDiffAt (isOpen_ball.mem_nhds (mem_ball.2 hxb))).contDiffWithinAt
    · have hxO : x ∈ O := by
        rcases hx with rfl | hx
        · simp at hxb; linarith
        · exact hx
      exact (hw₁2.contDiffAt (hV2o.mem_nhds ⟨hxO, by simp only [Set.mem_ofPred_eq]; linarith [not_lt.1 hxb]⟩)).contDiffWithinAt
  have hopen : IsOpen (ball z0 ρ ∩ {y | y ≠ z0}) := isOpen_ball.inter isOpen_ne
  have hP1sm : ContDiffOn ℝ ∞ P1 (ball z0 ρ ∩ {y | y ≠ z0}) := by
    rw [hP1]
    refine fsa_contDiffOn_pull (fun y hy => ?_) ((hYs.fderiv_of_isOpen isOpen_ball (by simp)).mono Set.inter_subset_left)
    exact ((contDiffAt_solidForm (χ := fun _ => (1 : ℝ)) contDiff_const (hYne y hy.1 hy.2)).comp y
      (hYs.contDiffAt (isOpen_ball.mem_nhds hy.1))).contDiffWithinAt
  have hd : ∀ z ∈ O, z ≠ z0 → extDeriv w₁ z vE = extDeriv w z vE + h z := by
    intro z hzO hne
    by_cases hz2 : ρ₁ / 2 < dist z z0
    · have hev : w₁ =ᶠ[nhds z] w :=
        Filter.eventuallyEq_of_mem (hV2o.mem_nhds ⟨hzO, hz2⟩) fun y hy => hann_eq y hy.1 hy.2.le
      have hh : h z = 0 := by
        rw [hhd]
        by_cases hz : dist z z0 < ρ₁
        · simp only [if_pos hz]
          rw [hψ0 _ (hann z hz2.le hz)]; ring
        · simp only [if_neg hz]
      rw [hev.extDeriv_eq, hh, add_zero]
    · have hz2' : dist z z0 ≤ ρ₁ / 2 := not_lt.1 hz2
      have hzb : z ∈ ball z0 ρ₁ := mem_ball.2 (by linarith)
      have hzρ : z ∈ ball z0 ρ := hball hzb
      have hev1 : w₁ =ᶠ[nhds z] fun y => β y + (-(2 * gs)) • P y :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzb) hw₁ball
      have hev2 : w =ᶠ[nhds z] fun y => β y + (-(2 * gs)) • P1 y :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hzρ, hne⟩) fun y hy => by
          rw [hP1]; exact hw1 y hy.1 hy.2
      have hβd : DifferentiableAt ℝ β z :=
        (hβ.contDiffAt (isOpen_ball.mem_nhds hzρ)).differentiableAt (by simp)
      have hPd : DifferentiableAt ℝ P z :=
        (hPsm.contDiffAt (isOpen_ball.mem_nhds hzb)).differentiableAt (by simp)
      have hP1d : DifferentiableAt ℝ P1 z :=
        (hP1sm.contDiffAt (hopen.mem_nhds ⟨hzρ, hne⟩)).differentiableAt (by simp)
      have e1 : extDeriv w₁ z = extDeriv β z + (-(2 * gs)) • extDeriv P z := by
        rw [hev1.extDeriv_eq]
        have := extDeriv_add (ω₁ := β) (ω₂ := (-(2 * gs)) • P) (x := z) hβd (hPd.const_smul _)
        rw [show (fun y => β y + (-(2 * gs)) • P y) = β + (-(2 * gs)) • P from rfl, this, extDeriv_smul]
      have e2 : extDeriv w z = extDeriv β z + (-(2 * gs)) • extDeriv P1 z := by
        rw [hev2.extDeriv_eq]
        have := extDeriv_add (ω₁ := β) (ω₂ := (-(2 * gs)) • P1) (x := z) hβd (hP1d.const_smul _)
        rw [show (fun y => β y + (-(2 * gs)) • P1 y) = β + (-(2 * gs)) • P1 from rfl, this, extDeriv_smul]
      have hYz : ContDiffAt ℝ ∞ Y z := hYs.contDiffAt (isOpen_ball.mem_nhds hzρ)
      have f1 := fsa_pull_solid hχ hYz (Or.inr ⟨r / 3, hr3, hχ0⟩)
      have f2 := fsa_pull_solid (χ := fun _ => (1 : ℝ)) contDiff_const hYz (Or.inl (hYne z hzρ hne))
      rw [← hP] at f1
      rw [← hP1] at f2
      have hhz : h z = -(2 * gs) * ((deriv χ (euc3 (Y z)) / euc3 (Y z) ^ 2) * (fderiv ℝ Y z).det) := by
        rw [hhd]; simp only [if_pos (mem_ball.1 hzb)]
      rw [e1, e2, hhz]
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        f1, f2]
      simp
  have hψc := fsa_rh_psi_cont hχ hr3 hχ0
  have hhi : h = Set.indicator (ball z0 ρ₁)
      (fun z => -(2 * gs) * ((deriv χ (euc3 (Y z)) / euc3 (Y z) ^ 2) * (fderiv ℝ Y z).det)) := by
    funext z
    rw [hhd]
    by_cases hz : dist z z0 < ρ₁
    · simp [Set.indicator, mem_ball, hz]
    · simp [Set.indicator, mem_ball, hz]
  have hcb : closedBall z0 ρ₁ ⊆ ball z0 ρ := fun z hz => by
    rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.1 hz) hρ₁ρ
  have hcont : ContinuousOn
      (fun z => -(2 * gs) * ((deriv χ (euc3 (Y z)) / euc3 (Y z) ^ 2) * (fderiv ℝ Y z).det))
      (closedBall z0 ρ₁) := by
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · exact hψc.comp_continuousOn (hYs.continuousOn.mono hcb)
    · exact ContinuousLinearMap.continuous_det.comp_continuousOn
        ((hYs.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hcb)
  have hint : IntegrableOn
      (fun z => -(2 * gs) * ((deriv χ (euc3 (Y z)) / euc3 (Y z) ^ 2) * (fderiv ℝ Y z).det))
      (ball z0 ρ₁) :=
    (hcont.integrableOn_compact (isCompact_closedBall z0 ρ₁)).mono_set ball_subset_closedBall
  have hrad := integral_radial hχ hr3 hχ0 hχ1
  have hLD' := hLD (fun x => deriv χ (euc3 x) / euc3 x ^ 2) hψc hψ0
  refine ⟨ρ₁, hρ₁, hρ₁₀, w₁, h, hsm, fun z _ hz => hw₁out z hz, ?_, ?_, ?_, hd⟩
  · rw [hhi]; exact (integrable_indicator_iff measurableSet_ball).2 hint
  · intro z hz; rw [hhd]; exact if_neg (not_lt.2 hz)
  · rw [hhi, integral_indicator measurableSet_ball, integral_const_mul]
    rw [hLD', hrad]
    ring

/-- A monopole point together with `O` is open (`B(z0,ρ) ⊆ O ∪ {z0}`). -/
theorem Monopole3.isOpen_insert {gs : ℝ} {w : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ} {O : Set R3} {z0 : R3} {ε : ℤ}
    (hO : IsOpen O) (hm : Monopole3 gs w O z0 ε) : IsOpen (insert z0 O) := by
  obtain ⟨-, ρ, hρ, β, Y, -, -, -, hY, -⟩ := hm
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases hz with h | hz
  · rw [h]
    refine Filter.mem_of_superset (ball_mem_nhds _ hρ) fun z hz => ?_
    by_cases h : z = z0
    · exact Or.inl h
    · exact Or.inr (hY z hz h).1
  · exact Filter.mem_of_superset (hO.mem_nhds hz) (Set.subset_insert _ _)

/-- `Monopole3` only depends on `w` near `z0` and is monotone in `O` (shrink `ρ` to `min ρ δ`). -/
theorem Monopole3.congr {gs : ℝ} {w w₁ : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ} {O O₁ : Set R3} {z0 : R3} {ε : ℤ}
    (hm : Monopole3 gs w O z0 ε) (hOO : O ⊆ O₁) {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ z ∈ ball z0 δ, z ∈ O → w₁ z = w z) : Monopole3 gs w₁ O₁ z0 ε := by
  obtain ⟨hε, ρ, hρ, β, Y, hβ, hYs, hY0, hY, hdet, hw⟩ := hm
  have hρ' : 0 < min ρ δ := lt_min hρ hδ
  have sub1 : ball z0 (min ρ δ) ⊆ ball z0 ρ := ball_subset_ball (min_le_left _ _)
  have sub2 : ball z0 (min ρ δ) ⊆ ball z0 δ := ball_subset_ball (min_le_right _ _)
  refine ⟨hε, min ρ δ, hρ', β, Y, hβ.mono sub1, hYs.mono sub1, hY0, ?_, hdet, ?_⟩
  · intro z hz hne
    obtain ⟨h1, h2⟩ := hY z (sub1 hz) hne
    exact ⟨hOO h1, h2⟩
  · intro z hz hne u v
    obtain ⟨h1, h2⟩ := hY z (sub1 hz) hne
    rw [heq z (sub2 hz) h1]
    exact hw z (sub1 hz) hne u v

/-- `bdry3` only sees the values of `w` on the boundary of the simplex (the four faces lie in
`stdTet ∖ stdTetOpen`: one barycentric coordinate vanishes on each, `slant_point`, `face_point`). -/
theorem bdry3_congr {w w₁ : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ z ∈ stdTet, z ∉ stdTetOpen → w₁ z = w z) : bdry3 w₁ = bdry3 w := by
  have hm : MeasurableSet stdTri := isCompact_stdTri.isClosed.measurableSet
  have key : ∀ a b c : R3, (∀ st ∈ stdTri, a + st.1 • (b - a) + st.2 • (c - a) ∈ stdTet ∧
      a + st.1 • (b - a) + st.2 • (c - a) ∉ stdTetOpen) → tri3 w₁ a b c = tri3 w a b c := by
    intro a b c hab
    unfold tri3
    refine setIntegral_congr_fun hm fun st hst => ?_
    show w₁ _ _ = w _ _
    rw [h _ (hab st hst).1 (hab st hst).2]
  have f0 : ∀ i j : Fin 3, i ≠ j → ∀ st ∈ stdTri, (0 : R3) + st.1 • (eR i - 0) + st.2 • (eR j - 0) ∈ stdTet ∧
      (0 : R3) + st.1 • (eR i - 0) + st.2 • (eR j - 0) ∉ stdTetOpen := by
    intro i j hij st hst
    obtain ⟨h1, h2, h3⟩ := hst
    rw [face_point]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [stdTet, stdTetOpen, eR]
    all_goals refine ⟨?_, ?_, ?_⟩ <;> linarith
  have s0 : ∀ st ∈ stdTri, eR 0 + st.1 • (eR 1 - eR 0) + st.2 • (eR 2 - eR 0) ∈ stdTet ∧
      eR 0 + st.1 • (eR 1 - eR 0) + st.2 • (eR 2 - eR 0) ∉ stdTetOpen := by
    intro st hst
    rw [slant_point]
    obtain ⟨h1, h2, h3⟩ := hst
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun hmem => ?_⟩
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · have := hmem.2.2.2
      simp at this
      linarith
  unfold bdry3
  rw [key _ _ _ s0, key 0 (eR 1) (eR 2) (f0 1 2 (by decide)), key 0 (eR 0) (eR 2) (f0 0 2 (by decide)),
    key 0 (eR 0) (eR 1) (f0 0 1 (by decide))]

/-- A point of an open set has a ball around it inside the set avoiding finitely many other points. -/
theorem exists_radius_avoid {V : Set R3} (hV : IsOpen V) {z0 : R3} (hz0 : z0 ∈ V) (l : List R3)
    (hl : z0 ∉ l) : ∃ ρ₀ > 0, ball z0 ρ₀ ⊆ V ∧ ∀ z ∈ l, ρ₀ ≤ dist z z0 := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hV z0 hz0
  induction l with
  | nil => exact ⟨ρ, hρ, hb, by simp⟩
  | cons a l ih =>
    obtain ⟨ρ', hρ', hb', hl'⟩ := ih (fun h => hl (List.mem_cons_of_mem _ h))
    have : a ≠ z0 := fun h => hl (h ▸ List.mem_cons_self)
    refine ⟨min ρ' (dist a z0), lt_min hρ' (dist_pos.2 this), ?_, ?_⟩
    · exact (ball_subset_ball (min_le_left _ _)).trans hb'
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hl' z hz)

/-- **Stokes with point monopoles** (by induction on the list of monopoles). -/
theorem bdry3_eq (gs : ℝ) : ∀ (L : List (R3 × ℤ)) (w : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ) (O : Set R3),
    IsOpen O → ContDiffOn ℝ ∞ w O → (∀ z ∈ stdTet, z ∈ O ∨ z ∈ L.map Prod.fst) →
    (L.map Prod.fst).Nodup → (∀ j ∈ L, j.1 ∈ stdTetOpen ∧ Monopole3 gs w O j.1 j.2) →
    IntegrableOn (fun z => extDeriv w z vE) stdTet →
    bdry3 w = (∫ z in stdTet, extDeriv w z vE) - 8 * Real.pi * gs * ((L.map Prod.snd).sum : ℝ)
  | [], w, O, hO, hw, hcov, _, _, _ => by
    have hT : stdTet ⊆ O := fun z hz => (hcov z hz).resolve_right (by simp)
    rw [stokes_tet hO hT (hw.of_le (by exact_mod_cast le_top))]
    simp
  | (z0, ε) :: L', w, O, hO, hw, hcov, hnd, hj, hint => by
    obtain ⟨hz0, hm⟩ := hj (z0, ε) List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hz0L, hnd'⟩ := hnd
    obtain ⟨ρ₀, hρ₀, hball, havoid⟩ := exists_radius_avoid isOpen_stdTetOpen hz0 (L'.map Prod.fst) hz0L
    obtain ⟨ρ₁, hρ₁, hρ₁₀, w₁, h, hw₁, heq, hhi, hh0, hhint, hd⟩ := remove_hit hO hw hm hρ₀
    have hO₁ := hm.isOpen_insert hO
    -- points of `L` are interior
    have hLint : ∀ z ∈ ((z0, ε) :: L').map Prod.fst, z ∈ stdTetOpen := by
      intro z hz
      obtain ⟨j, hjL, rfl⟩ := List.mem_map.1 hz
      exact (hj j hjL).1
    have hfar : ∀ z, z ∉ stdTetOpen → ρ₀ ≤ dist z z0 := fun z hz =>
      not_lt.1 fun h' => hz (hball (Metric.mem_ball.2 h'))
    have hfin : volume ({z | z ∈ ((z0, ε) :: L').map Prod.fst} : Set R3) = 0 :=
      (List.finite_toSet _).measure_zero _
    have hae : ∀ᵐ z ∂(volume.restrict stdTet), extDeriv w₁ z vE = extDeriv w z vE + h z := by
      rw [ae_restrict_iff' measurableSet_stdTet]
      refine (measure_eq_zero_iff_ae_notMem.1 hfin).mono fun z hz hzT => ?_
      rcases hcov z hzT with hzO | hzL
      · exact hd z hzO fun e => hz (e ▸ by simp)
      · exact absurd hzL hz
    have hint₁ : IntegrableOn (fun z => extDeriv w₁ z vE) stdTet :=
      (hint.add hhi.integrableOn).congr (hae.mono fun z hz => hz.symm)
    have hcov₁ : ∀ z ∈ stdTet, z ∈ insert z0 O ∨ z ∈ L'.map Prod.fst := by
      intro z hz
      rcases hcov z hz with h' | h'
      · exact Or.inl (Set.mem_insert_of_mem _ h')
      · rw [List.map_cons, List.mem_cons] at h'
        rcases h' with rfl | h'
        · exact Or.inl (Set.mem_insert _ _)
        · exact Or.inr h'
    have hmon₁ : ∀ j ∈ L', j.1 ∈ stdTetOpen ∧ Monopole3 gs w₁ (insert z0 O) j.1 j.2 := by
      intro j hjL
      obtain ⟨hjo, hjm⟩ := hj j (List.mem_cons_of_mem _ hjL)
      refine ⟨hjo, hjm.congr (Set.subset_insert _ _) (sub_pos.2 hρ₁₀) fun z hz hzO => heq z hzO ?_⟩
      have h1 := havoid j.1 (List.mem_map_of_mem hjL)
      have h2 := dist_triangle j.1 z z0
      rw [Metric.mem_ball, dist_comm] at hz
      linarith
    have IH := bdry3_eq gs L' w₁ (insert z0 O) hO₁ hw₁ hcov₁ hnd' hmon₁ hint₁
    have hb : bdry3 w₁ = bdry3 w := bdry3_congr fun z hzT hzo => by
      have hzO : z ∈ O := by
        rcases hcov z hzT with h' | h'
        · exact h'
        · exact absurd (hLint z h') hzo
      exact heq z hzO (le_trans hρ₁₀.le (hfar z hzo))
    have hI : ∫ z in stdTet, extDeriv w₁ z vE = (∫ z in stdTet, extDeriv w z vE) + ∫ z, h z := by
      have hh' : ∫ z in stdTet, h z = ∫ z, h z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
          hh0 z (le_trans hρ₁₀.le (hfar z fun h' => hz (stdTetOpen_subset h')))
      rw [integral_congr_ae hae, integral_add hint hhi.integrableOn, hh']

    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    rw [← hb]
    linarith [hI, IH, hhint]

end EinsteinSmallDiameter.Construction.PrequantumCert.Flux
