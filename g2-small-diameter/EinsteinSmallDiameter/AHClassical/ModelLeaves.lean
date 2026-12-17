import EinsteinSmallDiameter.AHClassical.CoeffLeaves
import EinsteinSmallDiameter.AHClassical.ModelD11Aux1
import EinsteinSmallDiameter.AHClassical.ModelDbAux3
import EinsteinSmallDiameter.AHClassical.ModelDbAux5
import EinsteinSmallDiameter.AHClassical.ModelDaAux3
import EinsteinSmallDiameter.AHClassical.ModelD8Aux1
import EinsteinSmallDiameter.AHClassical.ModelD6Aux3
import EinsteinSmallDiameter.AHClassical.ModelD5Aux2

/-!
# Lemmas of block D: the explicit geometry on `{|z|² > π} ⊂ ℂ²`

All statements are about explicit functions on `ℂ²` (`Defs.lean`); no manifold appears. They use
block C (signs, products, derivative formulas of the coefficients) and nothing else.
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelLeaves

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

/-- **Lemma D1.** `R(z) ∈ SO(3)` for `z ≠ 0`. Polynomial identities after clearing `|z|²`
(`ring`/`field_simp` on real and imaginary parts). -/
theorem Rz_mem {z : C2} (hz : 0 < sqNorm z) : Rz z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  exact ModelDaAux1.Rz_mem' hz

/-- **Lemma D2.** The generators in the coframe: `σ_l(Xgen j) = −R_jl`, `dt(Xgen j) = 0` (the Lean generator
is `ξ_j = −∑_l R_jl e_l`). -/
theorem coframe_Xgen {z : C2} (hz : 0 < sqNorm z) (j : Fin 3) :
    sigma1 z (Xgen j z) = -Rz z j 0 ∧ sigma2 z (Xgen j z) = -Rz z j 1 ∧
      sigma3 z (Xgen j z) = -Rz z j 2 ∧ dtF z (Xgen j z) = 0 := by
  exact ModelDaAux2.coframe_Xgen' hz j

/-- **Lemma D3.** The frame `fT` is orthonormal for the classical metric. From D1, D2 (the `e_l` are dual to the
`σ_l`) and C1 (`a² = aSqT`, …). -/
theorem frame_orthonormal {z : C2} (hz : Real.pi < sqNorm z) (a b : Fin 4) :
    gT z (fT a z) (fT b z) = if a = b then 1 else 0 := by
  exact ModelDbAux2.frame_orthonormal_of (fun hz ↦ Rz_mem hz) (fun hz j ↦ coframe_Xgen hz j) hz a b

/-- **Lemma D4.** The explicit triple in the frame: `W̃_j(f_a, f_b) = ∑_l R_jl (S_l)_ab`. From D1, D2, C1
(`ab = abT`, …). -/
theorem frame_WT {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (a b : Fin 4) :
    WT j z (fT a z) (fT b z) = ∑ l, Rz z j l * Sstd l a b := by
  exact ModelDbAux3.frame_WT_of (fun hz ↦ Rz_mem hz) (fun hz j ↦ coframe_Xgen hz j) hz j a b

/-- **Lemma D5 (the computation of `dξ^♭`).** `dξ̃_j^♭(f_a, f_b) = ∑_l R_jl (M_l)_ab`, `M_l = (μ_l + 2)e^{0l} + μ_l e^{mn}`.
Route: `ξ̃_j^♭ = −∑_l R_jl a_l² σ_l` (D2), `dR = R[σ]_×`, `dσ₁ = −σ₂∧σ₃`, `d(a²)/dt` from C2
(`dξ₁^♭ = −2aa' ds∧σ₁ + (a² − b² − c²) σ₂∧σ₃` at `R = 1`). -/
theorem frame_dxiT {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (a b : Fin 4) :
    dxiT j z (fT a z) (fT b z) = ∑ l, Rz z j l * Mstd l (sqNorm z) a b := by
  exact ModelD5Aux2.frame_dxiT_of (fun hz ↦ Rz_mem hz) (fun hz j ↦ coframe_Xgen hz j) hz j a b

/-- **Lemma D6.** The explicit triple is closed: its coordinate exterior derivative vanishes,
`∂_u W̃(v, w) − ∂_v W̃(u, w) + ∂_w W̃(u, v) = 0` (constant vectors). Route as D5 (the coefficient of `ds∧σ₂∧σ₃` in `dW₁` is `a − (bc)' − b − c = 0`). -/
theorem dWT_zero {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (u v w : C2) :
    fderiv ℝ (fun z' ↦ WT j z' v w) z u - fderiv ℝ (fun z' ↦ WT j z' u w) z v +
      fderiv ℝ (fun z' ↦ WT j z' u v) z w = 0 := by
  exact ModelD6Aux3.dWT_zero_of hz j u v w

/-- **Lemma D6'.** Smoothness of the explicit objects on `{|z|² > π}` (from C3; `Rz`, `σ_l`, `dt` are rational
in the real coordinates with denominator `|z|²`). -/
theorem contDiffAt_model {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (v w : C2) :
    ContDiffAt ℝ 2 (fun z' ↦ WT j z' v w) z ∧ ContDiffAt ℝ 2 (fun z' ↦ gT z' v w) z ∧
      ContDiffAt ℝ 2 (fun z' ↦ xiFlatT j z' w) z := by
  exact ModelDbAux5.contDiffAt_model_of hz j v w

/-- **Lemma D7.** `SU(2)`-equivariance of the explicit metric and triple: if `L` is a real-linear isometry of `ℂ²`
commuting with `i` and `J` (hence left multiplication by a unit quaternion) and induces `A` on `xh`, then
`g(Lz)(Lv, Lw) = g(z)(v, w)` and `W̃_k(Lz)(Lv, Lw) = ∑_l A_kl W̃_l(z)(v, w)` (the `W_rot` convention).
Route: `L(z₁, z₂) = (αz₁ − β̄z₂, βz₁ + ᾱz₂)` with `|α|² + |β|² = 1`; `R(Lz) = A R(z)`; `σ_l, dt` invariant. -/
theorem su2_equivariant (L : C2 →L[ℝ] C2) (A : SO3) (hL : ∀ z, sqNorm (L z) = sqNorm z)
    (hi : ∀ z, L (Complex.I • z) = Complex.I • L z) (hJ : ∀ z, L (Jq z) = Jq (L z))
    (hA : ∀ z, xh (L z) = Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (xh z))
    {z : C2} (hz : Real.pi < sqNorm z) (v w : C2) :
    gT (L z) (L v) (L w) = gT z v w ∧
      ∀ k, WT k (L z) (L v) (L w) = ∑ l, (A : Matrix (Fin 3) (Fin 3) ℝ) k l * WT l z v w := by
  exact ModelD7Aux1.su2_equivariant_aux L A hL hi hJ hA z v w

/-- **Lemma D8.** Every rotation lifts to `SU(2)`: for `A ∈ SO(3)` there is a real-linear `L` with the four
properties of `param_rot` inducing `A` on `xh`. Route: the unit quaternion of `A` (Shepperd's case split on the
largest of `1 + tr A`, `1 + 2A_ii − tr A`), then `Ad = A` by polynomial identities from `AᵀA = 1`, `det A = 1`. -/
theorem exists_su2_lift (A : SO3) :
    ∃ L : C2 →L[ℝ] C2, (∀ z, sqNorm (L z) = sqNorm z) ∧ (∀ z, L (Complex.I • z) = Complex.I • L z) ∧
      (∀ z, L (Jq z) = Jq (L z)) ∧
      ∀ z, xh (L z) = Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (xh z) := by
  exact ModelD8Aux1.exists_su2_lift_aux (fun hz ↦ Rz_mem hz) A

/-- **Lemma D9.** The explicit lift of the axis rotations: `L_s = cos(s/2) + 2 sin(s/2) Xgen j` is real-linear,
has the four properties of `param_rot` for `A = rotSO3 j s`, and `d/ds|₀ L_s z = Xgen j z`. -/
theorem Ls_spec (j : Fin 3) (s : ℝ) :
    ∃ L : C2 →L[ℝ] C2, (∀ z, L z = Ls j s z) ∧ (∀ z, sqNorm (L z) = sqNorm z) ∧
      (∀ z, L (Complex.I • z) = Complex.I • L z) ∧ (∀ z, L (Jq z) = Jq (L z)) ∧
      ∀ z, xh (L z) = Matrix.mulVec ((rotSO3 j s : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z) := by
  exact ModelDaAux3.Ls_spec' j s

/-- **Lemma D9'.** The derivative of the explicit lift at `s = 0`. -/
theorem hasDerivAt_Ls (j : Fin 3) (z : C2) : HasDerivAt (fun s ↦ Ls j s z) (Xgen j z) 0 := by
  exact ModelDaAux3.hasDerivAt_Ls' j z

/-- **Lemma D10 (asymptotics of the metric).** With all coordinate derivatives,
`|∂^n (g − g_TN)| ≤ C_n e^{−t/2}` on `t > 4`. Route: `g − g_TN = ∑_F (F − F₀)(t)·P_F(z)` over the four
coordinate tensors `P_F ∈ {dt², σ₁², σ₂², σ₃²}` (rational in `z`, derivatives `O(t^m)`), the coefficient
differences of C4 composed with `t = |z|²` (Faà di Bruno: `norm_iteratedFDeriv_comp_le`), Leibniz
(`norm_iteratedFDeriv_mul_le`), and `(1+t)^N e^{−t} ≤ C e^{−t/2}`. `g_TN = V dt² + t²V(σ₁² + σ₂²) + 4V⁻¹σ₃²`. -/
theorem metric_close (n : ℕ) :
    ∃ C : ℝ, ∀ z : C2, 4 < sqNorm z →
      ‖iteratedFDeriv ℝ n (fun z ↦ gTmat z - gTNmat z) z‖ ≤ C * Real.exp (-(1 / 2) * sqNorm z) := by
  exact ModelD10Aux2.metric_close' n

/-- **Lemma D11 (asymptotics of the triple).** As D10 for `W̃_j − W_j^TN`: `W̃_j − W_j^TN = ∑_l R_jl (ω̃_l − ω̃⁰_l)`
and `ω̃_l − ω̃⁰_l` has coefficients `(ab − t²V)/t`, `bc + 2t`, `(b² − t²V)/t`, `ca + 2t` (C4); `WT = WTN`
exactly for the Taub–NUT coefficients. -/
theorem triple_close (n : ℕ) :
    ∃ C : ℝ, ∀ (j : Fin 3) (z : C2), 4 < sqNorm z →
      ‖iteratedFDeriv ℝ n (fun z ↦ WTmat j z - WTNmat j z) z‖ ≤ C * Real.exp (-(1 / 2) * sqNorm z) := by
  exact ModelD11Aux1.triple_close' n

end EinsteinSmallDiameter.AHClassical.ModelLeaves
