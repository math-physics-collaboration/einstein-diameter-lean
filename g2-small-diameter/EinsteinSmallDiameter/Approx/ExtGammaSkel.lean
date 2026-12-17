import EinsteinSmallDiameter.Approx.ExtGammaDefs
import EinsteinSmallDiameter.Approx.PointRefCharts
import EinsteinSmallDiameter.Approx.ShellReduceDefs
import EinsteinSmallDiameter.Approx.ExtGammaMatchAux8
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Proof structure of `extGamma_refReading`

Split of the bundle side (docstring of `ShellReduce.extGamma_pointRef`):

The affine end chart is not a bounded-geometry chart; the readings for the unwrapped chart are in
`ExtGammaLeaves.lean`. This file contains the radial homotopy operator `K`
(`endRadialK_norm_le`, `endRadialK_homotopy`), `endAform`, and `endPsiDiff_exact`.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs

/-! ### Piece (a): the radial homotopy operator -/

/-- `‖m_s‖ ≤ 1` for `s ∈ [0,1]` (dilation of `E3 × E3`). -/
theorem mDil_norm_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ‖mDil s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have hx : mDil s x = (x.1, s • x.2) := rfl
  rw [hx, one_mul, Prod.norm_def, Prod.norm_def]
  refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
  simp only
  rw [norm_smul, Real.norm_of_nonneg hs0]
  calc s * ‖x.2‖ ≤ 1 * ‖x.2‖ := by gcongr
    _ = ‖x.2‖ := one_mul _

/-- **`K` bound (the radial gauge lemma: `|Kω|(n,X) ≤ C|X| sup_s |ω|(n,sX)`).** If `‖ω(n,sX)‖ ≤ B` for `s ∈ [0,1]` then
`‖(Kω)(n,X)‖ ≤ ‖X‖·B` (the dilations `m_s`, `s ≤ 1`, have norm `≤ 1`). -/
theorem endRadialK_norm_le {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (q : NX) (B : ℝ)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖om (q.1, s • q.2)‖ ≤ B) :
    ‖endRadialK om q‖ ≤ ‖q.2‖ * B := by
  unfold endRadialK
  have key : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖((om (q.1, s • q.2)).curryLeft (0, q.2)).compContinuousLinearMap (mDil s)‖ ≤ ‖q.2‖ * B := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hm := mDil_norm_le s hs.1.le hs.2
    have h1 := ContinuousAlternatingMap.norm_compContinuousLinearMap_le
      ((om (q.1, s • q.2)).curryLeft (0, q.2)) (mDil s)
    have h0 : ‖((0 : E3), q.2)‖ ≤ ‖q.2‖ := by
      rw [Prod.norm_def]; simp
    have h2 : ‖(om (q.1, s • q.2)).curryLeft (0, q.2)‖ ≤ ‖om (q.1, s • q.2)‖ * ‖q.2‖ := by
      have h3 := ((om (q.1, s • q.2)).curryLeft).le_opNorm (0, q.2)
      rw [ContinuousAlternatingMap.norm_curryLeft] at h3
      exact h3.trans (by gcongr)
    have hB' := hB s ⟨hs.1.le, hs.2⟩
    have hp : ‖mDil s‖ ^ Fintype.card (Fin k) ≤ 1 := pow_le_one₀ (norm_nonneg _) hm
    have h4 : ‖(om (q.1, s • q.2)).curryLeft (0, q.2)‖ ≤ B * ‖q.2‖ :=
      h2.trans (by gcongr)
    have h5 : ‖(om (q.1, s • q.2)).curryLeft (0, q.2)‖ * ‖mDil s‖ ^ Fintype.card (Fin k) ≤ B * ‖q.2‖ := by
      refine le_trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) ?_
      rw [mul_one]; exact h4
    rw [mul_comm]
    exact h1.trans h5
  have := intervalIntegral.norm_integral_le_of_norm_le_const key
  simpa using this

/-! ### The gauge as a 1-form on `W` -/

/-- The regular part `A_F` of the connection (`NearPlaneData'.A`, in the product chart `(n, X)`) as a 1-form on `W`:
`(u, w) ↦ A(n, g_sXt z)(u, g_s dXt_z w)` (`lift_theta`). -/
noncomputable def endAform (P : Params) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) : EndRough 1 := fun q ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ W ℝ (0 : Fin 1)
    ((A (q.1, endX P q.2)).comp ((ContinuousLinearMap.fst ℝ E3 C2).prod
      (P.gs • (fderiv ℝ Xt q.2).comp (ContinuousLinearMap.snd ℝ E3 C2))))

/-! ### Piece (d): matching of `φ_A` with the core structure -/

/-- **Exactness of `endPsiP − endPsiL`.** The Lean `φ₁` uses `Ψ = −ξ₀^♭∧W₀`
(`CoreCorrectionParts.psiY`); the symmetric form is `Ψ = −(9ξ₀^♭W₀ − 4ξ₁^♭W₁ − 4ξ₂^♭W₂)`. On the Taub–NUT model the difference is
exact, `endPsiP − endPsiL = d(endBetaPsi)` (`∫_{S³}ξ_j^♭W_j` is
`j`-independent). Pure algebra of `ξ_j`, `θ`, `dx`, `V` (needs `L_{ξ_j}W_k = ε_{jkl}W_l` and
`dξ_j^♭∧W_j = 2vol`, both available for the model in `CoreCorrectionAux`). So `Γ` must contain `m̃ g_s⁴ β_Ψ` besides `γ_A`:
`|m̃g_s⁴β_Ψ| ≲ m̃r²`. -/
theorem endPsiDiff_exact (n : E3) (z : C2) (hz : 2 < sqNorm z) :
    extDeriv (fun q : W ↦ endBetaPsi q.2) (n, z) = endPsiP z - endPsiL z :=
  ExtGammaMatch.endPsiDiff_exact_X2 n z hz

end Approx
end EinsteinSmallDiameter
