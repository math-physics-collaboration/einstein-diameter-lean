import EinsteinSmallDiameter.Assembly.Einstein

/-!
# L8: rescaling a nearly parallel 3-form by `c³`, any sign of `c`

For a positive 3-form `w = A^*φ₀` on `ℝ⁷` and a real `c ≠ 0` (either sign), `c³ w = (cA)^*φ₀` is
positive, `Θ(c³w) = c⁴ Θ(w)` and `g_{c³w} = c² g_w`. On a manifold: if `dφ = τ₀ Θ(φ)` with `τ₀ ≠ 0`,
then with `c = τ₀/4` the form `c³ φ` satisfies `d(c³φ) = 4 Θ(c³φ)` (whatever the sign of `τ₀`); its
metric is `c² g_φ`. This is how the sign of `τ₀` is normalised: for `c < 0` the frame `cA` reverses orientation, and the orientation
is part of the output of `Assembly.exists_nearlyParallelG2`.

These are copies of `Assembly.scaleEquiv`, `Assembly.isPositive_smul_cube`,
`Assembly.Theta_smul_cube` (which require `0 < c`) with `c ≠ 0`, plus the metric scaling.
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Bundle

namespace EinsteinSmallDiameter
namespace G2Export

open Existence Assembly

/-- `c • A` as a continuous linear equivalence, for `c ≠ 0` (either sign). -/
noncomputable def scaleEquivNe (A : E7 ≃L[ℝ] E7) {c : ℝ} (hc : c ≠ 0) : E7 ≃L[ℝ] E7 :=
  A.trans (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 c hc))

theorem scaleEquivNe_apply (A : E7 ≃L[ℝ] E7) {c : ℝ} (hc : c ≠ 0) (v : E7) :
    scaleEquivNe A hc v = c • A v := by
  simp [scaleEquivNe]

/-- `(cA)^*ξ = c^k A^*ξ` for a `k`-form, `c ≠ 0`. -/
theorem pullAlt_scaleEquivNe {k : ℕ} (A : E7 ≃L[ℝ] E7) {c : ℝ} (hc : c ≠ 0) (ξ : Alt k) :
    pullAlt (scaleEquivNe A hc : E7 →L[ℝ] E7) ξ = c ^ k • pullAlt (A : E7 →L[ℝ] E7) ξ := by
  ext v
  simp only [pullAlt_apply, ContinuousLinearEquiv.coe_coe, scaleEquivNe_apply]
  have := ξ.toContinuousMultilinearMap.map_smul_univ (fun _ => c) (fun i => A (v i))
  simpa using this

/-- `c³ w` is positive if `w` is, for every `c ≠ 0` (for `c < 0`, `c³w = (cA)^*φ₀` with
`det(cA) = c⁷ det A` of the opposite sign). -/
theorem isPositive_smul_cube_ne {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : c ≠ 0) :
    IsPositive (c ^ 3 • w) := by
  obtain ⟨A, rfl⟩ := hw
  exact ⟨scaleEquivNe A hc, by rw [pullAlt_scaleEquivNe]⟩

/-- `Θ(c³ w) = c⁴ Θ(w)` for positive `w` and every `c ≠ 0`. -/
theorem Theta_smul_cube_ne {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : c ≠ 0) :
    Theta (c ^ 3 • w) = c ^ 4 • Theta w := by
  obtain ⟨A, rfl⟩ := hw
  have h : c ^ 3 • pullAlt (A : E7 →L[ℝ] E7) stdPhi =
      pullAlt (scaleEquivNe A hc : E7 →L[ℝ] E7) stdPhi := by
    rw [pullAlt_scaleEquivNe]
  rw [h, Theta_eq_pullAlt, Theta_eq_pullAlt, pullAlt_scaleEquivNe]

/-- `g_{c³w} = c² g_w` for positive `w` and every `c ≠ 0`. -/
theorem formInner_smul_cube {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : c ≠ 0) (u v : E7) :
    formInner (c ^ 3 • w) u v = c ^ 2 * formInner w u v := by
  obtain ⟨A, rfl⟩ := hw
  have h : c ^ 3 • pullAlt (A : E7 →L[ℝ] E7) stdPhi =
      pullAlt (scaleEquivNe A hc : E7 →L[ℝ] E7) stdPhi := by
    rw [pullAlt_scaleEquivNe]
  rw [h, formInner_frame, formInner_frame, scaleEquivNe_apply, scaleEquivNe_apply,
    real_inner_smul_left, real_inner_smul_right]
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]

/-- **Normalisation `τ₀ = 4`.** If `φ` is positive with `dφ = τ₀ Θ(φ)`, `τ₀ ≠ 0`, then with
`c = τ₀/4` the form `c³ φ` is positive and `d(c³φ) = 4 Θ(c³φ)`. -/
theorem nearlyParallel_rescale_four (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3)
    (hpos : ∀ x, IsPositive (φ x)) {τ₀ : ℝ} (hτ : τ₀ ≠ 0)
    (heq : ∀ x, atPoint (k := 4) (TauCeti.mextDeriv φ) x = τ₀ • Theta (φ x)) :
    (∀ x, IsPositive (((τ₀ / 4) ^ 3 • φ) x)) ∧
      ∀ x, atPoint (k := 4) (TauCeti.mextDeriv ((τ₀ / 4) ^ 3 • φ)) x =
        (4 : ℝ) • Theta (((τ₀ / 4) ^ 3 • φ) x) := by
  have hc : τ₀ / 4 ≠ 0 := div_ne_zero hτ four_ne_zero
  refine ⟨fun x => isPositive_smul_cube_ne (hpos x) hc, fun x => ?_⟩
  have h1 : atPoint (k := 4) (TauCeti.mextDeriv ((τ₀ / 4) ^ 3 • φ)) x =
      (τ₀ / 4) ^ 3 • atPoint (k := 4) (TauCeti.mextDeriv φ) x := by
    rw [TauCeti.mextDeriv_smul]; rfl
  have h2 : Theta (((τ₀ / 4) ^ 3 • φ) x) = (τ₀ / 4) ^ 4 • Theta (φ x) :=
    Theta_smul_cube_ne (hpos x) hc
  rw [h1, h2, heq x, smul_smul, smul_smul]
  congr 1
  field_simp

end G2Export
end EinsteinSmallDiameter
