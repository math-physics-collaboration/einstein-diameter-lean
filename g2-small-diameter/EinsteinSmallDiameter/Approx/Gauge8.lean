import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux2
import EinsteinSmallDiameter.Approx.EndModel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The radial gauge bound in the near-plane chart (shared with `ExtGamma*`)

Radial gauge lemma: in the radial gauge `θ̃ = θ_A + A_ext`, `A_ext = K(G_ext)`, `|A_ext| ≤ C m̃ L_T`.
In the Lean data the whole regular part of the connection, `θ_lin + A_ext`, is `I.N.A F` (field `A` of
`NearPlaneData'`; `lift_theta`: `lift^*θ̃ = g_s θ_model + A(n, g_sX)(v₁, g_s dX)`), so the bound is for `I.N.A`.

Norms: `u ∈ E3` is a tangent vector of the Heisenberg coordinates `n`, measured by the left-invariant coframe
`λ¹ = L_T(du¹ − n²du³), λ² = L₂du², λ³ = L₃du³` (`lamNormE`), `v ∈ E3` is a tangent vector in the transverse
coordinates `X` (real lengths). The bound is only claimed for `‖X‖ < 2r_c = r₁ = L_T/4` (`A` is smooth only on the
open ball `‖X‖ < r₁`, so it is false on the sphere `‖X‖ = r₁`; `CoreCover` points have `g_s r_Y < r₁`).

`gauge8_bound`: `|A_F(n,X)(u,v)| ≤ C m̃ L_T (|λ(u)|₁ + ‖v‖)` for `N ≥ N₀`, uniformly in `F, n, X, u, v`
(note `m̃ L_T = L_T²/(2L₂²) ≤ 1/32`, `L₂ ≥ 4L_T`; so `|A| ≤ C(|λ(u)|₁ + ‖v‖)` follows, `gauge8_bound_weak`).

Sub-lemmas: oddness of `A`, `dA = chartF^*F + 2g_sΩ` for a
given `NearPlaneData'`, `A = K(dA)`, the uniform bound of the smooth part of the curvature.
-/

open scoped ContDiff Manifold Topology
open Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx
namespace Gauge8

open Construction Nil

variable {Is : ℕ → ConstructionInput}

/-- The `ℓ¹`-norm of the left-invariant coframe `(λ¹, λ², λ³)` at `n` on a tangent vector `u` of `N` (coordinates `n`). -/
noncomputable def lamNormE (P : Params) (n u : E3) : ℝ :=
  |P.LT * (u 0 - n 1 * u 2)| + |P.L2 * u 1| + |P.L3 * u 2|

/-- **`A = K(dA)` (radial homotopy formula; sub-lemma 3).** A smooth `A` on `{‖X‖ < r}` with `A(n,X)(0,X) = 0`, `A(n,0)(u,0) = 0` and
`dA = G` (`fderiv A p u v − fderiv A p v u = G p u v`) is the radial primitive `A(n,X)(w) = ∫₀¹ G(n,tX)((0,X),(w₁,tw₂)) dt`
(`NPD6.primA`; `A = K(dA)`). -/
theorem gauge8_K (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (G : E3 × E3 → E3 × E3 → E3 × E3 → ℝ) (r : ℝ)
    (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < r})
    (hrad : ∀ n X, ‖X‖ < r → A (n, X) (0, X) = 0)
    (h0 : ∀ n u, A (n, 0) (u, 0) = 0)
    (hd : ∀ p : E3 × E3, ‖p.2‖ < r → ∀ u v, fderiv ℝ A p u v - fderiv ℝ A p v u = G p u v)
    (hG : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < r → ContinuousOn (fun t : ℝ => G (n, t • X) (0, X) (w.1, t • w.2)) (Set.Icc 0 1))
    (n X : E3) (hX : ‖X‖ < r) (w : E3 × E3) :
    A (n, X) w = ∫ t in (0:ℝ)..1, G (n, t • X) (0, X) (w.1, t • w.2) := by
  have hopen : IsOpen {p : E3 × E3 | ‖p.2‖ < r} := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hdiff : ∀ p : E3 × E3, ‖p.2‖ < r → DifferentiableAt ℝ A p := fun p hp =>
    (hA.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hp)
  have hnorm : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → ‖t • X‖ < r ∨ r ≤ 0 := by
    intro t ht
    left
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg X, ht.1, ht.2]
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hX
  have hin : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → ‖t • X‖ < r := by
    intro t ht
    rcases hnorm t ht with h | h
    · exact h
    · linarith
  -- the function φ
  set φ : ℝ → ℝ := fun t => A (n, t • X) (w.1, t • w.2) with hφ
  have hcont : ContinuousOn φ (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => A (n, t • X)) (Set.Icc 0 1) := by
      refine hA.continuousOn.comp (by fun_prop) (fun t ht => ?_)
      exact hin t ht
    exact h1.clm_apply (by fun_prop)
  have hderiv : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt φ (G (n, t • X) (0, X) (w.1, t • w.2)) t := by
    intro t ht
    have htp : 0 < t := ht.1
    have hp : ‖(n, t • X).2‖ < r := hin t ⟨ht.1.le, ht.2.le⟩
    set p : E3 × E3 := (n, t • X) with hpdef
    have hAd : HasFDerivAt A (fderiv ℝ A p) p := (hdiff p hp).hasFDerivAt
    have hγ : HasDerivAt (fun s : ℝ => ((n, s • X) : E3 × E3)) ((0, X) : E3 × E3) t := by
      refine HasDerivAt.prodMk (hasDerivAt_const t n) ?_
      simpa using (hasDerivAt_id t).smul_const X
    have h1 : HasDerivAt (fun s : ℝ => A (n, s • X)) (fderiv ℝ A p (0, X)) t := hAd.comp_hasDerivAt t hγ
    have hδ : HasDerivAt (fun s : ℝ => ((w.1, s • w.2) : E3 × E3)) ((0, w.2) : E3 × E3) t := by
      refine HasDerivAt.prodMk (hasDerivAt_const t w.1) ?_
      simpa using (hasDerivAt_id t).smul_const w.2
    have h2 := h1.clm_apply hδ
    -- the radial identity differentiated along δ
    have hδ' : (w.1, t • w.2) = ((w.1, t • w.2) : E3 × E3) := rfl
    have hrho : HasDerivAt (fun s : ℝ => A (n + s • w.1, t • X + s • (t • w.2)) (0, t • X + s • (t • w.2)))
        0 0 := by
      have hz : (fun s : ℝ => A (n + s • w.1, t • X + s • (t • w.2)) (0, t • X + s • (t • w.2))) =ᶠ[nhds 0]
          fun _ => (0:ℝ) := by
        have hc : Continuous fun s : ℝ => ‖(t • X + s • (t • w.2))‖ := by fun_prop
        have hlt : ∀ᶠ s in nhds (0:ℝ), ‖(t • X + s • (t • w.2))‖ < r := by
          have := hc.continuousAt (x := 0)
          refine this.eventually (gt_mem_nhds ?_)
          simpa using hp
        filter_upwards [hlt] with s hs
        exact hrad _ _ hs
      exact (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hz
    have hpath : HasDerivAt (fun s : ℝ => ((n + s • w.1, t • X + s • (t • w.2)) : E3 × E3))
        ((w.1, t • w.2) : E3 × E3) 0 := by
      refine HasDerivAt.prodMk ?_ ?_
      · simpa using (hasDerivAt_id (0:ℝ)).smul_const w.1 |>.const_add n
      · simpa using (hasDerivAt_id (0:ℝ)).smul_const (t • w.2) |>.const_add (t • X)
    have hAd0 : HasFDerivAt A (fderiv ℝ A p) (n + (0:ℝ) • w.1, t • X + (0:ℝ) • (t • w.2)) := by simpa [hpdef] using hAd
    have hv : HasDerivAt (fun s : ℝ => ((0, t • X + s • (t • w.2)) : E3 × E3))
        ((0, t • w.2) : E3 × E3) 0 := by
      refine HasDerivAt.prodMk (hasDerivAt_const _ _) ?_
      simpa using (hasDerivAt_id (0:ℝ)).smul_const (t • w.2) |>.const_add (t • X)
    have hAp := (hAd0.comp_hasDerivAt (0:ℝ) hpath)
    have h3 := hAp.clm_apply hv
    have h4 := h3.unique hrho
    simp only [zero_smul, add_zero] at h4
    -- h4 : fderiv A p (w.1, t•w.2) (0, t•X) + A p (0, t•w.2) = 0
    have h5 : fderiv ℝ A p (w.1, t • w.2) (0, X) = - A p (0, w.2) := by
      have e1 : ((0:E3), t • X) = t • ((0:E3), X) := by simp
      have e2 : ((0:E3), t • w.2) = t • ((0:E3), w.2) := by simp
      rw [e1, e2, map_smul, map_smul] at h4
      have : t * (fderiv ℝ A p (w.1, t • w.2) (0, X) + A p (0, w.2)) = 0 := by
        simpa [smul_eq_mul, mul_add] using h4
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h htp.ne'
      · linarith
    have h6 := hd p hp (0, X) (w.1, t • w.2)
    have e : G (n, t • X) (0, X) (w.1, t • w.2) = fderiv ℝ A p (0, X) (w.1, t • w.2) + A p (0, w.2) := by
      rw [← h6, h5]; ring
    rw [e]
    simpa [hφ] using h2
  have hint : IntervalIntegrable (fun t : ℝ => G (n, t • X) (0, X) (w.1, t • w.2)) volume 0 1 :=
    (hG n X w hX).intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by norm_num : (0:ℝ) ≤ 1) hcont
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hint
  rw [hftc]
  simp [hφ, h0]


/-- **Frame bound of `G = dA` gives a bound of `A`.** If `|G p a b| ≤ C_G ν(a) ν(b)` with `ν(u,v) = |λ(u)|₁ + ‖v‖`
(frame norm at `p = (n, Y)`, `λ` depends on `n` only) on `‖Y‖ < r`, then `|A(n,X)(u,v)| ≤ C_G ‖X‖ (|λ(u)|₁ + ‖v‖)`
(`|K G| ≤ r sup|G|`). With `‖X‖ < L_T/4` and `C_G ≤ C m̃` this is `gauge8_bound`. -/
theorem gauge8_of_G (P : Params) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (G : E3 × E3 → E3 × E3 → E3 × E3 → ℝ) (r CG : ℝ)
    (hCG : 0 ≤ CG)
    (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < r})
    (hrad : ∀ n X, ‖X‖ < r → A (n, X) (0, X) = 0)
    (h0 : ∀ n u, A (n, 0) (u, 0) = 0)
    (hd : ∀ p : E3 × E3, ‖p.2‖ < r → ∀ u v, fderiv ℝ A p u v - fderiv ℝ A p v u = G p u v)
    (hG : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < r →
      ContinuousOn (fun t : ℝ => G (n, t • X) (0, X) (w.1, t • w.2)) (Set.Icc 0 1))
    (hGb : ∀ (p a b : E3 × E3), ‖p.2‖ < r →
      |G p a b| ≤ CG * (lamNormE P p.1 a.1 + ‖a.2‖) * (lamNormE P p.1 b.1 + ‖b.2‖))
    (n X u v : E3) (hX : ‖X‖ < r) :
    |A (n, X) (u, v)| ≤ CG * ‖X‖ * (lamNormE P n u + ‖v‖) := by
  have hK := gauge8_K A G r hA hrad h0 hd hG n X hX (u, v)
  have hlam0 : lamNormE P n (0 : E3) = 0 := by simp [lamNormE]
  have hlam : 0 ≤ lamNormE P n u := by
    unfold lamNormE
    have := abs_nonneg (P.LT * (u 0 - n 1 * u 2))
    have := abs_nonneg (P.L2 * u 1)
    have := abs_nonneg (P.L3 * u 2)
    linarith
  have hnv := norm_nonneg v
  have hnX := norm_nonneg X
  rw [hK]
  have hle : ∀ t ∈ Set.uIoc (0:ℝ) 1, ‖G (n, t • X) (0, X) (u, t • v)‖ ≤ CG * ‖X‖ * (lamNormE P n u + ‖v‖) := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num)] at ht
    have hp : ‖(n, t • X).2‖ < r := by
      show ‖t • X‖ < r
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
      nlinarith [ht.2]
    have := hGb (n, t • X) (0, X) (u, t • v) hp
    rw [Real.norm_eq_abs]
    refine this.trans ?_
    simp only [hlam0, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
    have h1 : t * ‖v‖ ≤ ‖v‖ := by nlinarith [ht.2]
    have h2 : lamNormE P n u + t * ‖v‖ ≤ lamNormE P n u + ‖v‖ := by linarith
    calc CG * ‖X‖ * (lamNormE P n u + t * ‖v‖) ≤ CG * ‖X‖ * (lamNormE P n u + ‖v‖) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hCG hnX)
      _ = _ := rfl
  have := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simpa [Real.norm_eq_abs] using this


/- `gauge8_bound` and `gauge8_bound_weak` are in `Gauge8Final.lean` (they need `GlocBound*`, which import this file). -/

/-- `m̃ L_T ≤ 1/32` (from `L₂, L₃ ≥ 4L_T`). -/
theorem mt_mul_LT_le (P : Params) : Scales.mt P * P.LT ≤ 1 / 32 := by
  have h2 := P.L2_ge
  have h3 := P.L3_ge
  have hT := P.LT_pos
  have h2p := P.L2_pos
  have h3p := P.L3_pos
  unfold Scales.mt
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul h2 h3 (by positivity) (by positivity)]

end Gauge8
end Approx
end EinsteinSmallDiameter
