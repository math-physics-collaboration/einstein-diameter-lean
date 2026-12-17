import EinsteinSmallDiameter.Existence.CoreY
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar

/-!
# Steps of the core Liouville proposition that live on `ℝᵖ × Y` or on `Y` alone

* `prodHarmonic_eq_zero`: Steps 1-2 for scalar components (`f`, `a`, `⟨νᵢ, Wⱼ⟩`) and the
  `u`-part of the core Liouville proposition for gauge pairs: a product-harmonic function with decay in `r` vanishes
  (`cylinder` applied to `u²`).
* `asd_liouville` (Steps 4-5) is `CoreAsd.asd_liouville'`.
-/

open Filter Set Bundle
open scoped Manifold ContDiff Topology InnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence
open Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- Flat Laplacian of a square on `ℝᵖ`, in coordinates: `∑ᵢ ∂ᵢ²(f²) ≥ 2 f ∑ᵢ ∂ᵢ²f`
(`Δ(f²) = 2fΔf + 2|∇f|²`). -/
theorem sum_iteratedFDeriv_sq_ge {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin p)) :
    2 * f x * ∑ i, iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] ≤
      ∑ i, iteratedFDeriv ℝ 2 (fun z => f z * f z) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  have hff : ContDiff ℝ 2 (fun z => f z * f z) := hf.mul hf
  have h := TauCeti.Manifold.laplaceBeltrami_mul (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin p)))
    hf.contMDiff hf.contMDiff x
  have e1 := TauCeti.Manifold.laplaceBeltrami_eq_laplacian hf x
  have e2 := TauCeti.Manifold.laplaceBeltrami_eq_laplacian hff x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin p) ℝ)] at e1 e2
  simp only [EuclideanSpace.basisFun_apply] at e1 e2
  have hm : (f * f) = fun z => f z * f z := rfl
  rw [hm, e2, e1] at h
  rw [h]
  have := real_inner_self_nonneg (x := TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) f x)
  nlinarith

/-- **Core Liouville proposition, Steps 1-2, scalar case.** A function on `ℝᵖ × Y`, `C²` in each variable,
jointly continuous, harmonic for the product Laplacian, with `|u| ≤ C(1+r)^δ`, `δ < 0`, vanishes.
Proof: `cylinder` with `u²` (`Δ(u²) = 2uΔu + 2|∇u|² ≥ 0` in both factors), `ω(t) = (C(1+t)^δ)²`. -/
theorem prodHarmonic_eq_zero (Y : CoreY) {p : ℕ} (u : EuclideanSpace ℝ (Fin p) → Y.ah.Y → ℝ)
    (hjoint : Continuous fun q : EuclideanSpace ℝ (Fin p) × Y.ah.Y => u q.1 q.2)
    (hux : ∀ y, ContDiff ℝ 2 (fun x => u x y)) (huy : ∀ x, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) 2 (u x))
    (hΔ : ∀ x y, prodLaplacian Y u x y = 0) {C δ : ℝ} (hδ : δ < 0)
    (hdec : ∀ x y, |u x y| ≤ C * (1 + Y.ah.r y) ^ δ) : ∀ x y, u x y = 0 := by
  set v : EuclideanSpace ℝ (Fin p) → Y.ah.Y → ℝ := fun x y => u x y * u x y with hv
  have hr1 : ∀ y, 1 ≤ 1 + Y.ah.r y := fun y => by linarith [Y.ah.r_nonneg y]
  have hpow : ∀ y, (1 + Y.ah.r y) ^ δ ≤ 1 := fun y =>
    Real.rpow_le_one_of_one_le_of_nonpos (hr1 y) hδ.le
  have hpos : ∀ y, 0 < (1 + Y.ah.r y) ^ δ := fun y =>
    Real.rpow_pos_of_pos (by linarith [hr1 y]) _
  have hsq : ∀ x y, v x y ≤ (C * (1 + Y.ah.r y) ^ δ) ^ 2 := by
    intro x y
    have h := hdec x y
    have h0 : 0 ≤ C * (1 + Y.ah.r y) ^ δ := (abs_nonneg _).trans h
    have : |u x y| ^ 2 ≤ (C * (1 + Y.ah.r y) ^ δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [hv, sq_abs, sq] using this
  have hv0 := cylinder Y v (fun x y => mul_self_nonneg _) ⟨C ^ 2, fun x y => by
      refine (hsq x y).trans ?_
      have h0 : 0 ≤ C * (1 + Y.ah.r y) ^ δ := (abs_nonneg _).trans (hdec x y)
      have hC : 0 ≤ C := by
        by_contra hc; push Not at hc
        have := mul_neg_of_neg_of_pos hc (hpos y); linarith
      rw [mul_pow]
      have : ((1 + Y.ah.r y) ^ δ) ^ 2 ≤ 1 := pow_le_one₀ (hpos y).le (hpow y)
      nlinarith [sq_nonneg C]⟩
    (hjoint.mul hjoint) (fun y => (hux y).mul (hux y)) (fun x => (huy x).mul (huy x))
    (fun x y => by
      have hX := sum_iteratedFDeriv_sq_ge (hux y) x
      have hY := TauCeti.Manifold.laplaceBeltrami_mul (I := 𝓘₄) (huy x) (huy x) y
      have hg := real_inner_self_nonneg
        (x := TauCeti.Manifold.mgradient 𝓘₄ (u x) y)
      have h0 := hΔ x y
      unfold prodLaplacian at h0 ⊢
      have hm : (u x * u x) = v x := rfl
      rw [hm] at hY
      simp only [hv] at hX hY ⊢
      have h1 := congrArg (fun t => u x y * t) h0
      simp only [mul_zero, mul_add] at h1
      linarith)
    (fun t => (C * (1 + t) ^ δ) ^ 2) ?_ hsq
  · intro x y
    have := hv0 x y
    simpa [hv] using this
  · have h1 : Tendsto (fun t : ℝ => (1 + t) ^ δ) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -δ)).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
        |>.congr (fun t => by simp)
    have := ((h1.const_mul C).pow 2)
    simpa using this


end Existence
end EinsteinSmallDiameter
