import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd15

/-!
# Phi1RefReadingEnd16: the model parts of the readings of `ι_{ξ_m}W_k` and `ξ₀^♭` along the chart
`Tmain_{k,m,a}(w) = κ⁻¹ W_k^TN(X_m z, D ghF e_a)` and `Ξmain_a(w) = κ⁻¹ g_TN(X₀ z, D ghF e_a)` as explicit polynomials
in `x_l(w), |x(w)|⁻¹, V(ghF w), V⁻¹, θ̂_a` (`Tmain_eq`, `Xmain_eq`).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- the model part of `κ⁻¹ W_k(X_m z, D ghF e_a)`. -/
noncomputable def Tmain (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (k m : Fin 3) (a : Fin 4) (w : E4) : ℝ :=
  (2 * (x₀ + ghκ P s • ghX3 w) m * ‖x₀ + ghκ P s • ghX3 w‖⁻¹) * (if a = k.succ then 1 else 0) -
    thHat north (x₀ + ghκ P s • ghX3 w) a * rotc m k (fun j ↦ (x₀ + ghκ P s • ghX3 w) j) -
    Vfun (ghF P north x₀ ψ₀ s w) *
      (rotc m (k + 1) (fun j ↦ (x₀ + ghκ P s • ghX3 w) j) * (if a = (k + 2).succ then 1 else 0) -
        (if a = (k + 1).succ then 1 else 0) * rotc m (k + 2) (fun j ↦ (x₀ + ghκ P s • ghX3 w) j))

/-- the model part of `κ⁻¹ g_Y(X₀ z, D ghF e_a)`. -/
noncomputable def Xmain (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (a : Fin 4) (w : E4) : ℝ :=
  Vfun (ghF P north x₀ ψ₀ s w) *
      (rotc 0 0 (fun j ↦ (x₀ + ghκ P s • ghX3 w) j) * (if a = (0 : Fin 3).succ then 1 else 0) +
        rotc 0 1 (fun j ↦ (x₀ + ghκ P s • ghX3 w) j) * (if a = (1 : Fin 3).succ then 1 else 0) +
        rotc 0 2 (fun j ↦ (x₀ + ghκ P s • ghX3 w) j) * (if a = (2 : Fin 3).succ then 1 else 0)) +
    (Vfun (ghF P north x₀ ψ₀ s w))⁻¹ *
      (2 * (x₀ + ghκ P s • ghX3 w) 0 * ‖x₀ + ghκ P s • ghX3 w‖⁻¹ *
        thHat north (x₀ + ghκ P s • ghX3 w) a)

theorem rotc_congr (m k : Fin 3) {x y : Fin 3 → ℝ} (h : ∀ j, x j = y j) : rotc m k x = rotc m k y := by
  have : x = y := funext h
  rw [this]

theorem xh_ghF_eq (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (j : Fin 3) :
    xh (ghF P north x₀ ψ₀ s w) j = (x₀ + ghκ P s • ghX3 w) j := u1_ghF_xh P AH north x₀ ψ₀ s hi h w hw.le j

theorem Tmain_eq (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (k m : Fin 3) (a : Fin 4) :
    (ghκ P s)⁻¹ * WTN k (ghF P north x₀ ψ₀ s w) (CoreCorrectionAux.Xz m (ghF P north x₀ ψ₀ s w))
        (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 a)) = Tmain P north x₀ ψ₀ s k m a w := by
  have hκ := (ghκ_pos P h.1).ne'
  have hR := AH.two_lt_R₁
  have hr := h.2.1
  have hzpos : 0 < sqNorm (ghF P north x₀ ψ₀ s w) := by
    have := (ghF_sqNorm_bounds P AH north x₀ ψ₀ s hi h hw.le).1; linarith
  have hxr : ∀ j, xh (ghF P north x₀ ψ₀ s w) j = (x₀ + ghκ P s • ghX3 w) j := xh_ghF_eq P AH north x₀ ψ₀ s hi h hw
  unfold WTN Tmain
  rw [theta_Xz m _ hzpos, sqNorm_ghF P AH north x₀ ψ₀ s hi h hw.le, dx_Xz m k, dx_Xz m (k + 1), dx_Xz m (k + 2),
    ghF_theta_hat P AH north x₀ ψ₀ s hi h hw a, ghF_dx_basis P AH north x₀ ψ₀ s hi h hw a k,
    ghF_dx_basis P AH north x₀ ψ₀ s hi h hw a (k + 1), ghF_dx_basis P AH north x₀ ψ₀ s hi h hw a (k + 2),
    rotc_congr m k hxr, rotc_congr m (k + 1) hxr, rotc_congr m (k + 2) hxr, hxr m]
  field_simp

theorem Xmain_eq (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (a : Fin 4) :
    (ghκ P s)⁻¹ * gTN (ghF P north x₀ ψ₀ s w) (CoreCorrectionAux.Xz 0 (ghF P north x₀ ψ₀ s w))
        (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 a)) = Xmain P north x₀ ψ₀ s a w := by
  have hκ := (ghκ_pos P h.1).ne'
  have hR := AH.two_lt_R₁
  have hr := h.2.1
  have hzpos : 0 < sqNorm (ghF P north x₀ ψ₀ s w) := by
    have := (ghF_sqNorm_bounds P AH north x₀ ψ₀ s hi h hw.le).1; linarith
  have hxr : ∀ j, xh (ghF P north x₀ ψ₀ s w) j = (x₀ + ghκ P s • ghX3 w) j := xh_ghF_eq P AH north x₀ ψ₀ s hi h hw
  unfold gTN Xmain
  rw [Fin.sum_univ_three, theta_Xz 0 _ hzpos, sqNorm_ghF P AH north x₀ ψ₀ s hi h hw.le, dx_Xz 0 0, dx_Xz 0 1, dx_Xz 0 2,
    ghF_theta_hat P AH north x₀ ψ₀ s hi h hw a, ghF_dx_basis P AH north x₀ ψ₀ s hi h hw a 0,
    ghF_dx_basis P AH north x₀ ψ₀ s hi h hw a 1, ghF_dx_basis P AH north x₀ ψ₀ s hi h hw a 2,
    rotc_congr 0 0 hxr, rotc_congr 0 1 hxr, rotc_congr 0 2 hxr, hxr 0]
  field_simp

end Phi1RR2
end Approx
end EinsteinSmallDiameter
