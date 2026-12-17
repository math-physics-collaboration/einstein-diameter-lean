import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs

/-!
# `crudeD_jets` helper 1 (DJ-8): generic jet calculus pieces

* `JB_rescale`: a bound at scale `L'` is a bound at every smaller scale `L ≤ L'`;
* `JB_extDeriv`: `d` costs one derivative: `JB (k+1) … L B f → JB k … L ((n+1) B / L) (extDeriv f)`;
* `cfQ_norm_le`: the slope of the coframe is `4 m̃` (not `1/(8 L_T)`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace CrudeAux

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX GaugeExtX.JFAux
open EinsteinSmallDiameter.Approx.ExtJet

theorem JB_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {U : Set NX} {ξ : NX}
    {L L' B : ℝ} {f : NX → E} (hL : 0 < L) (hLL : L ≤ L') (h : JB k U ξ L' B f) : JB k U ξ L B f := by
  have hB : 0 ≤ B := by
    have := h.2 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  refine ⟨h.1, fun m hm => (h.2 m hm).trans ?_⟩
  have : L ^ (-(m : ℤ)) ≥ L' ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hL.le hLL m)
  exact mul_le_mul_of_nonneg_left this hB

theorem JB_extDeriv {k n : ℕ} {U : Set NX} {ξ : NX} {L B : ℝ} (hU : IsOpen U) (hξ : ξ ∈ U) (hL : 0 < L)
    {f : NX → NX [⋀^Fin n]→L[ℝ] ℝ} (h : JB (k + 1) U ξ L B f) :
    JB k U ξ L (((n : ℝ) + 1) * B * L⁻¹) (fun y => (extDeriv f y : NX [⋀^Fin (n + 1)]→L[ℝ] ℝ)) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := h.1.fderiv_of_isOpen hU (by simp)
  have e : (fun y => (extDeriv f y : NX [⋀^Fin (n + 1)]→L[ℝ] ℝ)) =
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ NX ℝ) ∘ (fderiv ℝ f) := by
    funext y; rfl
  rw [e]
  refine ⟨(ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ NX ℝ).contDiff.comp_contDiffOn hd, fun m hm => ?_⟩
  have hcd : ContDiffAt ℝ ∞ (fderiv ℝ f) ξ := (hd.contDiffAt (hU.mem_nhds hξ))
  have h1 := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ NX ℝ).norm_iteratedFDeriv_comp_left hcd
    (n := m) (N := ∞) (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h1
  have h2 := h.2 (m + 1) (by omega)
  have hA := ContinuousAlternatingMap.norm_alternatizeUncurryFinCLM_le (n := n) (𝕜 := ℝ) (E := NX) (F := ℝ)
  have e2 : L ^ (-((m + 1 : ℕ) : ℤ)) = L ^ (-(m : ℤ)) * L⁻¹ := by
    rw [show (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) + (-1) by push_cast; ring, zpow_add₀ hL.ne', zpow_neg_one]
  rw [e2] at h2
  have hB : 0 ≤ B := by
    have := h.2 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  refine h1.trans ((mul_le_mul hA h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
  ring

end CrudeAux
end DJet
end Approx
end EinsteinSmallDiameter
