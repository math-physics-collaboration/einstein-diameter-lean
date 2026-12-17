import EinsteinSmallDiameter.Existence.CorePi7Aux2
import EinsteinSmallDiameter.Existence.CorePi7Aux1

open scoped ContDiff Manifold Topology RealInnerProductSpace
open Set Bundle

/-!
# Transport to `φ_N` of the `Λ²₁₄` identities (helper of `CorePi7.lean`)

`star_eq_wedge_pt` (`∗ϑ = -ϑ ∧ φ_N` if `ϑ ∧ ψ_N = 0`) and `curl_of_inner_pt`
(`⟨ι_Zφ_N, ∗(ϑ ∧ φ_N)⟩ = 0 ∀Z ⇒ ϑ ∧ ψ_N = 0`), from the `φ₀` identities of `CorePi7Aux2`
through `Ξ_p = adaptedMap` (as `CoreStep1HarmFrame.gauge_pointwise`).
-/

namespace EinsteinSmallDiameter
namespace Existence
namespace CorePi7Aux3
open Construction G2 E7 CoreStep1HarmPt CoreFrame CorePi7Aux1 CorePi7Aux2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-! ### Transport to `φ_N` -/

variable (Y : CoreY)

theorem star_eq_wedge_pt (p : E3 × Y.ah.Y) (ϑ : Alt 2) (hkl : 2 + 5 = Module.finrank ℝ E7)
    (h : ContinuousAlternatingMap.wedge ϑ (Theta (phiN Y p)) = 0) :
    starφ (phiN Y p) hkl ϑ = (-1 : ℝ) • ContinuousAlternatingMap.wedge ϑ (phiN Y p) := by
  set Ξ : E7 →L[ℝ] E7 := (adaptedMap Y p : E7 →L[ℝ] E7) with hΞ
  set B : E7 →L[ℝ] E7 := ((adaptedMap Y p).symm : E7 →L[ℝ] E7) with hB
  have e1 : ϑ = pullAlt Ξ (pullAlt B ϑ) := (pullAlt_pullAlt_symm _ _).symm
  have e2 : phiN Y p = pullAlt Ξ phi0 := by rw [phiN_eq_pullAlt_adaptedMap Y p, stdPhi_eq_phi0]
  have e3 : Theta (phiN Y p) = pullAlt Ξ psi0 := by rw [Theta_phiN, stdPsi_eq_psi0]
  have h' : wedgeN (show 2 + 4 = 6 from rfl) (pullAlt B ϑ) psi0 = 0 := by
    apply pullAlt_eq_zero_iff (adaptedMap Y p)
    have : ContinuousAlternatingMap.wedge ϑ (Theta (phiN Y p)) =
        pullAlt Ξ (ContinuousAlternatingMap.wedge (pullAlt B ϑ) psi0 : Alt (2 + 4)) := by
      rw [pullAlt_wedge', ← e1, ← e3]
    rw [this] at h
    exact h
  have h2 := star_eq_neg_wedge_phi0 _ h'
  rw [starφ_phiN, h2, cfa_pullAlt_neg]
  conv_rhs => rw [e1, e2]
  rw [← pullAlt_wedge' Ξ]
  have key : ∀ x : Alt 5, -x = (-1 : ℝ) • x := fun x => (neg_one_smul ℝ x).symm
  have h3 : (wedgeN (show 2 + 3 = 5 from rfl) (pullAlt B ϑ) phi0 : Alt 5) =
      ContinuousAlternatingMap.wedge (pullAlt B ϑ) phi0 := rfl
  rw [key, h3]

theorem altInner2_pullAlt_iso' (A : E7 ≃L[ℝ] E7) (hA : ∀ v, ‖A v‖ = ‖v‖) (η ζ : Alt 2) :
    altInner2 (pullAlt (A : E7 →L[ℝ] E7) η) (pullAlt (A : E7 →L[ℝ] E7) ζ) = altInner2 η ζ := by
  rw [altInner2_eq_formInner, altInner2_eq_formInner]
  let L : E7 ≃ₗᵢ[ℝ] E7 := { A.toLinearEquiv with norm_map' := hA }
  rw [TauCeti.alternatingFormInner_eq_sum eb, TauCeti.alternatingFormInner_eq_sum (eb.map L)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : (eb.map L : Fin 7 → E7) ∘ Set.powersetCard.ofFinEmbEquiv.symm s =
    (A : E7 →L[ℝ] E7) ∘ (eb ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
    funext i; simp [L]
  rw [this]
  rfl

theorem inner2φ_phiN' (p : E3 × Y.ah.Y) (x y : Alt 2) :
    inner2φ (phiN Y p) x y = altInner2 (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x)
      (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) y) := by
  unfold inner2φ
  rw [phiN_eq_pullAlt_adaptedMap Y p]
  exact cfa_in_eq altInner2 (fun U hU x y =>
      altInner2_pullAlt_iso' U (norm_apply_of_pullAlt_phi0 U hU) x y) (adaptedMap Y p) x y

theorem pullAlt_curryLeft' {k : ℕ} (B : E7 →L[ℝ] E7) (f : Alt (k + 1)) (Z : E7) :
    (pullAlt B f).curryLeft Z = pullAlt B (f.curryLeft (B Z)) := by
  ext v
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, pullAlt_apply]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem curl_of_inner_pt (p : E3 × Y.ah.Y) (ϑ : Alt 2)
    (h : ∀ Z, inner2φ (phiN Y p) ((phiN Y p).curryLeft Z)
      (starφ (phiN Y p) five_add_two (ContinuousAlternatingMap.wedge ϑ (phiN Y p)))= 0) :
    ContinuousAlternatingMap.wedge ϑ (Theta (phiN Y p)) = 0 := by
  set Ξ : E7 →L[ℝ] E7 := (adaptedMap Y p : E7 →L[ℝ] E7) with hΞ
  set B : E7 →L[ℝ] E7 := ((adaptedMap Y p).symm : E7 →L[ℝ] E7) with hB
  have e1 : ϑ = pullAlt Ξ (pullAlt B ϑ) := (pullAlt_pullAlt_symm _ _).symm
  have e2 : phiN Y p = pullAlt Ξ phi0 := by rw [phiN_eq_pullAlt_adaptedMap Y p, stdPhi_eq_phi0]
  have e3 : Theta (phiN Y p) = pullAlt Ξ psi0 := by rw [Theta_phiN, stdPsi_eq_psi0]
  have key : wedgeN (show 2 + 4 = 6 from rfl) (pullAlt B ϑ) psi0 = 0 := by
    refine wedge_psi0_zero_of_inner _ (fun u => ?_)
    have h1 := h (B u)
    rw [inner2φ_phiN', starφ_phiN, pullAlt_symm_pullAlt] at h1
    have hc : pullAlt B ((phiN Y p).curryLeft (B u)) = phi0.curryLeft u := by
      rw [e2, pullAlt_curryLeft']
      have hu : Ξ (B u) = u := by simp [hΞ, hB]
      rw [hu]
      exact pullAlt_symm_pullAlt (adaptedMap Y p) _
    have hB' : pullAlt B (phiN Y p) = phi0 := by
      rw [e2]; exact pullAlt_symm_pullAlt (adaptedMap Y p) _
    have hw : pullAlt B (ContinuousAlternatingMap.wedge ϑ (phiN Y p) : Alt (2 + 3)) =
        wedgeN (show 2 + 3 = 5 from rfl) (pullAlt B ϑ) phi0 := by
      have hB'' : pullAlt B (pullAlt Ξ phi0) = phi0 := pullAlt_symm_pullAlt (adaptedMap Y p) _
      rw [e2, pullAlt_wedge', hB'']; rfl
    rw [hc, hw, altInner2_eq_formInner] at h1
    exact h1
  conv_lhs => rw [e1, e3]
  rw [← pullAlt_wedge' Ξ]
  have : (ContinuousAlternatingMap.wedge (pullAlt B ϑ) psi0 : Alt (2 + 4)) = 0 := key
  rw [this]
  ext v; rfl

end CorePi7Aux3
end Existence
end EinsteinSmallDiameter
