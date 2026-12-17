import EinsteinSmallDiameter.Existence.CoreStep1HarmPt
import EinsteinSmallDiameter.Existence.CoreStep1

/-!
# Transport of the `φ₀` identities to `φ_N` for `fN_codiff_zero'`

At `p = (x, y)` let `Ξ_p = adaptedMap` with
`φ_N = Ξ_p^*φ₀` (`CoreFrame.phiN_eq_pullAlt_adaptedMap`); every frame-defined operator at `φ_N` is the
standard one conjugated by `Ξ_p` (`CoreFrame.transport_phiN`, `starφ_phiN`). Here: the one-form
`alphaPt p ζ = -(1/4) ∗(ζ ∧ φ_N)` of the `Λ³₇` part, `∗𝖲ζ`, `∗𝖳ζ` in terms of `∗ζ`, `f`, `α`
(`star_opSφ`, `star_opTφ`), and the gauge algebra `gauge_pointwise`
(`⟨ι_Zφ, ∗((14/9) a∧ψ + 2 ω∧φ)⟩ = 0 ∀Z ⇒ (14/3)∗a + 4 ω∧ψ = 0`, `ψ = Θ(φ_N)`).
-/

open scoped ContDiff Manifold Topology
open Set

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1Harm

open Construction G2 CoreStep1HarmPt

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable (Y : CoreY)

/-- `φ_N(p)` as an element of `Alt 3 = Λ³(ℝ⁷)*` (the tangent space of `ℝ³ × Y` is `ℝ⁷` by definition). -/
noncomputable abbrev phiA (p : E3 × Y.ah.Y) : Alt 3 := phiN Y p

/-- The one-form `α_p(ζ) = -(1/4) ∗_{φ_N}(ζ ∧ φ_N)` of a three-form `ζ` at `p` (`π₇ζ = ∗^{-1}(α∧φ)`,
i.e. `∗π₇ζ = α ∧ φ_N`). -/
noncomputable def alphaPt (p : E3 × Y.ah.Y) (ζ : Alt 3) : Alt 1 :=
  (-(1 / 4 : ℝ)) • starφ (phiN Y p) (deg7 (show 6 + 1 = 7 from rfl))
    (ContinuousAlternatingMap.wedge ζ (phiA Y p) : Alt 6)

/-- `B = Ξ_p` as a continuous linear map. -/
noncomputable abbrev Bp (p : E3 × Y.ah.Y) : E7 →L[ℝ] E7 := (CoreFrame.adaptedMap Y p : E7 ≃L[ℝ] E7)

/-- `B⁻¹ = Ξ_p⁻¹`. -/
noncomputable abbrev Bi (p : E3 × Y.ah.Y) : E7 →L[ℝ] E7 := ((CoreFrame.adaptedMap Y p).symm : E7 ≃L[ℝ] E7)

theorem pullAlt_wedge {k l : ℕ} (B : E7 →L[ℝ] E7) (x : Alt k) (y : Alt l) :
    pullAlt B (ContinuousAlternatingMap.wedge x y : Alt (k + l)) =
      ContinuousAlternatingMap.wedge (pullAlt B x) (pullAlt B y) :=
  (ContinuousAlternatingMap.wedge_compContinuousLinearMap B x y).symm

theorem phiN_eq_Bp (p : E3 × Y.ah.Y) : phiN Y p = pullAlt (Bp Y p) phi0 := by
  rw [CoreFrame.phiN_eq_pullAlt_adaptedMap Y p, stdPhi_eq_phi0]

theorem Theta_phiN_eq_Bp (p : E3 × Y.ah.Y) : Theta (phiN Y p) = pullAlt (Bp Y p) psi0 := by
  rw [CoreFrame.Theta_phiN Y p, stdPsi_eq_psi0]

theorem Bi_phiN (p : E3 × Y.ah.Y) : pullAlt (Bi Y p) (phiN Y p) = phi0 := by
  rw [phiN_eq_Bp, pullAlt_symm_pullAlt]

/-- `α_p(ζ) = A^* α₀(A⁻¹^* ζ)`. -/
theorem alphaPt_eq (p : E3 × Y.ah.Y) (ζ : Alt 3) :
    alphaPt Y p ζ = pullAlt (Bp Y p) (alpha0 (pullAlt (Bi Y p) ζ)) := by
  unfold alphaPt alpha0
  have h : pullAlt (Bi Y p) (ContinuousAlternatingMap.wedge ζ (phiA Y p) : Alt 6) =
      wedgeN (show 3 + 3 = 6 from rfl) (pullAlt (Bi Y p) ζ) phi0 := by
    rw [pullAlt_wedge, phiA, Bi_phiN]; rfl
  rw [CoreFrame.starφ_phiN, cfa_pullAlt_smul, h]

/-- `∗𝖲ζ` at `φ_N`. -/
theorem star_opSφ (p : E3 × Y.ah.Y) (ζ : Alt 3) :
    starφ (phiN Y p) (deg7 (show 3 + 4 = 7 from rfl)) (opSφ (phiN Y p) ζ) =
      -starφ (phiN Y p) (deg7 (show 3 + 4 = 7 from rfl)) ζ +
        (7 / 3 * (inner3φ (phiN Y p) ζ (phiN Y p) / 7) : ℝ) • Theta (phiN Y p) +
        (2 : ℝ) • ContinuousAlternatingMap.wedge (alphaPt Y p ζ) (phiA Y p) := by
  have T := star_opS_phi0 (pullAlt (Bi Y p) ζ)
  have hw : (ContinuousAlternatingMap.wedge (alphaPt Y p ζ) (phiA Y p) : Alt 4) =
      pullAlt (Bp Y p) (wedgeN (show 1 + 3 = 4 from rfl) (alpha0 (pullAlt (Bi Y p) ζ)) phi0) := by
    rw [alphaPt_eq, phiA, phiN_eq_Bp, ← pullAlt_wedge]; rfl
  have hi : inner3φ (phiN Y p) ζ (phiN Y p) = altInner3 (pullAlt (Bi Y p) ζ) phi0 := by
    rw [(CoreFrame.transport_phiN Y p ζ (phiN Y p)).2.2.2.2]
    have := Bi_phiN Y p
    rw [this]
  rw [CoreFrame.starφ_phiN, (CoreFrame.transport_phiN Y p ζ ζ).2.2.1, pullAlt_symm_pullAlt, T,
    cfa_pullAlt_add, cfa_pullAlt_add, cfa_pullAlt_neg, cfa_pullAlt_smul, cfa_pullAlt_smul,
    CoreFrame.starφ_phiN Y p (deg7 (show 3 + 4 = 7 from rfl)) ζ, hw, hi, Theta_phiN_eq_Bp]

theorem altInner2_pullAlt_of_isometry (A : E7 ≃L[ℝ] E7) (hA : ∀ v, ‖A v‖ = ‖v‖) (η ζ : Alt 2) :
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

theorem inner2φ_phiN (p : E3 × Y.ah.Y) (x y : Alt 2) :
    inner2φ (phiN Y p) x y = altInner2 (pullAlt (Bi Y p) x) (pullAlt (Bi Y p) y) := by
  unfold inner2φ
  rw [CoreFrame.phiN_eq_pullAlt_adaptedMap Y p]
  exact cfa_in_eq altInner2 (fun U hU x y =>
      altInner2_pullAlt_of_isometry U (norm_apply_of_pullAlt_phi0 U hU) x y) (CoreFrame.adaptedMap Y p) x y

theorem pullAlt_curryLeft {k : ℕ} (B : E7 →L[ℝ] E7) (f : Alt (k + 1)) (Z : E7) :
    (pullAlt B f).curryLeft Z = pullAlt B (f.curryLeft (B Z)) := by
  ext v
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, pullAlt_apply]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp


theorem Bi_Theta (p : E3 × Y.ah.Y) : pullAlt (Bi Y p) (Theta (phiN Y p)) = psi0 := by
  rw [Theta_phiN_eq_Bp, pullAlt_symm_pullAlt]

theorem pullAlt_sub_aux {k : ℕ} (B : E7 →L[ℝ] E7) (a b : Alt k) :
    pullAlt B (a - b) = pullAlt B a - pullAlt B b := by ext v; rfl

/-- `∗𝖳ζ` at `φ_N`. -/
theorem star_opTφ (p : E3 × Y.ah.Y) (ζ : Alt 3) :
    starφ (phiN Y p) (deg7 (show 3 + 4 = 7 from rfl)) (opTφ (phiN Y p) ζ) =
      starφ (phiN Y p) (deg7 (show 3 + 4 = 7 from rfl)) ζ -
        (7 / 9 * (inner3φ (phiN Y p) ζ (phiN Y p) / 7) : ℝ) • Theta (phiN Y p) := by
  have T := star_opT_phi0 (pullAlt (Bi Y p) ζ)
  have hi : inner3φ (phiN Y p) ζ (phiN Y p) = altInner3 (pullAlt (Bi Y p) ζ) phi0 := by
    rw [(CoreFrame.transport_phiN Y p ζ (phiN Y p)).2.2.2.2]
    have := Bi_phiN Y p
    rw [this]
  rw [CoreFrame.starφ_phiN, (CoreFrame.transport_phiN Y p ζ ζ).2.2.2.1, pullAlt_symm_pullAlt, T,
    pullAlt_sub_aux, cfa_pullAlt_smul,
    CoreFrame.starφ_phiN Y p (deg7 (show 3 + 4 = 7 from rfl)) ζ, hi, Theta_phiN_eq_Bp]

/-- **The gauge algebra at `φ_N`.** -/
theorem gauge_pointwise (p : E3 × Y.ah.Y) (a : Alt 1) (om : Alt 2)
    (H : ∀ Z : E7, inner2φ (phiN Y p) ((phiA Y p).curryLeft Z)
      (starφ (phiN Y p) (deg7 (show 5 + 2 = 7 from rfl))
        ((14 / 9 : ℝ) • (ContinuousAlternatingMap.wedge a (Theta (phiN Y p)) : Alt 5) +
          (2 : ℝ) • (ContinuousAlternatingMap.wedge om (phiA Y p) : Alt 5))) = 0) :
    (14 / 3 : ℝ) • starφ (phiN Y p) (deg7 (show 1 + 6 = 7 from rfl)) a +
      (4 : ℝ) • (ContinuousAlternatingMap.wedge om (Theta (phiN Y p)) : Alt 6) = 0 := by
  have hXi : pullAlt (Bi Y p) ((14 / 9 : ℝ) • (ContinuousAlternatingMap.wedge a (Theta (phiN Y p)) : Alt 5) +
          (2 : ℝ) • (ContinuousAlternatingMap.wedge om (phiA Y p) : Alt 5)) =
      (14 / 9 : ℝ) • wedgeN (show 1 + 4 = 5 from rfl) (pullAlt (Bi Y p) a) psi0 +
        (2 : ℝ) • wedgeN (show 2 + 3 = 5 from rfl) (pullAlt (Bi Y p) om) phi0 := by
    rw [cfa_pullAlt_add, cfa_pullAlt_smul, cfa_pullAlt_smul, pullAlt_wedge, pullAlt_wedge, Bi_Theta,
      phiA, Bi_phiN]
    rfl
  have key := gauge_algebra (pullAlt (Bi Y p) a) (pullAlt (Bi Y p) om) (fun u => ?_)
  · have h := congrArg (pullAlt (Bp Y p)) key
    rw [cfa_pullAlt_add, cfa_pullAlt_smul, cfa_pullAlt_smul] at h
    have h0 : pullAlt (Bp Y p) (0 : Alt 6) = 0 := by ext v; rfl
    rw [h0] at h
    have e1 : pullAlt (Bp Y p) (o7.formHodgeStar (deg7 (show 1 + 6 = 7 from rfl)) (pullAlt (Bi Y p) a)) =
        starφ (phiN Y p) (deg7 (show 1 + 6 = 7 from rfl)) a := by
      rw [CoreFrame.starφ_phiN]
    have e2 : pullAlt (Bp Y p) (wedgeN (show 2 + 4 = 6 from rfl) (pullAlt (Bi Y p) om) psi0) =
        (ContinuousAlternatingMap.wedge om (Theta (phiN Y p)) : Alt 6) := by
      have : (wedgeN (show 2 + 4 = 6 from rfl) (pullAlt (Bi Y p) om) psi0 : Alt 6) =
          ContinuousAlternatingMap.wedge (pullAlt (Bi Y p) om) psi0 := rfl
      rw [this, ← Bi_Theta Y p, ← pullAlt_wedge, pullAlt_pullAlt_symm]
    rw [e1, e2] at h
    exact h
  · have h := H (Bi Y p u)
    rw [inner2φ_phiN, CoreFrame.starφ_phiN, pullAlt_symm_pullAlt, hXi] at h
    have hc : pullAlt (Bi Y p) ((phiA Y p).curryLeft (Bi Y p u)) = phi0.curryLeft u := by
      rw [phiA, phiN_eq_Bp, pullAlt_curryLeft]
      have : (Bp Y p) ((Bi Y p) u) = u := by simp
      rw [this, pullAlt_symm_pullAlt]
    rw [hc, altInner2_eq_formInner] at h
    exact h

end CoreStep1Harm
end Existence
end EinsteinSmallDiameter
