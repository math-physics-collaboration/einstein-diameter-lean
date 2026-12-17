import EinsteinSmallDiameter.Existence.CorePi7Aux1
import EinsteinSmallDiameter.Existence.CoreStep1HarmFrame
import EinsteinSmallDiameter.Existence.CoreTopRatioFrame

/-!
# Pointwise G₂ algebra for `u_codiff_zero'` (helper of `CoreStep1U.lean`)

`pt0_u` (at `φ₀`): `[∀u: ι_uψ₀ ∧ (∗𝖲σ + v♭∧φ₀) = 0] ⇒ σ ∧ φ₀ = 4∗v♭`;
`ptN_u`: the same at `φ_N` with `topRatio`, by transport along the adapted frame.
-/

open scoped RealInnerProductSpace ContDiff Manifold
open Module TauCeti

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1UAux

open G2 E7 CoreStep1HarmPt Construction CoreStep1Harm

variable (Y : CoreY)

/-- `ν(φ₀) = 0`: `φ₀ ∧ φ₀ = 0` (odd degree) and `η ∧ φ₀ = ∗ ν(η)♭`. -/
theorem cfaNu_phi0 : cfaNu phi0 = 0 := by
  have h := wedge_phi0_eq_star phi0
  have h0 : wedgeN (show 3 + 3 = 6 from rfl) phi0 phi0 = 0 := by
    ext w
    have := wedgeN_comm (show 3 + 3 = 6 from rfl) (show 3 + 3 = 6 from rfl) phi0 phi0 w
    norm_num at this
    have h3 : wedgeN (show 3 + 3 = 6 from rfl) phi0 phi0 w = 0 := by linarith
    rw [h3]; rfl
  rw [h0] at h
  have h2 : flat (cfaNu phi0) = 0 :=
    (LinearEquiv.map_eq_zero_iff (o7.formHodgeStar (deg7 (show 1 + 6 = 7 from rfl)))).1 h.symm
  exact CorePi7Aux1.flat_eq_zero _ h2

/-- `⟨ι_uψ₀, 𝖲σ⟩ = ⟪ν σ, u⟫` (`ι_uψ₀ ∈ Λ³₇`, `𝖲 = 1` there, `⟨ι_uψ₀, φ₀⟩ = 0`). -/
theorem inner_iota_opS (σ : Alt 3) (u : E7) :
    alternatingFormInner E7 3 (psi0.curryLeft u) (opS σ) = ⟪cfaNu σ, u⟫ := by
  have h1 : alternatingFormInner E7 3 (psi0.curryLeft u) phi0 = 0 := by
    rw [alternatingFormInner_comm, inner3_iota, cfaNu_phi0]; simp
  have h2 : alternatingFormInner E7 3 (psi0.curryLeft u) σ = ⟪cfaNu σ, u⟫ := by
    rw [alternatingFormInner_comm, inner3_iota, real_inner_comm]
  have h3 : alternatingFormInner E7 3 (psi0.curryLeft u) (pi7 σ) = ⟪cfaNu σ, u⟫ := by
    rw [cfa_pi7_eq, map_smul, inner_interior_psi0, real_inner_comm]
    simp
  unfold opS
  rw [map_add, map_add, map_neg, map_smul, map_smul, h2, h3]
  unfold pi1
  rw [map_smul, h1]
  simp
  ring

/-- **Pointwise at `φ₀`.** If `ι_uψ₀ ∧ (∗𝖲σ + v♭ ∧ φ₀) = 0` (on the standard frame) for all `u`, then
`σ ∧ φ₀ = 4 ∗ v♭` (exact flat check). -/
theorem pt0_u (σ : Alt 3) (v : E7)
    (H : ∀ u : E7, wedgeN (show 3 + 4 = 7 from rfl) (psi0.curryLeft u)
      (o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (opS σ) +
        wedgeN (show 1 + 3 = 4 from rfl) (flat v) phi0) (fun i => e i) = 0) :
    wedgeN (show 3 + 3 = 6 from rfl) σ phi0 =
      (4 : ℝ) • o7.formHodgeStar (deg7 (show 1 + 6 = 7 from rfl)) (flat v) := by
  have key : ∀ u : E7, ⟪cfaNu σ, u⟫ = 4 * ⟪v, u⟫ := by
    intro u
    have h := H u
    rw [wedgeN_add_right, wedgeN_star_top, flat_wedge_phi0_eq, wedgeN_neg_right, wedgeN_star_top,
      inner_iota_opS, inner_interior_psi0] at h
    rw [real_inner_comm v u] at h
    linarith
  have hv : cfaNu σ = (4 : ℝ) • v := by
    apply ext_inner_right ℝ
    intro u
    rw [key, inner_smul_left]; simp
  rw [wedge_phi0_eq_star, hv, CorePi7Aux1.flat_smul', map_smul]


/-- Conversion `wedge` on `Fin (3+4)` frames to `wedgeN` on `Fin 7` frames. -/
theorem wedgeN_conv34 (α : Alt 3) (β : Alt 4)
    (h : (ContinuousAlternatingMap.wedge α β : Alt (3 + 4)) (fun i : Fin (3 + 4) => E7.e i) = 0) :
    wedgeN (show 3 + 4 = 7 from rfl) α β (fun i => e i) = 0 := by
  rw [wedgeN_apply]
  have hc : ((fun i : Fin 7 => E7.e i) ∘ Fin.cast (show 3 + 4 = 7 from rfl)) =
      (fun i : Fin (3 + 4) => E7.e i) := funext fun i => congrArg E7.e (Fin.ext rfl)
  rw [hc]; exact h

set_option maxRecDepth 20000 in
/-- **Pointwise at `φ_N`** (transport of `pt0_u` by the adapted frame). If
`topRatio(ι_Zψ ∧ (∗𝖲σ + a ∧ φ_N)) = 0` for all `Z`, then `σ ∧ φ_N = 4 ∗ a`. -/
theorem ptN_u (p : E3 × Y.ah.Y) (σ : Alt 3) (a : Alt 1)
    (H : ∀ Z : E7, topRatio (phiN Y p) (ContinuousAlternatingMap.wedge ((Theta (phiN Y p)).curryLeft Z)
        (starφ (phiA Y p) three_add_four (opSφ (phiA Y p) σ) +
          (ContinuousAlternatingMap.wedge a (phiA Y p) : Alt 4))) = 0) :
    (ContinuousAlternatingMap.wedge σ (phiA Y p) : Alt 6) =
      (4 : ℝ) • starφ (phiA Y p) one_add_six a := by
  obtain ⟨v, hv⟩ := exists_flat (pullAlt (Bi Y p) a)
  have key := pt0_u (pullAlt (Bi Y p) σ) v (fun u => ?_)
  · have h := congrArg (pullAlt (Bp Y p)) key
    have e1 : pullAlt (Bp Y p) (wedgeN (show 3 + 3 = 6 from rfl) (pullAlt (Bi Y p) σ) phi0) =
        (ContinuousAlternatingMap.wedge σ (phiA Y p) : Alt 6) := by
      have : (wedgeN (show 3 + 3 = 6 from rfl) (pullAlt (Bi Y p) σ) phi0 : Alt 6) =
          ContinuousAlternatingMap.wedge (pullAlt (Bi Y p) σ) phi0 := rfl
      have hA : phiA Y p = pullAlt (Bp Y p) phi0 := phiN_eq_Bp Y p
      rw [this, pullAlt_wedge, pullAlt_pullAlt_symm, ← hA]
    rw [e1, cfa_pullAlt_smul, ← hv] at h
    exact h.trans (congrArg (fun x => (4 : ℝ) • x) (CoreFrame.starφ_phiN Y p one_add_six a).symm)
  · have h := H (Bi Y p u)
    have e := ctr_topRatio_pullAlt34 (CoreFrame.adaptedMap Y p)
      (ContinuousAlternatingMap.wedge ((Theta (phiN Y p)).curryLeft (Bi Y p u))
        (starφ (phiA Y p) three_add_four (opSφ (phiA Y p) σ) +
          (ContinuousAlternatingMap.wedge a (phiA Y p) : Alt 4)))
    rw [← CoreFrame.phiN_eq_pullAlt_adaptedMap] at e
    rw [e] at h
    have hΘ : pullAlt (Bi Y p) ((Theta (phiN Y p)).curryLeft (Bi Y p u)) = psi0.curryLeft u := by
      rw [Theta_phiN_eq_Bp, pullAlt_curryLeft]
      have : (Bp Y p) ((Bi Y p) u) = u := by simp
      rw [this, pullAlt_symm_pullAlt]
    have hX : pullAlt (Bi Y p) (starφ (phiA Y p) three_add_four (opSφ (phiA Y p) σ) +
        (ContinuousAlternatingMap.wedge a (phiA Y p) : Alt 4)) =
        o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (opS (pullAlt (Bi Y p) σ)) +
          wedgeN (show 1 + 3 = 4 from rfl) (flat v) phi0 := by
      rw [cfa_pullAlt_add, CoreFrame.starφ_phiN, (CoreFrame.transport_phiN Y p σ σ).2.2.1,
        pullAlt_symm_pullAlt, pullAlt_symm_pullAlt, pullAlt_wedge, hv, Bi_phiN]
      rfl
    have hw : pullAlt (Bi Y p) (ContinuousAlternatingMap.wedge ((Theta (phiN Y p)).curryLeft (Bi Y p u))
        (starφ (phiA Y p) three_add_four (opSφ (phiA Y p) σ) +
          (ContinuousAlternatingMap.wedge a (phiA Y p) : Alt 4)) : Alt (3 + 4)) =
        (ContinuousAlternatingMap.wedge (psi0.curryLeft u)
          (o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (opS (pullAlt (Bi Y p) σ)) +
            wedgeN (show 1 + 3 = 4 from rfl) (flat v) phi0) : Alt (3 + 4)) := by
      rw [pullAlt_wedge, hΘ, hX]
    rw [hw, neg_eq_zero] at h
    exact wedgeN_conv34 _ _ h

end CoreStep1UAux
end Existence
end EinsteinSmallDiameter
