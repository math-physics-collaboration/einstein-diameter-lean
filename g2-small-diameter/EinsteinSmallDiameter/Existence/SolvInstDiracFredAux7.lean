import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux6
import EinsteinSmallDiameter.Existence.CoreStep1HarmPt
import EinsteinSmallDiameter.Existence.CoreFrameAux
import EinsteinSmallDiameter.Existence.G2Projections
import EinsteinSmallDiameter.Existence.G2Frame

/-!
# `index_nonneg_dirac1`, auxiliary file 7: pointwise algebra `φ ∧ ι_Vψ = -4 ⋆V♭`

At the standard form (`phi0_wedge_iota`): `φ₀ ∧ ι_uψ₀ = -4 ⋆₀ u♭` (from `wedge_phi0_eq_star`,
`ν(ι_uψ₀) = 4u`); for a positive `w` with frame `A` (`wedge_curry_Theta`):
`w ∧ ι_V Θ(w) = -4 ⋆_w V♭_w`, with `V♭_w = ⟪AV, A·⟫`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracSym

open G2 E7

/-- `ν(ι_uψ₀) = 4u`. -/
theorem cfaNu_iota (u : E7) : cfaNu (psi0.curryLeft u) = (4 : ℝ) • u := by
  refine E7.ext fun m => ?_
  rw [cfaNu_coord, E7.coord_smul, cfa_iota_sum]
  rw [cfa_altInner3_comm, cfa_altInner3_sum_right]
  have : ∀ a : Fin 7, altInner3 (iotaPsi m) (coord a u • iotaPsi a) =
      coord a u * (4 * (if m = a then 1 else 0)) := fun a => by
    rw [cfa_altInner3_smul_right, altInner3_iotaPsi_iotaPsi]
  simp only [this]
  simp [Finset.sum_ite_eq, mul_comm]

theorem flat_smul_aux (c : ℝ) (u : E7) : flat (c • u) = c • flat u := by
  ext v
  simp [flat]

theorem wedgeN_eq_wedge33 (a b : Alt 3) :
    (wedgeN (show 3 + 3 = 6 from rfl) a b : Alt 6) = (ContinuousAlternatingMap.wedge a b : Alt 6) := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- `φ₀ ∧ ι_uψ₀ = -4 ⋆₀ u♭`. -/
theorem phi0_wedge_iota (u : E7) :
    (ContinuousAlternatingMap.wedge phi0 (psi0.curryLeft u) : Alt 6) =
      (-4 : ℝ) • o7.formHodgeStar (deg7 (show 1 + 6 = 7 from rfl)) (flat u) := by
  rw [← wedgeN_eq_wedge33]
  have h2 := CoreStep1HarmPt.wedge_phi0_eq_star (psi0.curryLeft u)
  rw [cfaNu_iota, flat_smul_aux, map_smul] at h2
  ext v
  rw [CoreStep1HarmPt.wedgeN_comm (show 3 + 3 = 6 from rfl) (show 3 + 3 = 6 from rfl)
    phi0 (psi0.curryLeft u) v, h2]
  simp only [ContinuousAlternatingMap.smul_apply]
  norm_num

theorem pullAlt_wedge_aux {k l : ℕ} (B : E7 →L[ℝ] E7) (x : Alt k) (y : Alt l) :
    pullAlt B (ContinuousAlternatingMap.wedge x y : Alt (k + l)) =
      ContinuousAlternatingMap.wedge (pullAlt B x) (pullAlt B y) :=
  (ContinuousAlternatingMap.wedge_compContinuousLinearMap B x y).symm

theorem pullAlt_curryLeft_aux {k : ℕ} (B : E7 →L[ℝ] E7) (f : Alt (k + 1)) (Z : E7) :
    (pullAlt B f).curryLeft Z = pullAlt B (f.curryLeft (B Z)) := by
  ext v
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, pullAlt_apply]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

/-- The `1`-form `V♭_w = ⟪AV, A·⟫` of a vector `V` for the metric of `w` (frame `A`). -/
noncomputable def flatW (w : Alt 3) (V : E7) : Alt 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)
    ((innerSL ℝ ((frame w : E7 ≃L[ℝ] E7) V)).comp ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7))

theorem pullAlt_symm_flatW (w : Alt 3) (V : E7) :
    pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (flatW w V) =
      flat ((frame w : E7 ≃L[ℝ] E7) V) := by
  ext v
  simp [pullAlt, flatW, flat]

/-- `w ∧ ι_V Θ(w) = -4 ⋆_w V♭_w` for a positive 3-form `w`. -/
theorem wedge_curry_Theta {w : Alt 3} (hw : IsPositive w) (V : E7) :
    (ContinuousAlternatingMap.wedge w ((Theta w).curryLeft V) : Alt 6) =
      (-4 : ℝ) • starφ w one_add_six (flatW w V) := by
  have hA : w = pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) phi0 := by
    rw [← stdPhi_eq_phi0]; exact frame_spec hw
  have hTh : Theta w = pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) psi0 := by
    rw [← stdPsi_eq_psi0]; rfl
  have hR : starφ w one_add_six (flatW w V) =
      pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
        (o7.formHodgeStar (deg7 (show 1 + 6 = 7 from rfl)) (flat ((frame w : E7 ≃L[ℝ] E7) V))) := by
    unfold starφ
    rw [pullAlt_symm_flatW]
  rw [hR, hTh, pullAlt_curryLeft_aux]
  have e : (ContinuousAlternatingMap.wedge w (pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (psi0.curryLeft (((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) V))) : Alt 6) =
      ContinuousAlternatingMap.wedge (pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) phi0)
        (pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
          (psi0.curryLeft (((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) V))) := by
    rw [← hA]
  rw [e, ← pullAlt_wedge_aux]
  have h1 := phi0_wedge_iota (((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) V)
  rw [h1]
  exact (cfa_pullAlt_smul _ _ _)

/-- `⟨V♭_w, β⟩_w = β(V)` for a `1`-form `β`. -/
theorem innerKφ_flatW (w : Alt 3) (V : E7) (β : Alt 1) :
    innerKφ w (flatW w V) β = β ![V] := by
  rw [L2FormsAux.innerKφ_comm]
  unfold innerKφ
  rw [pullAlt_symm_flatW, L2FormsAux.altInnerK_eq, CoreStep1HarmPt.inner1_flat]
  have : (fun _ : Fin 1 => V) = ![V] := by funext i; fin_cases i; rfl
  simp [pullAlt_apply, this]

end DiracSym
end Existence
end EinsteinSmallDiameter
