import EinsteinSmallDiameter.Existence.CoreStep1Aux2
import EinsteinSmallDiameter.Existence.PackageFieldsAux

/-!
# Helper lemmas for `CoreStep1.lean`: `⟨η, φ⟩/7` as a ratio of top forms (for `fN_smooth`)

`inner3φ w η w / 7 = (η ∧ Θ w)(v) / (w ∧ Θ w)(v)` for every linearly independent `v`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1Aux3
open Construction G2

/-- `ζ ∧ ψ₀ = ⟨ζ, φ₀⟩ vol` for three-forms. -/
theorem wedge_psi0_of_three (ζ : Alt 3) :
    (ContinuousAlternatingMap.wedge ζ psi0 : Alt 7) =
      altInner3 ζ phi0 • (AlternatingMap.toContinuousAlternatingMap o7.volumeForm : Alt 7) := by
  ext w
  have h := o7.wedge_formHodgeStar_apply (deg7 (show 3 + 4 = 7 from rfl)) ζ phi0 w
  rw [hodgeStar_phi0] at h
  rw [altInner3_eq_formInner]
  simpa using h


/-- `vol_w` is nonzero on every linearly independent family. -/
theorem volφ_ne_zero_of_li {w : Alt 3} {v : Fin 7 → E7} (hv : LinearIndependent ℝ v) :
    volφ w v ≠ 0 := by
  unfold volφ
  simp only [pullAlt_apply]
  show o7.volumeForm (fun i => (frame w : E7 →L[ℝ] E7) (v i)) ≠ 0
  rw [vol_o7]
  have hli : LinearIndependent ℝ (fun i => (frame w : E7 →L[ℝ] E7) (v i)) :=
    hv.map' ((frame w : E7 →L[ℝ] E7).toLinearMap) (LinearMap.ker_eq_bot.mpr (frame w).injective)
  have hspan : Submodule.span ℝ (Set.range (fun i => (frame w : E7 →L[ℝ] E7) (v i))) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank
    simp [G2.finrank_E7.out]
  have := (Module.Basis.is_basis_iff_det eb.toBasis (v := fun i => (frame w : E7 →L[ℝ] E7) (v i))).1 ⟨hli, hspan⟩
  simpa using this.ne_zero

theorem wedge_psi_eq {w : Alt 3} (hw : IsPositive w) (η : Alt 3) :
    (ContinuousAlternatingMap.wedge η (Theta w) : Alt 7) =
      inner3φ w η w • volφ w := by
  have h := frame_spec hw
  rw [stdPhi_eq_phi0] at h
  unfold inner3φ Theta volφ
  rw [stdPsi_eq_psi0]
  generalize frame w = A at *
  have hη : η = pullAlt (A : E7 →L[ℝ] E7)
      (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η) := by
    rw [← pullAlt_comp]
    convert (pullAlt_id η).symm using 2
    ext v; simp
  have hA : pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) w = phi0 := by
    rw [h, ← pullAlt_comp]
    convert pullAlt_id phi0 using 2
    ext v; simp
  rw [hA]
  conv_lhs => rw [hη]
  exact wedge_pullAlt_of_eq _ _ _ _ _ (wedge_psi0_of_three _)


theorem inner3_div_seven_eq_ratio {w : Alt 3} (hw : IsPositive w) (η : Alt 3) {v : Fin 7 → E7}
    (hv : LinearIndependent ℝ v) :
    inner3φ w η w / 7 =
      (ContinuousAlternatingMap.wedge η (Theta w) : Alt 7) v /
        (ContinuousAlternatingMap.wedge w (Theta w) : Alt 7) v := by
  have h0 := volφ_ne_zero_of_li (w := w) hv
  rw [wedge_psi_eq hw, wedge_Theta_eq_volφ hw]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  field_simp

end CoreStep1Aux3
end Existence
end EinsteinSmallDiameter
