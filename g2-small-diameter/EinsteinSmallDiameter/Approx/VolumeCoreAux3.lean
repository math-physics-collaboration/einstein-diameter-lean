import EinsteinSmallDiameter.Approx.VolumeBulk
import EinsteinSmallDiameter.Existence.CoreY
import EinsteinSmallDiameter.Approx.PointRefCharts

/-! Helpers for `VolumeCore` (V4): the coordinate split `E7 ≃ E3 × E4` is measure preserving. -/

open MeasureTheory Set Filter Bundle
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The coordinate split `E7 → E3 × E4`, `x ↦ ((x¹,x²,x³), (x⁰,x⁴,x⁵,x⁶))`. -/
noncomputable def vcaΨ (x : E7) : E3 × E4 := (tProj x, wProj x)

/-- The index equivalence `Fin 3 ⊕ Fin 4 ≃ Fin 7` matching `vcaΨ`. -/
noncomputable def vcaσ : Fin 3 ⊕ Fin 4 ≃ Fin 7 :=
  Equiv.ofBijective (Sum.elim ![1, 2, 3] ![0, 4, 5, 6]) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨by decide, by simp⟩)

theorem vcaσ_inl (i : Fin 3) : vcaσ (Sum.inl i) = ![1, 2, 3] i := rfl
theorem vcaσ_inr (j : Fin 4) : vcaσ (Sum.inr j) = ![0, 4, 5, 6] j := rfl

noncomputable section

local instance vcaMeasE4 : MeasurableSpace E4 := inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 4)))
local instance vcaBorelE4 : BorelSpace E4 := inferInstanceAs (BorelSpace (EuclideanSpace ℝ (Fin 4)))


/-- The coordinate split as a measurable equivalence. -/
def vcaΨe : E7 ≃ᵐ E3 × E4 :=
  (MeasurableEquiv.toLp 2 (Fin 7 → ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin 7 => ℝ) vcaσ).symm.trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 4 => ℝ)).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
          (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)))))

theorem vcaΨe_mp : MeasurePreserving vcaΨe volume (volume.prod volume) := by
  unfold vcaΨe
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 7)).trans ?_
  refine ((volume_measurePreserving_piCongrLeft (fun _ : Fin 7 => ℝ) vcaσ).symm).trans ?_
  refine (measurePreserving_sumPiEquivProdPi (fun _ => volume)).trans ?_
  exact MeasurePreserving.prod (PiLp.volume_preserving_toLp _) (PiLp.volume_preserving_toLp _)

theorem vcaΨe_apply (x : E7) : vcaΨe x = vcaΨ x := by
  refine Prod.ext ?_ ?_
  · exact rfl
  · exact rfl

end

end Approx
end EinsteinSmallDiameter
