import EinsteinSmallDiameter.AHClassical.ToDataDefs
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferEcAux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Q : AtiyahHitchinClassical)

theorem Wcl_val (i : Fin 3) (hs : TauCeti.IsSmoothForm 𝓘₄ ∞ (xiFlatR Q i)) (y : Q.Y) :
    (Wcl Q i).val y = (2⁻¹ : ℝ) • (TauCeti.mextDeriv (xiFlatR Q i) y +
      (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) (orient Q) rfl (TauCeti.mextDeriv (xiFlatR Q i))) y) := by
  have h : (xiFlat Q i).val = xiFlatR Q i := by
    simp [xiFlat, hs]
  simp [Wcl, TauCeti.SmoothForm.selfDualPart, h, TauCeti.RoughForm.selfDualPart_apply]

end EinsteinSmallDiameter.AHClassical.TransferEcAux1
