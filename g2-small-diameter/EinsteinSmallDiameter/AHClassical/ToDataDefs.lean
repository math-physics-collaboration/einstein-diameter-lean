import EinsteinSmallDiameter.AHClassical.Defs
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The objects of `toData` on `Y` (blocks E, F)

For a classical package `Q`:
* `frameY Q z a = d(param)_z (fT a z)`: the orthonormal frame of `T_{param z} Y` (lemma E2);
* `orient Q`: the orientation of `Y` for which the frame `frameY` is NEGATIVELY oriented, i.e. for which the
  form `vol_Y = −abc ds∧σ₁∧σ₂∧σ₃` is positive ((C3)); it is `Q.orientation` or its negative,
  decided at the base point `z₀ = (2, 0)` (lemma E3 propagates it to all `z`);
* `gen Q j y = d/ds|₀ rot (rotSO3 j s) y`, the generators of the rotations (as in
  `Construction/AtiyahHitchinXiAux2.lean`);
* `xiFlat Q j = ⟨ξ_j, ·⟩`, a smooth one-form (lemma E0);
* `Wcl Q i = selfDualPart_{orient Q} (dξ_i^♭)`: the hyperkähler triple (sign `ε = +1`);
* `Iop ω u = ∑_b ω(u, e_b) e_b` (orthonormal basis `e`): the endomorphism with `ω(u, v) = ⟨Iop ω u, v⟩`.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHClassical

open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Q : AtiyahHitchinClassical)

/-- The base point `z₀ = (2, 0)`, `|z₀|² = 4 > π`. -/
def z0 : C2 := (2, 0)

/-- The frame `d(param)_z (f_a z)` of `T_{param z} Y`. -/
noncomputable def frameY (z : C2) (a : Fin 4) : TangentSpace 𝓘₄ (Q.param z) :=
  mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z (fT a z)

/-- The orientation of `Y` for which `frameY` is negatively oriented ((C3)). -/
noncomputable def orient : TauCeti.Manifold.Orientation 𝓘₄ Q.Y (Fin 4) := by
  classical
  exact if TauCeti.riemannianVolumeForm Q.orientation (Q.param z0) (frameY Q z0) < 0 then Q.orientation
    else -Q.orientation

/-- The generator `ξ_j(y) = d/ds|₀ rot (rotSO3 j s) y` (`AHXiAux2.gen` for the classical package). -/
noncomputable def gen (j : Fin 3) (y : Q.Y) : TangentSpace 𝓘₄ y :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘₄ (fun s : ℝ ↦ Q.rot (rotSO3 j s) y) 0 (1 : ℝ)

/-- The rough one-form `ξ_j^♭ = ⟨ξ_j, ·⟩`. -/
noncomputable def xiFlatR (j : Fin 3) : TauCeti.RoughForm 𝓘₄ Q.Y ℝ 1 := fun y ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘₄ y) ℝ (0 : Fin 1) (innerSL ℝ (gen Q j y))

/-- `ξ_j^♭` as a smooth one-form (it is smooth by lemma E0 `TransferLeaves.xiFlatR_smooth`; the `dite` keeps
this definition free of lemmas). -/
noncomputable def xiFlat (j : Fin 3) : TauCeti.SmoothForm 𝓘₄ Q.Y ℝ 1 := by
  classical
  exact if h : TauCeti.IsSmoothForm 𝓘₄ ∞ (xiFlatR Q j) then ⟨xiFlatR Q j, h.mem_smoothBundleForms⟩ else 0

/-- **The hyperkähler triple** `W_i = selfDualPart_{orient Q}(dξ_i^♭)`. -/
noncomputable def Wcl (i : Fin 3) : TauCeti.SmoothForm 𝓘₄ Q.Y ℝ 2 :=
  TauCeti.SmoothForm.selfDualPart (k := 2) (orient Q) (TauCeti.mextDerivₗ 𝓘₄ 1 (xiFlat Q i))

/-- The endomorphism of a two-form: `Iop β u = ∑_b β(u, e_b) e_b` for the standard orthonormal basis `e`,
so that `β(u, v) = ⟨Iop β u, v⟩` (lemma E15). -/
noncomputable def Iop {y : Q.Y} (β : TangentSpace 𝓘₄ y [⋀^Fin 2]→L[ℝ] ℝ) :
    TangentSpace 𝓘₄ y →L[ℝ] TangentSpace 𝓘₄ y :=
  ∑ b, (β.toContinuousMultilinearMap.toContinuousLinearMap
    ![0, stdOrthonormalBasis ℝ (TangentSpace 𝓘₄ y) b] 0).smulRight
      (stdOrthonormalBasis ℝ (TangentSpace 𝓘₄ y) b)

end EinsteinSmallDiameter.AHClassical
