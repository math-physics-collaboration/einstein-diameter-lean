import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux1
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitReg
import EinsteinSmallDiameter.Existence.SolvInstOpsAux8

/-!
# Helpers (2): kernel of `Q₁` on mean-zero pairs (`dirac1_ker`)
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpC

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- Regularity of order `s'` gives regularity of any lower order `s ≥ r` (forms). -/
theorem regF_mono {D : SevenManifold} {k : ℕ} {r s s' : ℝ} (u : HF D k r) (hrs : r ≤ s)
    (hs : s ≤ s') (h : RegF s' u) : RegF s u := by
  obtain ⟨hr, u', hu'⟩ := h
  refine ⟨hrs, (formSCP D k).inclusion hs u', ?_⟩
  apply (formSCP D k).toDistribution_injective r
  rw [(formSCP D k).toDistribution_inclusion hrs, (formSCP D k).toDistribution_inclusion hs,
    ← hu', (formSCP D k).toDistribution_inclusion hr]

/-- The same for vector fields. -/
theorem regV_mono {D : SevenManifold} {r s s' : ℝ} (u : HVF D r) (hrs : r ≤ s)
    (hs : s ≤ s') (h : RegV s' u) : RegV s u := by
  obtain ⟨hr, u', hu'⟩ := h
  refine ⟨hrs, (vecSCP D).inclusion hs u', ?_⟩
  apply (vecSCP D).toDistribution_injective r
  rw [(vecSCP D).toDistribution_inclusion hrs, (vecSCP D).toDistribution_inclusion hs,
    ← hu', (vecSCP D).toDistribution_inclusion hr]

/-- `d*V♭` is a smooth function for smooth `V`. -/
theorem dstar_smooth_aux (V : (x : D.M) → TangentSpace 𝓘₇ x) (hV : SmoothVF D.toSevenManifold V) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) := by
  rw [SolvOpsAux.dstar_eq D V]
  have h1 := SolvOpsAux.starFlatL_smooth D V hV
  have h2 : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 6 from fun x => SolvOpsAux.starFlatL D x (V x))) :=
    TauCeti.isSmoothForm_mextDeriv h1 (by simp)
  have h3 := SolvOpsAux.isSmoothForm_starTopL D _ h2
  exact h3.smul (-1)

/-- `diracS` of smooth data is a smooth 1-form. -/
theorem diracS_smooth_aux (s : ℝ) (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (hV : SmoothVF D.toSevenManifold V) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (diracS D s V u) := by
  have hμ := SolvOpsAux.sdo_muGen_smooth D V hV u hu
  rw [SolvOpsAux.sdo_diracS_eq D s V u]
  exact ((SolvOpsAux.sdoP1_smooth D _ hμ).smul (1 - s)).add
    ((SolvOpsAux.sdoB1_smooth D _ hμ).smul s)

/-- A pair of regularity of every order is the class of a smooth pair. -/
theorem smooth_pair_of_reg (v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1)
    (h : ∀ k : ℕ, RegV ((k : ℝ) + 1) v.1 ∧ RegF ((k : ℝ) + 1) v.2) :
    ∃ (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ), SmoothVF D.toSevenManifold V ∧
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u ∧ smV _ 1 V = v.1 ∧
      smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u) = v.2 := by
  have hup : ∀ s : ℝ, 1 ≤ s → ∃ k : ℕ, s ≤ (k : ℝ) + 1 := fun s _ =>
    ⟨⌈s⌉₊, (Nat.le_ceil s).trans (by linarith)⟩
  obtain ⟨V, hV, hVe⟩ := smoothV_of_regV v.1 (fun s hs => by
    obtain ⟨k, hk⟩ := hup s hs
    exact regV_mono _ hs hk (h k).1)
  obtain ⟨w, hw, hwe⟩ := smooth_of_regF v.2 (fun s hs => by
    obtain ⟨k, hk⟩ := hup s hs
    exact regF_mono _ hs hk (h k).2)
  refine ⟨V, fun x => w x 0, hV, ?_, hVe, ?_⟩
  · rw [← TauCeti.isSmoothForm_ofFunction_iff, ← TauCeti.RoughForm.eq_ofFunction w]
    exact hw
  · rw [← TauCeti.RoughForm.eq_ofFunction w]
    exact hwe

/-- `dirac1_ker`, given regularity (`exists_c_diracReg`). -/
theorem dirac1_ker_aux (hI : DiracInj D) (hreg : DiracReg O 1)
    (v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) (hv : O.dirac 1 v = 0)
    (hint : O.intU v.2 = 0) : v = 0 := by
  have hk : ∀ k : ℕ, RegV ((k : ℝ) + 1) v.1 ∧ RegF ((k : ℝ) + 1) v.2 := by
    intro k
    apply hreg k v
    · rw [hv]; exact ⟨by positivity, 0, map_zero _⟩
    · rw [hv]; exact ⟨by positivity, 0, map_zero _⟩
  obtain ⟨V, u, hV, hu, hVe, hue⟩ := smooth_pair_of_reg v hk
  have hv' : v = (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) :=
    Prod.ext hVe.symm hue.symm
  rw [hv', O.dirac_sm 1 V u hV hu] at hv
  have h1 : smH D.toSevenManifold 1 0 (diracS D 1 V u) = 0 := congrArg Prod.fst hv
  have h2 : smH D.toSevenManifold 0 0
      (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) = 0 := congrArg Prod.snd hv
  have hd : diracS D 1 V u = 0 :=
    smH_injective _ _ (diracS_smooth_aux 1 V u hV hu) (TauCeti.IsSmoothForm.zero _)
      (h1.trans (smH_zero _ _ _).symm)
  have hc : TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)) = 0 :=
    smH_injective _ _ (dstar_smooth_aux V hV) (TauCeti.IsSmoothForm.zero _)
      (h2.trans (smH_zero _ _ _).symm)
  have hadm : AdmPair D V u := by
    refine ⟨fun x => ?_, ?_⟩
    · have := congrArg (fun a => a (![] : Fin 0 → E7)) (congrFun hc x)
      exact this
    · rw [hv', O.intU_sm u hu] at hint
      exact hint
  obtain ⟨hV0, hu0⟩ := hI V u hV hu hadm hd
  rw [hv', hV0, hu0, smV_zero_aux]
  have h0 : (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 0) =
      TauCeti.RoughForm.ofFunction 𝓘₇ (0 : D.M → ℝ) := by rfl
  rw [← h0, smH_zero]
  rfl

end GrpC
end Existence
end EinsteinSmallDiameter
