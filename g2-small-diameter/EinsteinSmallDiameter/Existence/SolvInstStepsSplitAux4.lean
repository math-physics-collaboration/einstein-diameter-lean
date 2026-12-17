import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux3

/-!
# Helpers (4): `reg_eta_step`
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpF

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- Regularity of a sum. -/
theorem regF_add {D : SevenManifold} {k : ℕ} {r s : ℝ} {u w : HF D k r}
    (hu : RegF s u) (hw : RegF s w) : RegF s (u + w) := by
  obtain ⟨h, u', hu'⟩ := hu
  obtain ⟨_, w', hw'⟩ := hw
  exact ⟨h, u' + w', by rw [map_add, hu', hw']⟩

/-- Zero is regular. -/
theorem regF_zero {D : SevenManifold} {k : ℕ} {r : ℝ} (s : ℝ) (hs : r ≤ s) :
    RegF s (0 : HF D k r) := ⟨hs, 0, map_zero _⟩

/-- A smooth form has every regularity. -/
theorem regF_sm {D : SevenManifold} {k : ℕ} {r : ℝ} (s : ℝ) (hs : r ≤ s)
    (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    RegF s (smH D k r w) := ⟨hs, smH D k s w, smH_incl hs w hw⟩

/-- The components of `PTc x - muc v`. -/
theorem sub_components (x : XTH O) (v : VH O) :
    (YH.val O (PTc O x - muc O v)).fst = O.P (XTH.val O x) - O.mu (VH.val O v) ∧
    (YH.val O (PTc O x - muc O v)).snd = O.dP (XTH.val O x) := by
  have e1 : ((YH.val O (PTc O x)).fst = O.P (XTH.val O x)) ∧
      (YH.val O (PTc O x)).snd = O.dP (XTH.val O x) := (exists_PTc O).choose_spec x
  have e2 : ((YH.val O (muc O v)).fst = O.mu (VH.val O v)) ∧ (YH.val O (muc O v)).snd = 0 :=
    (exists_muc O).choose_spec v
  refine ⟨?_, ?_⟩
  · show (YH.val O (PTc O x)).fst - (YH.val O (muc O v)).fst = _
    rw [e1.1, e2.1]
  · show (YH.val O (PTc O x)).snd - (YH.val O (muc O v)).snd = _
    rw [e1.2, e2.2, sub_zero]

/-- One bootstrap step for `η`. -/
theorem reg_eta_step_aux (x : XTH O) (v : VH O) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : repY O (PTc O x - muc O v) f) (k : ℕ)
    (hv : RegV ((k : ℝ) + 1) (VH.val O v).1 ∧ RegF ((k : ℝ) + 1) (VH.val O v).2) :
    RegF ((k : ℝ) + 1) (XTH.val O x) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨hVr, hur⟩ := hv
  obtain ⟨h1V, V', hV'⟩ := hVr
  obtain ⟨h1u, u', hu'⟩ := hur
  obtain ⟨hfs, hfd⟩ := sub_components O x v
  have hfsm := hf.1
  have hdf : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv f) :=
    TauCeti.isSmoothForm_mextDeriv hfsm (by simp)
  have hfst : O.P (XTH.val O x) = smH D.toSevenManifold 4 0 f + O.mu (VH.val O v) := by
    have := hf.2
    rw [hfs] at this
    rw [← this]; abel
  -- the second component
  have hmem : O.d4 (YH.val O (PTc O x - muc O v)).fst =
      incl5 (YH.val O (PTc O x - muc O v)).snd := (show ↥(YS O) from (PTc O x - muc O v)).2
  have hsnd : O.dP (XTH.val O x) = smH D.toSevenManifold 5 0 (TauCeti.mextDeriv f) := by
    rw [hf.2, hfd, O.d4_sm f hfsm] at hmem
    have h2 : incl5 (D := D) (smH D.toSevenManifold 5 0 (TauCeti.mextDeriv f)) =
        smH D.toSevenManifold 5 (-1) (TauCeti.mextDeriv f) := smH_incl (by norm_num) _ hdf
    have h3 : incl5 (O.dP (XTH.val O x)) = incl5 (smH D.toSevenManifold 5 0 (TauCeti.mextDeriv f)) :=
      hmem.symm.trans h2.symm
    apply (formSCP D.toSevenManifold 5).toDistribution_injective 0
    have := congrArg ((formSCP D.toSevenManifold 5).toDistribution (-1)) h3
    unfold incl5 at this
    rwa [(formSCP D.toSevenManifold 5).toDistribution_inclusion,
      (formSCP D.toSevenManifold 5).toDistribution_inclusion] at this
  have hvv : VH.val O v = ((vecSCP D.toSevenManifold).inclusion h1V V',
      (formSCP D.toSevenManifold 0).inclusion h1u u') := Prod.ext hV'.symm hu'.symm
  apply dtReg O k (XTH.val O x)
  · rw [hfst, hvv]
    exact regF_add (regF_sm _ hk0 f hfsm) (mu_gain O k V' u')
  · rw [hsnd]
    exact regF_sm _ hk0 _ hdf
  · have : O.gaugeT (XTH.val O x) = 0 := LinearMap.mem_ker.mp (show ↥(XTS O) from x).2
    rw [this]
    exact regF_zero _ hk0

end GrpF
end Existence
end EinsteinSmallDiameter
