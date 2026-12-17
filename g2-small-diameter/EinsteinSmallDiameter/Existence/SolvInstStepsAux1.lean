import EinsteinSmallDiameter.Existence.SolvInstSpaces
import EinsteinSmallDiameter.Existence.SolvInstOpsAux6
import EinsteinSmallDiameter.Existence.SolvInstOpsAux9

/-!
# Helper: maps into `𝒴` (`mkY`), imported by `SolvInstSteps.lean`
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- Maps into `𝒴` from a pair of maps with `d F = G` weakly. -/
theorem exists_mkY_aux {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : Z →L[ℝ] HF D.toSevenManifold 4 0) (G : Z →L[ℝ] HF D.toSevenManifold 5 0)
    (h : ∀ z, O.d4 (F z) = incl5 (G z)) :
    ∃ Y : Z →L[ℝ] YH O, ∀ z, (YH.val O (Y z)).fst = F z ∧ (YH.val O (Y z)).snd = G z := by
  let L : Z →L[ℝ] WithLp 2 (HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (F.prod G)
  have hm : ∀ z, L z ∈ YS O := fun z => h z
  let Y : Z →L[ℝ] YS O := L.codRestrict (YS O) hm
  exact ⟨Y, fun z => ⟨rfl, rfl⟩⟩

/-- `P` on the slice `𝔤*η = 0` as a map into `𝒴`. -/
theorem exists_Pc_aux : ∃ Pc : XH O →L[ℝ] YH O, ∀ x,
    ((YH.val O (Pc x)).fst = O.P (XH.val O x)) ∧ (YH.val O (Pc x)).snd = O.dP (XH.val O x) := by
  obtain ⟨Y, hY⟩ := exists_mkY_aux O (Z := XH O) (O.P.comp (XS O).subtypeL)
    (O.dP.comp (XS O).subtypeL) (fun z => d4_P O _)
  exact ⟨Y, fun x => hY x⟩

/-- `P` on the Route A slice as a map into `𝒴`. -/
theorem exists_PTc_aux : ∃ PTc : XTH O →L[ℝ] YH O, ∀ x,
    ((YH.val O (PTc x)).fst = O.P (XTH.val O x)) ∧
      (YH.val O (PTc x)).snd = O.dP (XTH.val O x) := by
  obtain ⟨Y, hY⟩ := exists_mkY_aux O (Z := XTH O) (O.P.comp (XTS O).subtypeL)
    (O.dP.comp (XTS O).subtypeL) (fun z => d4_P O _)
  exact ⟨Y, fun x => hY x⟩

/-- `μ` as a map into `𝒴`. -/
theorem exists_muc_aux : ∃ muc : VH O →L[ℝ] YH O, ∀ v,
    ((YH.val O (muc v)).fst = O.mu (VH.val O v)) ∧ (YH.val O (muc v)).snd = 0 := by
  obtain ⟨Y, hY⟩ := exists_mkY_aux O (Z := VH O) (O.mu.comp (VS O).subtypeL) 0
    (fun z => by rw [ContinuousLinearMap.zero_apply, map_zero]; exact d4_mu O _)
  exact ⟨Y, fun x => hY x⟩

/-- `smH` of a difference of smooth forms. -/
theorem smH_sub_aux {k : ℕ} (s : ℝ) (A B : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hA : TauCeti.IsSmoothForm 𝓘₇ ∞ A) (hB : TauCeti.IsSmoothForm 𝓘₇ ∞ B) :
    smH D.toSevenManifold k s (A - B) = smH D.toSevenManifold k s A - smH D.toSevenManifold k s B := by
  have h1 : A - B = fun x => A x + ((-1 : ℝ) • B) x := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, sub_eq_add_neg]
    exact congrArg (A x + ·) (neg_one_smul ℝ (B x)).symm
  have h2 : TauCeti.IsSmoothForm 𝓘₇ ∞ ((-1 : ℝ) • B) := hB.smul _
  rw [h1, SolvOpsAux.smH_add _ s A _ hA h2]
  have h3 := SolvOpsAux.smH_smul D.toSevenManifold s (-1 : ℝ) B hB
  have h4 : smH D.toSevenManifold k s ((-1 : ℝ) • B) = (-1 : ℝ) • smH D.toSevenManifold k s B := h3
  rw [h4]; simp [sub_eq_add_neg]

/-- The class of the zero vector field is `0`. -/
theorem smV_zero_aux (s : ℝ) :
    smV D.toSevenManifold s (0 : (x : D.M) → TangentSpace 𝓘₇ x) = 0 := by
  unfold smV
  split_ifs with h
  · apply (vecSCP D.toSevenManifold).toDistribution_injective s
    rw [(vecSCP D.toSevenManifold).toDistribution_ofMemSobolev s h]
    have : distOfV D.toSevenManifold (0 : (x : D.M) → TangentSpace 𝓘₇ x) = 0 :=
      BundleDistribution.ofSection_zero
    rw [this]
    simp
  · rfl

set_option maxHeartbeats 800000 in
/-- Every smooth 4-form is represented in `𝒴`. -/
theorem exists_repY_aux (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) :
    ∃ y, repY O y f := by
  have hdf : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv f) :=
    TauCeti.isSmoothForm_mextDeriv hf (by simp)
  let F : ℝ →L[ℝ] HF D.toSevenManifold 4 0 :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (smH D.toSevenManifold 4 0 f)
  let G : ℝ →L[ℝ] HF D.toSevenManifold 5 0 :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (smH D.toSevenManifold 5 0 (TauCeti.mextDeriv f))
  have hFG : ∀ c, O.d4 (F c) = incl5 (G c) := by
    intro c
    have e1 : F c = c • smH D.toSevenManifold 4 0 f := rfl
    have e2 : G c = c • smH D.toSevenManifold 5 0 (TauCeti.mextDeriv f) := rfl
    rw [e1, e2, map_smul, map_smul, O.d4_sm f hf]
    exact congrArg (c • ·) (smH_incl (by norm_num) _ hdf).symm
  obtain ⟨Y, hY⟩ := exists_mkY_aux O F G hFG
  refine ⟨Y 1, hf, ?_⟩
  rw [(hY 1).1]
  show (1 : ℝ) • smH D.toSevenManifold 4 0 f = _
  exact one_smul _ _

/-- The representation facts, for any maps into `𝒴` with the characterising
properties of `exists_PTc`, `exists_muc` (used by `links_conc`). -/
theorem links_aux (PT : XTH O →L[ℝ] YH O) (mu : VH O →L[ℝ] YH O)
    (hPT : ∀ x, (YH.val O (PT x)).fst = O.P (XTH.val O x))
    (hmu : ∀ v, (YH.val O (mu v)).fst = O.mu (VH.val O v)) :
    (∀ x v η Vf u, repX O x η → repV O v Vf u →
      repY O (PT x - mu v) (D.P η - D.μ Vf u)) ∧
    (∀ y f f', repY O y f → repY O y f' → f = f') ∧ repY O 0 0 ∧
    (∀ f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ f → ∃ y, repY O y f) ∧
    (∀ x, repX O x 0 → x = 0) ∧ (∀ v, repV O v 0 0 → v = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x v η Vf u ⟨hη, hx⟩ ⟨hV, hu, hv⟩
    have hP := isSmoothForm_P η hη
    have hM : TauCeti.IsSmoothForm 𝓘₇ ∞ (D.μ Vf u) := SolvOpsAux.sdo_muGen_smooth D Vf hV u hu
    refine ⟨hP.add hM.neg |> fun h => by simpa [sub_eq_add_neg] using h, ?_⟩
    rw [smH_sub_aux 0 _ _ hP hM]
    show (YH.val O (PT x)).fst - (YH.val O (mu v)).fst = _
    rw [hPT, hmu, hx, hv, O.P_sm η hη, O.mu_sm Vf u hV hu]
    rfl
  · rintro y f f' ⟨hf, h1⟩ ⟨hf', h2⟩
    exact smH_injective f f' hf hf' (h1.symm.trans h2)
  · refine ⟨TauCeti.IsSmoothForm.zero _, ?_⟩
    exact (smH_zero _ _ _).symm
  · exact fun f hf => exists_repY_aux O f hf
  · rintro x ⟨-, hx⟩
    rw [smH_zero] at hx
    exact Subtype.ext hx
  · rintro v ⟨-, -, hv⟩
    have h0 : (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 0) = TauCeti.RoughForm.ofFunction 𝓘₇ (0 : D.M → ℝ) := by
      rfl
    rw [← h0, smH_zero, smV_zero_aux] at hv
    exact Subtype.ext (hv.trans rfl)

end Existence
end EinsteinSmallDiameter
