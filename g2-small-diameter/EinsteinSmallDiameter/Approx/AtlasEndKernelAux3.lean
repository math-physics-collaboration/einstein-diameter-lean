import EinsteinSmallDiameter.Approx.ExtGammaExtAux7
import EinsteinSmallDiameter.Approx.AtlasEndAux2

/-!
# Core end kernel clause, auxiliary 3: the lift `Φ : ℝ⁷ → BulkCover` and its readings

* `aek_Phi_exists`: for a smooth `w : ℝ⁷ → ℝ³ × ℂ²` in the punctured tube over the end (`R₁ < |z|²`, `R < g_s|z|²`) and a core-cover valued
  `f` over it (`f = (n, endMap z)`), the lifts `lift F (w v)` assemble into a smooth `Φ : ℝ⁷ → BulkCover` with `coreMap F (f v) = bulkMap (Φ v)`.
* `aek_reading_theta`, `aek_reading_coframe`: `chartReading Φ θ̃ v = (g_s θ_model + basicPull A)(w v) ∘ D w` and
  `chartReading Φ eⁱ v = (ψ-sign · endE (ψ-perm i))(w v) ∘ D w` (`lift_theta`, `lift_proj`, `ExtX4.bridge_vec`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models EndDefs PcbPlus ExtX4

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem aek_exists_cover (I : ConstructionInput) (Fm : Fam) (qc : CoreCover I.P I.AH) (z : C2)
    (hz : qc.1.2 = I.AH.endMap z) (hR1 : I.AH.R₁ < sqNorm z) (hR : I.P.R < I.P.gs * sqNorm z) :
    ∃ p : BulkCover I.D, p.1 = I.N.lift Fm (qc.1.1, z) ∧ coreMap I Fm qc = bulkMap I p := by
  obtain ⟨p, hp1, hp2⟩ := I.N.nu_lift Fm qc z hz hR1 hR
  refine ⟨p, hp1, coreMap_bulkMap I Fm qc p ?_ hp2⟩
  rw [hz, I.AH.r_endMap z hR1]; exact hR

theorem aek_Phi_exists (I : ConstructionInput) (Fm : Fam) (f : E7 → CoreCover I.P I.AH) (w : E7 → E3 × C2)
    (hw : ContDiff ℝ ∞ w) (hf1 : ∀ v, (f v).1.1 = (w v).1) (hf2 : ∀ v, (f v).1.2 = I.AH.endMap (w v).2)
    (ht : ∀ v, w v ∈ tubeDom I.P) (hR1 : ∀ v, I.AH.R₁ < sqNorm (w v).2)
    (hR : ∀ v, I.P.R < I.P.gs * sqNorm (w v).2) :
    ∃ Φ : E7 → BulkCover I.D, ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧ (∀ v, (Φ v).1 = I.N.lift Fm (w v)) ∧
      ∀ v, coreMap I Fm (f v) = bulkMap I (Φ v) := by
  choose Φ hΦ1 hΦ2 using fun v => aek_exists_cover I Fm (f v) (w v).2 (hf2 v) (hR1 v) (hR v)
  have hΦv : ∀ v, (Φ v).1 = I.N.lift Fm (w v) := fun v => by
    rw [hΦ1 v, hf1 v]
  have hlift : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun v => I.N.lift Fm (w v)) := fun v =>
    ((I.N.lift_smooth Fm).contMDiffAt ((isOpen_tubeDom I.P).mem_nhds (ht v))).comp v (hw.contMDiff v)
  refine ⟨Φ, ?_, hΦv, hΦ2⟩
  have : (fun v => ((Φ v : BulkCover I.D) : I.D.P)) = fun v => I.N.lift Fm (w v) := funext hΦv
  refine (ContMDiff.subtypeVal_comp_iff (bulkCoverOpens I.D) Φ).1 ?_
  rw [Function.comp_def]
  show ContMDiff 𝓘₇ 𝓘₇ ∞ (fun v => ((Φ v : BulkCover I.D) : I.D.P))
  rw [this]; exact hlift

theorem aek_mfderiv_Phi (I : ConstructionInput) (Fm : Fam) (w : E7 → E3 × C2) (hw : ContDiff ℝ ∞ w)
    (ht : ∀ v, w v ∈ tubeDom I.P) (Φ : E7 → BulkCover I.D) (hΦs : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (hΦv : ∀ v, (Φ v).1 = I.N.lift Fm (w v)) (v ξ : E7) :
    mfderiv 𝓘₇ 𝓘₇ Φ v ξ = mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (w v) (fderiv ℝ w v ξ) := by
  have hval : (Subtype.val : BulkCover I.D → I.D.P) ∘ Φ = (I.N.lift Fm) ∘ w := funext hΦv
  have hlift : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (w v) :=
    ((I.N.lift_smooth Fm).contMDiffAt ((isOpen_tubeDom I.P).mem_nhds (ht v))).mdifferentiableAt (by simp)
  have hwd : MDifferentiableAt 𝓘₇ 𝓘(ℝ, E3 × C2) w v := (hw.contMDiff.mdifferentiable (by simp)) v
  have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ v := (hΦs.mdifferentiable (by simp)) v
  have hvd : MDifferentiableAt 𝓘₇ 𝓘₇ (Subtype.val : BulkCover I.D → I.D.P) (Φ v) :=
    ((contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp)) _
  have h1 := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) v hvd hΦd
  have h2 := mfderiv_comp (I := 𝓘₇) (I' := 𝓘(ℝ, E3 × C2)) (I'' := 𝓘₇) v hlift hwd
  have e : mfderiv 𝓘₇ 𝓘₇ ((Subtype.val : BulkCover I.D → I.D.P) ∘ Φ) v =
      mfderiv 𝓘₇ 𝓘₇ ((I.N.lift Fm) ∘ w) v := by rw [hval]
  have h3 : ((mfderiv 𝓘₇ 𝓘₇ (Subtype.val : BulkCover I.D → I.D.P) (Φ v)).comp (mfderiv 𝓘₇ 𝓘₇ Φ v)) ξ =
      ((mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (w v)).comp (mfderiv 𝓘₇ 𝓘(ℝ, E3 × C2) w v)) ξ := by
    rw [← h1, ← h2, e]; rfl
  have h3' : (mfderiv 𝓘₇ 𝓘₇ (Subtype.val : BulkCover I.D → I.D.P) (Φ v)) ((mfderiv 𝓘₇ 𝓘₇ Φ v) ξ) =
      (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (w v)) ((mfderiv 𝓘₇ 𝓘(ℝ, E3 × C2) w v) ξ) := h3
  have h4 := TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘₇) (U := bulkCoverOpens I.D) (Φ v) (mfderiv 𝓘₇ 𝓘₇ Φ v ξ)
  rw [h4] at h3'
  rw [h3', mfderiv_eq_fderiv]; rfl

/-- `θ̃` in end coordinates: `g_s θ_model + (A_F pulled back by (n, z) ↦ (n, g_s Xt z))`. -/
noncomputable def aekThetaFo (I : ConstructionInput) (Fm : Fam) : EndRough 1 := fun q =>
  I.P.gs • endTheta q.2 +
    basicPull I.P (fun p : NX => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (I.N.A Fm p)) q

/-- `eⁱ` in end coordinates. -/
noncomputable def aekCoFo (I : ConstructionInput) (Fm : Fam) (i : Fin 6) : EndRough 1 := fun q =>
  BulkTorsion.psiSign Fm i • endE I.P (BulkTorsion.psiPerm Fm i) q.1 q.2

theorem aek_endXmap_eq (P : Params) : endXmap P = ptMap P := rfl

theorem aek_comp_vec1 {α β : Type*} (f : α → β) (a : α) : f ∘ ![a] = ![f a] := by
  funext j; fin_cases j; rfl

theorem aek_alt1_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E [⋀^Fin 1]→L[ℝ] ℝ)
    (h : ∀ ξ : E, a ![ξ] = b ![ξ]) : a = b := by
  ext m
  have hm : m = ![m 0] := by ext i; fin_cases i; rfl
  rw [hm]; exact h _

theorem aek_thetaFo_apply (I : ConstructionInput) (Fm : Fam) (q u : E3 × C2) :
    aekThetaFo I Fm q ![u] =
      I.P.gs * theta q.2 u.2 + I.N.A Fm (q.1, I.P.gs • Xt q.2) (u.1, I.P.gs • fderiv ℝ Xt q.2 u.2) := by
  unfold aekThetaFo basicPull
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, endTheta_apply, smul_eq_mul]
  congr 1
  have : fderiv ℝ (endXmap I.P) q u = (u.1, I.P.gs • fderiv ℝ Xt q.2 u.2) := by
    rw [aek_endXmap_eq, fderiv_ptMap]
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply, this, endXmap, endX]

theorem aek_coFo_apply (I : ConstructionInput) (Fm : Fam) (i : Fin 6) (q u : E3 × C2) :
    aekCoFo I Fm i q ![u] = hv I.P Fm i (ptX I.P q) (udX I.P q u) := by
  unfold aekCoFo hv
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, endE_apply]

theorem aek_reading_theta (I : ConstructionInput) (Fm : Fam) (w : E7 → E3 × C2) (hw : ContDiff ℝ ∞ w)
    (ht : ∀ v, w v ∈ tubeDom I.P) (Φ : E7 → BulkCover I.D) (hΦs : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (hΦv : ∀ v, (Φ v).1 = I.N.lift Fm (w v)) (v : E7) :
    chartReading Φ (thetaCover I.D).val v = (aekThetaFo I Fm (w v)).compContinuousLinearMap (fderiv ℝ w v) := by
  refine aek_alt1_ext _ _ fun ξ => ?_
  have h1 : chartReading Φ (thetaCover I.D).val v ![ξ] =
      Existence.atPoint (thetaCover I.D).val (Φ v) ![mfderiv 𝓘₇ 𝓘₇ Φ v ξ] := by
    show ((thetaCover I.D).val (Φ v)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ v) ![ξ] = _
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact congrArg _ (funext fun j => by fin_cases j; rfl)
  rw [h1, aek_mfderiv_Phi I Fm w hw ht Φ hΦs hΦv v ξ,
    (bridge_vec I Fm (w v) (ht v) (Φ v) (hΦv v) (fderiv ℝ w v ξ)).1]
  have h2 : (aekThetaFo I Fm (w v)).compContinuousLinearMap (fderiv ℝ w v) ![ξ] =
      aekThetaFo I Fm (w v) ![fderiv ℝ w v ξ] := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, aek_comp_vec1]
  rw [h2, aek_thetaFo_apply]

theorem aek_reading_coframe (I : ConstructionInput) (Fm : Fam) (w : E7 → E3 × C2) (hw : ContDiff ℝ ∞ w)
    (ht : ∀ v, w v ∈ tubeDom I.P) (Φ : E7 → BulkCover I.D) (hΦs : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (hΦv : ∀ v, (Φ v).1 = I.N.lift Fm (w v)) (i : Fin 6) (v : E7) :
    chartReading Φ (coframeCover I.D i) v = (aekCoFo I Fm i (w v)).compContinuousLinearMap (fderiv ℝ w v) := by
  refine aek_alt1_ext _ _ fun ξ => ?_
  have h1 : chartReading Φ (coframeCover I.D i) v ![ξ] = eC i (Φ v) ![mfderiv 𝓘₇ 𝓘₇ Φ v ξ] := by
    show (coframeCover I.D i (Φ v)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ v) ![ξ] = _
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact congrArg _ (funext fun j => by fin_cases j; rfl)
  rw [h1, aek_mfderiv_Phi I Fm w hw ht Φ hΦs hΦv v ξ,
    (bridge_vec I Fm (w v) (ht v) (Φ v) (hΦv v) (fderiv ℝ w v ξ)).2 i, eLin_eq_hv]
  have h2 : (aekCoFo I Fm i (w v)).compContinuousLinearMap (fderiv ℝ w v) ![ξ] =
      aekCoFo I Fm i (w v) ![fderiv ℝ w v ξ] := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, aek_comp_vec1]
  rw [h2, aek_coFo_apply]

end Approx
end EinsteinSmallDiameter
