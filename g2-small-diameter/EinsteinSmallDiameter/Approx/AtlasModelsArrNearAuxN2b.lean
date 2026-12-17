import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN2a
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW3c

/-!
# Near-plane frame, part b: local invertibility of `Λ` and the transition `T`

* `nf_ift`: from `IsLocalDiffeomorphAt Λ w₀` and `Ψ p = h • Λ w₀` the transition `T = Λ⁻¹ ∘ (h⁻¹ •) ∘ Ψ` on an open
  `U ∋ p` with values in `B(0,1)`.
* `nf_translate_eq`: `endChartU(x₀, ψ₀)(v) = endChartU(x₀', ψ₀')(v − w₀)` for `tProj w₀ = 0`, `x₀' = x₀ + κ ghX3 (wProj w₀)`.
* `nf_Lam_ld`: `Λ` is a local diffeomorphism at `w₀ ∈ B(0,1)` with `tProj w₀ = 0` as soon as the chart re-centred at `w₀`
  satisfies `GHPt` (`endChartU_props`), by `coreMap ∘ Φ = bulkMap ∘ Λ`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N2a

open Construction Existence Nil Models AHEndModel EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `IsLocalDiffeomorphAt` is stable under eventual equality (copy of `sbluA_ild_congr`). -/
theorem nf_ild_congr {M N : Type} [TopologicalSpace M] [ChartedSpace E7 M] [TopologicalSpace N] [ChartedSpace E7 N]
    {f g : M → N} {x : M} (hf : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ f x) (h : g =ᶠ[nhds x] f) :
    IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ g x := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  obtain ⟨t, hts, hto, hxt⟩ := mem_nhds_iff.1 h
  refine ⟨Φ.restrOpen t hto, ?_, fun y hy ↦ ?_⟩
  · rw [PartialDiffeomorph.restrOpen_source]; exact ⟨hx, hxt⟩
  · rw [PartialDiffeomorph.restrOpen_source] at hy
    rw [PartialDiffeomorph.coe_restrOpen]
    exact (hts hy.2 : g y = f y).trans (hΦ hy.1)

/-- **Transition by the inverse function theorem.** -/
theorem nf_ift {I : ConstructionInput} (Ψ Λ : E7 → BulkCover I.D) (hΨ : ContMDiff 𝓘₇ 𝓘₇ ∞ Ψ) (p w₀ : E7)
    (hw₀ : w₀ ∈ ball (0 : E7) 1) (h : Pihat) (hld : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ Λ w₀)
    (hp : Ψ p = h • Λ w₀) :
    ∃ (T : E7 → E7) (U : Set E7), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ T U ∧ (∀ q ∈ U, T q ∈ ball (0 : E7) 1) ∧
      ∀ q ∈ U, Ψ q = h • Λ (T q) := by
  set L := hld.localInverse with hL
  set Ψ' : E7 → BulkCover I.D := fun q => h⁻¹ • Ψ q with hΨ'def
  have hg : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun x : BulkCover I.D => h⁻¹ • x) :=
    (bulk_contMDiffConstSMul I.D).contMDiff_const_smul h⁻¹
  have hΨ' : ContMDiff 𝓘₇ 𝓘₇ ∞ Ψ' := hg.comp hΨ
  have hΨ'p : Ψ' p = Λ w₀ := by
    simp only [hΨ'def, hp, inv_smul_smul]
  have hmem : Ψ' p ∈ L.source := by
    rw [hΨ'p]; exact hld.localInverse_mem_source
  have hTp : L (Λ w₀) = w₀ := hld.localInverse_left_inv hld.localInverse_mem_target
  set T : E7 → E7 := fun y => L (Ψ' y) with hT
  have hLc : ContinuousOn L L.source := hld.contMDiffOn_localInverse.continuousOn
  have hV : IsOpen (Ψ' ⁻¹' L.source) := hL ▸ L.open_source.preimage hΨ'.continuous
  have hTc : ContinuousOn T (Ψ' ⁻¹' L.source) := hLc.comp hΨ'.continuous.continuousOn (fun y hy ↦ hy)
  set U : Set E7 := Ψ' ⁻¹' L.source ∩ T ⁻¹' ball 0 1 with hU
  have hUo : IsOpen U := hTc.isOpen_inter_preimage hV isOpen_ball
  have hpU : p ∈ U := ⟨hmem, by
    show T p ∈ ball (0 : E7) 1
    simp only [hT, hΨ'p, hTp]; exact hw₀⟩
  have hsm : ContMDiffOn 𝓘₇ 𝓘₇ ∞ T U :=
    ContMDiffOn.comp (hld.contMDiffOn_localInverse) hΨ'.contMDiffOn (fun y hy ↦ hy.1)
  refine ⟨T, U, hUo, hpU, contMDiffOn_iff_contDiffOn.1 hsm, fun y hy ↦ hy.2, fun y hy ↦ ?_⟩
  have h1 : Λ (T y) = Ψ' y := hld.localInverse_right_inv hy.1
  calc Ψ y = h • (h⁻¹ • Ψ y) := (smul_inv_smul h _).symm
    _ = h • Λ (T y) := by rw [h1]

/-- The translation `v ↦ v − w₀` as a diffeomorphism of `ℝ⁷`. -/
noncomputable def nfTrans (w₀ : E7) : E7 ≃ₘ^∞⟮𝓘₇, 𝓘₇⟯ E7 where
  toEquiv := Equiv.subRight w₀
  contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

theorem nf_translate_eq {P : Params} {AH : AtiyahHitchinData} (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ)
    (w₀ : E7) (ht : tProj w₀ = 0) (v : E7) :
    endChartU P AH n₀ north x₀ ψ₀ s v =
      endChartU P AH n₀ north (x₀ + ghκ P s • ghX3 (wProj w₀)) (ψ₀ + ghκ P s * (wProj w₀).ofLp 0) s (v - w₀) := by
  unfold endChartU rawChart
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · have : chartT P n₀ s w₀ = 0 := by
      unfold chartT
      simp [ht]
    rw [map_sub, this, sub_zero]
  · refine congrArg AH.endMap ?_
    unfold ghF
    rw [map_sub, map_sub, smul_sub]
    refine congrArg₂ (ghZ north) ?_ ?_
    · abel
    · have e : (wProj v - wProj w₀).ofLp 0 = (wProj v).ofLp 0 - (wProj w₀).ofLp 0 := rfl
      rw [e]; ring

/-- **`Λ` is a local diffeomorphism at `w₀`** (`coreMap ∘ Φ = bulkMap ∘ Λ`; `Φ` is a local diffeomorphism at `w₀` because the
chart re-centred at `w₀` is the reference chart of `endChartU_props`). -/
theorem nf_Lam_ld {I : ConstructionInput} (d : CoreCover I.P I.AH) (Fm : Fam) {north : Bool} {x₀ : E3} {s ε : ℝ}
    (h : NfPt I north x₀ s ε) (n₀ : E3) (ψ₀ : ℝ) (Λ : E7 → BulkCover I.D) (hΛs : ContMDiff 𝓘₇ 𝓘₇ ∞ Λ)
    (hΛc : ∀ w, coreMap I Fm (nfPhi I d n₀ north x₀ ψ₀ s ε w) = bulkMap I (Λ w))
    (w₀ : E7) (hw₀ : w₀ ∈ ball (0 : E7) 1) (ht : tProj w₀ = 0) (x₁ : E3)
    (hx₁ : x₀ + ghκ I.P s • ghX3 (wProj w₀) = x₁) (hcen : GHPt I.P I.AH north x₁ s (I.P.gs * ‖x₁‖)) :
    IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ Λ w₀ := by
  set ψ₁ : ℝ := ψ₀ + ghκ I.P s * (wProj w₀).ofLp 0 with hψ₁
  obtain ⟨-, hsm, hinv⟩ := endChartU_props I.P I.AH n₀ north x₁ ψ₁ hcen
  have h0b : (0 : E7) ∈ ball (0 : E7) 1 := mem_ball_self one_pos
  have hld0 : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (endChartU I.P I.AH n₀ north x₁ ψ₁ s) 0 := by
    obtain ⟨eL, heL⟩ := hinv
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := ball (0 : E7) 1) hsm isOpen_ball h0b
      BoundarylessManifold.isInteriorPoint (by simp) (e := eL) heL
  have htr : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (nfTrans w₀) w₀ := (Diffeomorph.isLocalDiffeomorph (nfTrans w₀)) w₀
  have hcomp : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (endChartU I.P I.AH n₀ north x₁ ψ₁ s ∘ nfTrans w₀) w₀ := by
    refine IsLocalDiffeomorphAt.comp (hf := htr) (hg := ?_)
    have : nfTrans w₀ w₀ = 0 := sub_self w₀
    rw [this]; exact hld0
  have hE : endChartU I.P I.AH n₀ north x₀ ψ₀ s = endChartU I.P I.AH n₀ north x₁ ψ₁ s ∘ nfTrans w₀ := by
    funext v
    rw [nf_translate_eq (P := I.P) (AH := I.AH) n₀ north x₀ ψ₀ s w₀ ht v, hx₁]
    rfl
  have h1 : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (Subtype.val ∘ nfPhi I d n₀ north x₀ ψ₀ s ε) w₀ := by
    refine nf_ild_congr (f := endChartU I.P I.AH n₀ north x₀ ψ₀ s) (by rw [hE]; exact hcomp) ?_
    filter_upwards [isOpen_ball.mem_nhds hw₀] with v hv
    exact nfPhi_val_ball d h n₀ ψ₀ hv
  have hcontΦ : ContinuousAt (nfPhi I d n₀ north x₀ ψ₀ s ε) w₀ :=
    (nfPhi_smooth d h n₀ ψ₀).continuous.continuousAt
  have h2 : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (nfPhi I d n₀ north x₀ ψ₀ s ε) w₀ :=
    IsLocalDiffeomorphAt.of_comp_left h1
      (TauCeti.isLocalDiffeomorph_subtype_val (U := coreCoverOpens I.P I.AH) _) hcontΦ
  have h3 : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (coreMap I Fm ∘ nfPhi I d n₀ north x₀ ψ₀ s ε) w₀ :=
    IsLocalDiffeomorphAt.comp (hf := h2) (hg := coreMap_localDiffeo I Fm _)
  have h4 : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (bulkMap I ∘ Λ) w₀ :=
    nf_ild_congr h3 (Eventually.of_forall fun w => (hΛc w).symm)
  exact IsLocalDiffeomorphAt.of_comp_left h4 (bulkMap_localDiffeo I _) hΛs.continuous.continuousAt

end N2a
end ArrNear
end Approx
end EinsteinSmallDiameter
