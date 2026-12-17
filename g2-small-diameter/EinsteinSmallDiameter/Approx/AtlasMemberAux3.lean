import EinsteinSmallDiameter.Approx.AtlasMemberAux2
import EinsteinSmallDiameter.Approx.ShellSplit
import EinsteinSmallDiameter.Approx.Maps
import EinsteinSmallDiameter.Approx.ShellReduceAux5

/-!
# AtlasMemberAux3: `member_metric_compare` (proof by compactness modulo `coreGroup`)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.AtlasPartsAux Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem amem3_isInv_of_inj (M : E7 →L[ℝ] E7) (h : Function.Injective M) : M.IsInvertible := by
  refine ⟨(LinearEquiv.ofInjectiveEndo M.toLinearMap h).toContinuousLinearEquiv, ?_⟩
  ext v; rfl

theorem amem3_fi_nonneg (x : Alt 3) (w : E7) : 0 ≤ formInner x w w := by
  rw [formInner_apply, real_inner_self_eq_norm_sq]; positivity

/-- Invariance of the pointwise comparison under `coreGroup`. -/
theorem amem3_good_inv (P : Params) (AH : AtiyahHitchinData)
    (A B : TauCeti.RoughForm 𝓘₇ (CoreCover P AH) ℝ 3)
    (hAp : ∀ q, IsPositive (A q)) (hBp : ∀ q, IsPositive (B q))
    (hA : ∀ (g : coreGroup) (q : CoreCover P AH),
      TauCeti.mpullback 𝓘₇ 𝓘₇ (fun q' : CoreCover P AH ↦ g • q') A q = A q)
    (hB : ∀ (g : coreGroup) (q : CoreCover P AH),
      TauCeti.mpullback 𝓘₇ 𝓘₇ (fun q' : CoreCover P AH ↦ g • q') B q = B q)
    (c : ℝ) (g : coreGroup) (q : CoreCover P AH)
    (h : ∀ v : E7, c * formInner (A (g • q)) v v ≤ formInner (B (g • q)) v v) :
    ∀ v : E7, c * formInner (A q) v v ≤ formInner (B q) v v := by
  intro v
  set D := mfderiv 𝓘₇ 𝓘₇ (fun q' : CoreCover P AH ↦ g • q') q with hD
  have eA : A q = pullAlt D (A (g • q)) := by
    have := hA g q
    rw [← this]
    ext w
    rw [TauCeti.mpullback_apply]
    rfl
  have eB : B q = pullAlt D (B (g • q)) := by
    have := hB g q
    rw [← this]
    ext w
    rw [TauCeti.mpullback_apply]
    rfl
  have hpos : IsPositive (pullAlt D (A (g • q))) := by rw [← eA]; exact hAp q
  obtain ⟨B0, hB0⟩ := amem3_isInv_of_inj D (ShellReduceAux5.pullAlt_pos_inj hpos)
  let Be : E7 ≃L[ℝ] E7 := B0
  have hBe : (Be : E7 →L[ℝ] E7) = D := hB0
  rw [eA, eB, ← hBe, formInner_pullAlt (hAp _) Be, formInner_pullAlt (hBp _) Be]
  exact h (Be v)

theorem amem3_sublevel_compact (P : Params) (AH : AtiyahHitchinData) {b : ℝ} (hb : b < P.r1) :
    ∃ K : Set E3, IsCompact K ∧ (∀ n : E3, ∃ pp ∈ coreGroup, coreN pp n ∈ K) ∧
      IsCompact {q : CoreCover P AH | q.1.1 ∈ K ∧ P.gs * AH.r q.1.2 ≤ b} := by
  obtain ⟨K, hK, hKf⟩ := coreGroup_cocompact
  have hS : IsCompact {y : AH.Y | P.gs * AH.r y ≤ b} := by
    have hev : ∀ᶠ y in Filter.cocompact AH.Y, b / P.gs < AH.r y :=
      AH.r_tendsto.eventually (Filter.eventually_gt_atTop _)
    obtain ⟨T, hT, hTy⟩ := Filter.mem_cocompact.1 hev
    refine hT.of_isClosed_subset (isClosed_le (continuous_const.mul AH.r_continuous)
      continuous_const) fun y hy => ?_
    by_contra hyT
    have h := hTy hyT
    have : b < P.gs * AH.r y := by
      have := (div_lt_iff₀ P.gs_pos).1 h
      linarith
    exact absurd hy (not_le.2 this)
  refine ⟨K, hK, hKf, ?_⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert hK.prod hS using 1
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hq
    exact ⟨⟨q, lt_of_le_of_lt hq.2 hb⟩, hq, rfl⟩

theorem amem3_main (I : ConstructionInput) (F : Fam)
    (om : TauCeti.RoughForm 𝓘₇ I.sevenManifold.M ℝ 3) (hom : TauCeti.IsSmoothForm 𝓘₇ ∞ om)
    (hpos : ∀ x, IsPositive (om x)) (b : ℝ) (hb : b < I.P.r1) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 ≤ b → ∀ v : E7,
      c * formInner (phiProd I.P I.AH q) v v ≤
        formInner (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) om q) v v := by
  set ωF := TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) om with hωF
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (coreMap I F) := coreMap_smooth _ F
  have hld : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ (coreMap I F) := coreMap_localDiffeo _ F
  have hωsm : TauCeti.IsSmoothForm 𝓘₇ ∞ ωF := hom.mpullback hf0
  have hωpos : ∀ q, IsPositive (ωF q) := by
    intro q
    obtain ⟨B0, hB⟩ := hld.isInvertible_mfderiv (by simp) q
    let B : E7 ≃L[ℝ] E7 := B0
    have e : ωF q = pullAlt (B : E7 →L[ℝ] E7) (om (coreMap I F q)) := by
      ext v
      show om (coreMap I F q) (fun i => mfderiv 𝓘₇ 𝓘₇ (coreMap I F) q (v i)) = _
      rw [← hB]; rfl
    rw [e]
    exact csAux_isPositive_pullAlt (hpos _) B
  have hprodp := apa_phiProd_pos I.P I.AH
  have hprods := phiProd_smooth I.P I.AH
  have hinvA : ∀ (g : coreGroup) (q : CoreCover I.P I.AH),
      TauCeti.mpullback 𝓘₇ 𝓘₇ (fun q' : CoreCover I.P I.AH ↦ g • q') (phiProd I.P I.AH) q =
        phiProd I.P I.AH q := fun g q => phiProd_inv I.P I.AH g q
  have hinvB : ∀ (g : coreGroup) (q : CoreCover I.P I.AH),
      TauCeti.mpullback 𝓘₇ 𝓘₇ (fun q' : CoreCover I.P I.AH ↦ g • q') ωF q = ωF q := by
    intro g q
    have h1 := TauCeti.mpullback_comp (F := ℝ) (k := 3) (coreGroup_mdiff I.P I.AH g)
      (hf0.mdifferentiable (by simp)) om
    have h2 : (coreMap I F) ∘ (fun q' : CoreCover I.P I.AH ↦ g • q') = coreMap I F :=
      funext fun q' => coreMap_invariant I F g q'
    rw [h2] at h1
    exact (congrFun h1 q).symm
  obtain ⟨K, hK, hKf, hC⟩ := amem3_sublevel_compact I.P I.AH hb
  have hloc : ∀ q : CoreCover I.P I.AH, ∃ U ∈ 𝓝 q, ∃ c : ℝ, 0 < c ∧ ∀ q' ∈ U, ∀ v : E7,
      c * formInner (phiProd I.P I.AH q') v v ≤ formInner (ωF q') v v :=
    fun q => mem_local_compare _ _ hprods hωsm hprodp hωpos q
  choose U hU c hc0 hc using hloc
  obtain ⟨t, htC, htU⟩ := hC.elim_nhds_subcover U (fun q _ => hU q)
  set c0 : ℝ := 1 / (1 + ∑ q ∈ t, 1 / c q) with hc00
  have hs0 : 0 ≤ ∑ q ∈ t, 1 / c q := Finset.sum_nonneg fun q _ => by have := hc0 q; positivity
  have hcpos : 0 < c0 := by rw [hc00]; positivity
  have hcle : ∀ q ∈ t, c0 ≤ c q := by
    intro q hq
    have h1 : 1 / c q ≤ ∑ q ∈ t, 1 / c q :=
      Finset.single_le_sum (f := fun q => 1 / c q) (fun q _ => by have := hc0 q; positivity) hq
    rw [hc00, div_le_iff₀ (by positivity)]
    have := hc0 q
    calc (1 : ℝ) = c q * (1 / c q) := by field_simp
      _ ≤ c q * (1 + ∑ q ∈ t, 1 / c q) := by gcongr; linarith
  refine ⟨c0, hcpos, fun q hq v => ?_⟩
  obtain ⟨pp, hpp, hppK⟩ := hKf q.1.1
  set g : coreGroup := ⟨pp, hpp⟩ with hg
  have hgq : g • q ∈ {q : CoreCover I.P I.AH | q.1.1 ∈ K ∧ I.P.gs * I.AH.r q.1.2 ≤ b} := by
    refine ⟨hppK, ?_⟩
    show I.P.gs * I.AH.r (I.AH.rot (rho g) q.1.2) ≤ b
    rw [I.AH.r_rot]; exact hq
  obtain ⟨q', hq't, hgqU⟩ := Set.mem_iUnion₂.1 (htU hgq)
  have hgood : ∀ w : E7, c0 * formInner (phiProd I.P I.AH (g • q)) w w ≤ formInner (ωF (g • q)) w w := by
    intro w
    have h1 := hc q' (g • q) hgqU w
    have h2 : 0 ≤ formInner (phiProd I.P I.AH (g • q)) w w := by
      exact amem3_fi_nonneg _ w
    calc c0 * formInner (phiProd I.P I.AH (g • q)) w w
        ≤ c q' * formInner (phiProd I.P I.AH (g • q)) w w := by gcongr; exact hcle q' hq't
      _ ≤ _ := h1
  exact amem3_good_inv I.P I.AH (phiProd I.P I.AH) ωF hprodp hωpos hinvA hinvB c0 g q hgood v

end Approx
end EinsteinSmallDiameter
