import EinsteinSmallDiameter.Approx.ShellBoundsLeavesGlueAux1
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesGlueAux3

/-!
# Helpers for `ShellBoundsLeavesGlue`: `sblg_glue`, `sblg_compat_of_M`, `sblg_positive`
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable (I : ConstructionInput)

theorem sblga_glue {k : ℕ} (a : ℝ) (ha : I.P.R ≤ a) (ha1 : a < I.P.r1)
    (omB : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ k)
    (omC : Fam → TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k)
    (hB : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ omB) (hC : ∀ F, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (omC F))
    (invB : ∀ (g : Pihat) (p : BulkCover I.D), a < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) →
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p' : BulkCover I.D ↦ g • p') omB) p = atPoint omB p)
    (invC : ∀ F (g : coreGroup) (q : CoreCover I.P I.AH),
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (omC F)) q =
        atPoint (omC F) q)
    (compat : ∀ F (q : CoreCover I.P I.AH) (p : BulkCover I.D), a < I.P.gs * I.AH.r q.1.2 →
      I.N.ν F q = Quotient.mk _ p →
      ∃ U : Set (CoreCover I.P I.AH), IsOpen U ∧ q ∈ U ∧ ∃ ℓ : CoreCover I.P I.AH → BulkCover I.D,
        ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = p ∧ (∀ q' ∈ U, I.N.ν F q' = Quotient.mk _ (ℓ q')) ∧
        ∀ q' ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ omB) q' = atPoint (omC F) q') :
    ∃ om : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ k, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om ∧
      (∀ p : BulkCover I.D, a < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) om) p = atPoint omB p) ∧
      ∀ F (q : CoreCover I.P I.AH),
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) om) q = atPoint (omC F) q := by
  set V : Set (BulkCover I.D) := {p | a < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p)} with hVdef
  have hV : IsOpen V := isOpen_lt continuous_const ((continuous_rTot I.D).comp continuous_subtypeVal)
  have hRa : I.P.R < I.P.r1 := I.P.R_lt_r1
  refine sblga_descend (ι := Fam) (bulkMap I) (coreMap I) (bulkMap_localDiffeo I)
    (coreMap_localDiffeo I) V hV omB omC hB hC ?_ ?_ ?_ ?_
  · intro x
    by_cases hx : I.rM x < I.P.r1
    · obtain ⟨F, q, hq⟩ := coreMap_onto I x hx
      exact Or.inr ⟨F, q, hq⟩
    · push Not at hx
      obtain ⟨p, hp⟩ := bulkMap_onto I x (lt_of_lt_of_le hRa hx)
      refine Or.inl ⟨p, ?_, hp⟩
      show a < _
      have := bulkMap_radius I p
      rw [hp] at this
      exact lt_of_lt_of_le ha1 (hx.trans_eq this)
  · intro p hp p' hp' hpp
    obtain ⟨g, hg⟩ := sblga_bulkMap_eq I hpp
    refine ⟨V, hV, hp, fun y ↦ g • y, ((bulk_contMDiffConstSMul I.D).contMDiff_const_smul g).contMDiffOn,
      hg, fun y _ ↦ bulkMap_invariant I g y, fun y hy ↦ invB g y hy⟩
  · intro p hp i q hq
    obtain ⟨hqR, hν⟩ := sblga_coreMap_eq_bulkMap I hq
    have hqa : a < I.P.gs * I.AH.r q.1.2 := by
      have h1 := coreMap_radius I i q
      have h2 := bulkMap_radius I p
      rw [hq] at h1
      rw [← h1, h2]; exact hp
    obtain ⟨U, hU, hqU, ℓ, hℓ, hℓq, hℓν, hℓω⟩ := compat i q p hqa hν
    refine ⟨U ∩ {q' | I.P.R < I.P.gs * I.AH.r q'.1.2}, hU.inter (ConstructionInput.isOpen_overlapCover I.P I.AH),
      ⟨hqU, hqR⟩, ℓ, hℓ.mono Set.inter_subset_left, hℓq, fun y hy ↦ ?_,
      fun y hy ↦ hℓω y hy.1⟩
    exact (coreMap_bulkMap I i y (ℓ y) hy.2 (hℓν y hy.1)).symm
  · intro i i' q q' hq
    obtain ⟨hi, g, hg⟩ := sblga_coreMap_eq I hq
    subst hi
    exact ⟨Set.univ, isOpen_univ, trivial, fun y ↦ g • y,
      ((core_contMDiffConstSMul I.P I.AH).contMDiff_const_smul g).contMDiffOn, hg,
      fun y _ ↦ coreMap_invariant I i g y, fun y _ ↦ invC i g y⟩

theorem sblga_compat_of_M {k : ℕ} (om : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ k)
    (F : Fam) (q : CoreCover I.P I.AH) (p : BulkCover I.D) (hq : I.P.R < I.P.gs * I.AH.r q.1.2)
    (hν : I.N.ν F q = Quotient.mk _ p) :
    ∃ U : Set (CoreCover I.P I.AH), IsOpen U ∧ q ∈ U ∧ ∃ ℓ : CoreCover I.P I.AH → BulkCover I.D,
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = p ∧ (∀ q' ∈ U, I.N.ν F q' = Quotient.mk _ (ℓ q')) ∧
      ∀ q' ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ
        (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) om)) q' =
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) om) q' := by
  obtain ⟨ℓ, ⟨U, hU, hqU, hUsub, hℓ, hν'⟩, hℓq⟩ := lift_exists I F q hq p hν
  refine ⟨U, hU, hqU, ℓ, hℓ, hℓq, hν', fun q' hq' ↦ ?_⟩
  have hev : (bulkMap I ∘ ℓ) =ᶠ[nhds q'] coreMap I F := by
    filter_upwards [hU.mem_nhds hq'] with y hy
    exact (coreMap_bulkMap I F y (ℓ y) (hUsub hy) (hν' y hy)).symm
  have hℓd : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ q' :=
    (hℓ.contMDiffAt (hU.mem_nhds hq')).mdifferentiableAt (by simp)
  have hbd : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) (ℓ q') :=
    ((bulkMap_smooth I).contMDiffAt).mdifferentiableAt (by simp)
  show TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) om) q' =
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) om q'
  rw [← TauCeti.mpullback_comp_at hℓd hbd om]
  exact hev.mpullback_eq om

/-- The pull-back of a positive form by a local diffeomorphism at the point is positive iff the form is. -/
theorem sblga_pos_of_pull {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘(ℝ, E7) ∞ X]
    {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]
    (g : X → M) (x : X) (hg : IsLocalDiffeomorphAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ g x)
    (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3)
    (h : IsPositive (atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) g φ) x)) :
    IsPositive (φ (g x)) := by
  obtain ⟨B0, hB⟩ := hg.isInvertible_mfderiv (by simp)
  let B : E7 ≃L[ℝ] E7 := B0
  have h1 : atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) g φ) x =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 3) φ (g x)) := by
    ext v
    show φ (g x) (fun i ↦ mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) g x (v i)) = _
    rw [← hB]; rfl
  rw [h1] at h
  have := csAux_isPositive_pullAlt h B.symm
  have e : pullAlt ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (pullAlt (B : E7 →L[ℝ] E7)
      (atPoint (k := 3) φ (g x))) = atPoint (k := 3) φ (g x) := by
    ext v; simp [pullAlt]
  rw [e] at this
  exact this

theorem sblga_positive {K : ℝ → ℝ} (Cf : CoverForms I K) (φ : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ 3)
    (hB : ∀ p, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) φ) p = atPoint Cf.φB p)
    (hC : ∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) φ) q = atPoint (Cf.φC F) q) :
    ∀ x, IsPositive (φ x) := by
  intro x
  by_cases hx : I.rM x < I.P.r1
  · obtain ⟨F, q, rfl⟩ := coreMap_onto I x hx
    exact sblga_pos_of_pull (coreMap I F) q (coreMap_localDiffeo I F q) φ
      (by rw [hC F q]; exact Cf.positiveC F q)
  · push Not at hx
    obtain ⟨p, rfl⟩ := bulkMap_onto I x (lt_of_lt_of_le I.P.R_lt_r1 hx)
    exact sblga_pos_of_pull (bulkMap I) p (bulkMap_localDiffeo I p) φ
      (by rw [hB p]; exact Cf.positiveB p)

end Approx
end EinsteinSmallDiameter
