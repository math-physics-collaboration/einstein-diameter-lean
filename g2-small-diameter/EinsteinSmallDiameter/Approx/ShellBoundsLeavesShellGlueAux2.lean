import EinsteinSmallDiameter.Approx.ShellBoundsLeavesShellGlueAux1
import EinsteinSmallDiameter.Approx.BulkTorsionReduce

/-!
# Generic lift and transfer lemmas for `ShellBoundsLeavesShellGlue`

* `sblsga_lift_props`: a local lift `ℓ` of `ν_F` near a core point `q` with `g_s r_Y(q) > R` satisfies
  `bulkMap ∘ ℓ = coreMap F` on an open neighbourhood `W` of `q`, is smooth there and has invertible differential at `q`.
* `sblsga_pull_apply`, `sblsga_pos_descent`: pointwise form of the pull-back by a local diffeomorphism, positivity descends.
* `sblsga_nat_eq`: `ℓ^*bulkMap^*om = coreMap F^*om` on `W`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sblsga_lift_props (I : ConstructionInput) (F : Fam) (q : CoreCover I.P I.AH) (p : BulkCover I.D)
    {U : Set (CoreCover I.P I.AH)} (hU : IsOpen U) (hqU : q ∈ U) (ℓ : CoreCover I.P I.AH → BulkCover I.D)
    (hℓ : ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U) (hlq : ℓ q = p)
    (hν : ∀ q' ∈ U, I.N.ν F q' = Quotient.mk _ (ℓ q')) (hR : I.P.R < I.P.gs * I.AH.r q.1.2) :
    ∃ W : Set (CoreCover I.P I.AH), IsOpen W ∧ q ∈ W ∧ W ⊆ U ∧
      (∀ q' ∈ W, ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ q' ∧ bulkMap I (ℓ q') = coreMap I F q') ∧
      (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ q).IsInvertible := by
  have hopen : IsOpen {q' : CoreCover I.P I.AH | I.P.R < I.P.gs * I.AH.r q'.1.2} :=
    isOpen_lt continuous_const (continuous_const.mul
      (I.AH.r_continuous.comp (continuous_snd.comp continuous_subtypeVal)))
  refine ⟨U ∩ {q' | I.P.R < I.P.gs * I.AH.r q'.1.2}, hU.inter hopen, ⟨hqU, hR⟩, Set.inter_subset_left,
    fun q' hq' ↦ ⟨hℓ.contMDiffAt (hU.mem_nhds hq'.1), (coreMap_bulkMap I F q' (ℓ q') hq'.2 (hν q' hq'.1)).symm⟩,
    ?_⟩
  have hW : ∀ᶠ q' in nhds q, bulkMap I (ℓ q') = coreMap I F q' := by
    filter_upwards [(hU.inter hopen).mem_nhds (show q ∈ U ∩ {q' | I.P.R < I.P.gs * I.AH.r q'.1.2} from ⟨hqU, hR⟩)]
      with q' hq'
    exact (coreMap_bulkMap I F q' (ℓ q') hq'.2 (hν q' hq'.1)).symm
  have hℓq : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ q := hℓ.contMDiffAt (hU.mem_nhds hqU)
  have hd1 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ q := hℓq.mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) (ℓ q) :=
    (bulkMap_smooth I (ℓ q)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp q hd2 hd1
  have hev : (bulkMap I ∘ ℓ) =ᶠ[nhds q] coreMap I F := hW
  have hC := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7)) hev
  obtain ⟨A, hA⟩ := (bulkMap_localDiffeo I).isInvertible_mfderiv (by simp) (ℓ q)
  obtain ⟨C, hC'⟩ := (coreMap_localDiffeo I F).isInvertible_mfderiv (by simp) q
  let A0 : E7 ≃L[ℝ] E7 := A
  let C0 : E7 ≃L[ℝ] E7 := C
  refine ⟨C0.trans A0.symm, ?_⟩
  ext v
  have hA1 := congrArg (fun L => L ((mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ q) v)) hA
  have hC1 := congrArg (fun L => L v) hC'
  have e1 := congrArg (fun L => L v) hC
  have e2 := congrArg (fun L => L v) hcomp
  have h1 : A0 ((mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ q) v) = C0 v :=
    hA1.trans ((e2.symm.trans e1).trans hC1.symm)
  show A0.symm (C0 v) = _
  rw [← h1]
  exact A0.symm_apply_apply _

theorem sblsga_pull_apply {X Y : Type} [TopologicalSpace X] [ChartedSpace E7 X] [TopologicalSpace Y]
    [ChartedSpace E7 Y] {k : ℕ} (f : X → Y) (om : TauCeti.RoughForm 𝓘(ℝ, E7) Y ℝ k) (x : X) (B : E7 ≃L[ℝ] E7)
    (hB : (B : E7 →L[ℝ] E7) = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) f x) :
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) f om) x = pullAlt (B : E7 →L[ℝ] E7) (atPoint om (f x)) := by
  ext v
  show om (f x) (fun i => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) f x (v i)) = _
  rw [← hB]; rfl

theorem sblsga_pos_descent {w : Alt 3} (B : E7 ≃L[ℝ] E7) (h : IsPositive (pullAlt (B : E7 →L[ℝ] E7) w)) :
    IsPositive w := by
  have h1 := csAux_isPositive_pullAlt h B.symm
  have e : pullAlt (B.symm : E7 →L[ℝ] E7) (pullAlt (B : E7 →L[ℝ] E7) w) = w := by
    rw [← pullAlt_comp]
    have : (B : E7 →L[ℝ] E7).comp (B.symm : E7 →L[ℝ] E7) = ContinuousLinearMap.id ℝ E7 := by ext v; simp
    rw [this, pullAlt_id]
  rwa [e] at h1

theorem sblsga_nat_eq (I : ConstructionInput) (F : Fam) {k : ℕ} (om : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ k)
    (ℓ : CoreCover I.P I.AH → BulkCover I.D) {W : Set (CoreCover I.P I.AH)} (hW : IsOpen W)
    (hl : ∀ q' ∈ W, ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ q' ∧ bulkMap I (ℓ q') = coreMap I F q') (q' : CoreCover I.P I.AH)
    (hq' : q' ∈ W) :
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) om)) q' =
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) om) q' := by
  have hev : (bulkMap I ∘ ℓ) =ᶠ[nhds q'] coreMap I F := by
    filter_upwards [hW.mem_nhds hq'] with y hy
    exact (hl y hy).2
  have h1 := TauCeti.mpullback_comp_at (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E7))
    ((hl q' hq').1.mdifferentiableAt (by simp)) ((bulkMap_smooth I (ℓ q')).mdifferentiableAt (by simp)) om
  have h2 := hev.mpullback_eq (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7)) om
  exact h1.symm.trans h2

end Approx
end EinsteinSmallDiameter
