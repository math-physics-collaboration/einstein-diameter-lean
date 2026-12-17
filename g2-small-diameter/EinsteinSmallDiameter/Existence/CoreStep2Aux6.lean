import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB1

/-!
# Continuity of `|sliceY ζ|²` for forms of any degree (helper of `CoreStep2.lean`)

Copy of `CoreHodgeNAuxB.slice_inner_continuous_aux` (degree 1 there) for every degree `k`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep2Aux
open Construction CoreProduct CoreFrame CoreHodgeNAuxB

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

theorem slice_inner_continuous_k {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) :
    Continuous fun q : E3 × Y.ah.Y =>
      TauCeti.alternatingFormInner (TangentSpace 𝓘₄ q.2) k (sliceY Y ζ q.1 q.2)
        (sliceY Y ζ q.1 q.2) := by
  refine continuous_iff_continuousAt.2 fun q0 => ?_
  obtain ⟨e, he1, he2, -, -⟩ := TauCeti.Manifold.exists_contMDiff_geodesicFrame (I := 𝓘₄)
    (M := Y.ah.Y) (adaptedBasis Y q0.2)
  have hζ0 : TauCeti.IsSmoothForm 𝓘₇ 0 ζ := hζ.of_le (by simp)
  have hev : ∀ᶠ q : E3 × Y.ah.Y in 𝓝 q0, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ q.2) k
      (sliceY Y ζ q.1 q.2) (sliceY Y ζ q.1 q.2) =
      ∑ s : Set.powersetCard (Fin 4) k,
        (atPoint ζ q (fun j => incYL (e (Set.powersetCard.ofFinEmbEquiv.symm s j) q.2))) ^ 2 := by
    filter_upwards [continuous_snd.continuousAt.eventually he2] with q ⟨b', hb'⟩
    rw [TauCeti.alternatingFormInner_eq_sum b']
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : sliceY Y ζ q.1 q.2 (b' ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
        atPoint ζ q (fun j => incYL (e (Set.powersetCard.ofFinEmbEquiv.symm s j) q.2)) := by
      have hf : (fun j => incYL (b' (Set.powersetCard.ofFinEmbEquiv.symm s j))) =
          fun j => incYL (e (Set.powersetCard.ofFinEmbEquiv.symm s j) q.2) :=
        funext fun j => by simp only [hb']
      rw [← hf]
      rfl
    rw [h1, sq]
  refine ContinuousAt.congr ?_ (hev.mono fun q hq => hq.symm)
  refine tendsto_finsetSum _ fun s _ => ContinuousAt.pow ?_ 2
  set t := Set.powersetCard.ofFinEmbEquiv.symm s with ht
  have hsrc : ∀ᶠ q : E3 × Y.ah.Y in 𝓝 q0, q.2 ∈ (chartAt E4 q0.2).source :=
    continuous_snd.continuousAt.eventually ((chartAt E4 q0.2).open_source.mem_nhds (mem_chart_source E4 q0.2))
  have hv : ∀ j, Filter.Tendsto (fun q : E3 × Y.ah.Y =>
      (⟨q, incYL (e (t j) q.2)⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))) (𝓝 q0)
      (𝓝 ⟨q0, incYL (e (t j) q0.2)⟩) := by
    intro j
    have hcs : ContinuousAt (fun y : Y.ah.Y => (⟨y, e (t j) y⟩ : TangentBundle 𝓘₄ Y.ah.Y)) q0.2 :=
      (he1 (t j)).continuous.continuousAt
    have hcs2 := (FiberBundle.continuousAt_section E4 (E := TangentSpace 𝓘₄) (s := fun y => e (t j) y) q0.2).1 hcs
    refine (FiberBundle.continuousAt_section E7 (E := TangentSpace 𝓘₇)
      (s := fun q : E3 × Y.ah.Y => incYL (e (t j) q.2)) q0).2 ?_
    have hc : ContinuousAt (fun q : E3 × Y.ah.Y => e37 ((0 : E3),
        (trivializationAt E4 (TangentSpace 𝓘₄) q0.2 ⟨q.2, e (t j) q.2⟩).2)) q0 :=
      ((e37 : E3 × E4 →L[ℝ] E7).continuous.continuousAt).comp
        (continuousAt_const.prodMk (hcs2.comp continuous_snd.continuousAt))
    refine hc.congr ?_
    filter_upwards [hsrc] with q hq
    have hqs : q ∈ (chartAt E7 q0).source := by
      have := (mem_extChartAt_source_cp Y q0 q).2 hq
      simpa [extChartAt] using this
    have h1 := triv_snd_tangent (I := 𝓘₇) q0 q (incYL (e (t j) q.2)) hqs
    have h2 := triv_snd_tangent (I := 𝓘₄) q0.2 q.2 (e (t j) q.2) hq
    have h3 := mfderiv_chart_incl Y q0 q.1 q.2 hq (e (t j) q.2)
    exact (congrArg (fun z => e37 ((0 : E3), z)) h2).trans (h3.symm.trans h1.symm)
  have := hζ0.tendsto_apply (x := id) (x₀ := q0) (l := 𝓝 q0) (v := fun q j => incYL (e (t j) q.2))
    (v₀ := fun j => incYL (e (t j) q0.2)) Filter.tendsto_id hv
  exact this

end CoreStep2Aux
end Existence
end EinsteinSmallDiameter
