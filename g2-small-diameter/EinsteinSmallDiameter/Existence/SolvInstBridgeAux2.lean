import EinsteinSmallDiameter.Existence.SolvInstOps
import EinsteinSmallDiameter.Existence.SolvInstBridgeAux
import EinsteinSmallDiameter.Existence.SolvInstBridgeAux3
import EinsteinSmallDiameter.Existence.SolvInstOpsAux3
import EinsteinSmallDiameter.Assembly.EinsteinAux

/-!
# Bridge, layer 2: helper facts for `SolvInstSpaces.lean`

Smooth vector fields are in every `Hˢ(TM)`; classes of the zero form; compatibility of `smH` with the
inclusions; smoothness of `P_φ w`; and three density lemmas (smooth objects are dense in `Hˢ`),
which are what `d4_P`, `d4_mu` need (the operators of an abstract `SolvOps` are known only on smooth
inputs).
-/

open scoped Manifold ContDiff Distributions
open Bundle TauCeti
set_option warn.classDefReducibility false
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

/-- Smooth vector fields are in every `Hˢ(TM)` (same proof as `memSobolev_ofSection`; a copy
of it works for `SolvInstOpsAux2.memSobolev_ofVF`). -/
theorem memSobolev_ofVF' {D : SevenManifold} (V : (x : D.M) → TangentSpace 𝓘₇ x)
    (hV : SmoothVF D V) (s : ℝ) : (vecSCP D).MemSobolev s (distOfV D V) := by
  have hu : (fun x => V x : (x : D.M) → TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) ∈
      SolvOpsAux.SmoothSec 7 (CoordinateSpace 7) (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) := hV
  exact (vecSCP D).memSobolev_iff_forall_isLocallySobolevAt.2 fun x =>
    SolvOpsAux.ofSection_isLocallySobolevAt hu s x

/-- **Proved (via `SolvOpsAux.smooth_dense`). Smooth `k`-forms are dense in `Hˢ(Λᵏ)`.** The classes `smH D k s w` of smooth forms
`w` have dense span, in fact are dense (the set is a linear subspace): `u` is in the closure.
TRUE (Sobolev spaces on a compact manifold: smooth sections are dense). Proof plan: Tau Ceti proves only
density of reconstructions of Schwartz tuples
(`TauCeti.SquareChartPartition.denseRange_sobolevReconstruction_toBesselPotentialSpaceCLM`), not their
identification with smooth sections. Identify: for compactly supported smooth `f_ij` in the charts
(dense in `H^s(E, ℂ)`) the reconstruction is the distribution of a smooth section (finite sum of
`ofSection` of the cutoff-and-frame pull-backs, via `chartDistributionCLM_ofSection_apply_apply`
and `SolvOpsAux.ofSection_isLocallySobolevAt`'s chart set-up), then continuity of the
reconstruction. -/
theorem smH_dense (D : SevenManifold) (k : ℕ) (s : ℝ) (u : HF D k s) :
    u ∈ closure {x | ∃ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w ∧ smH D k s w = x} := by
  refine closure_mono ?_ (SolvOpsAux.smooth_dense (formSCP D k) s u)
  rintro _ ⟨w', hw', hm, rfl⟩
  refine ⟨fun x => w' x, (SolvOpsAux.mem_SmF_iff _).1 hw', ?_⟩
  have hm' : (formSCP D k).MemSobolev s (distOf D (fun x => w' x)) := hm
  unfold smH
  rw [dif_pos hm']
  rfl

/-- Smooth vector fields are dense in `Hˢ(TM)` (as `smH_dense`). -/
theorem smV_dense (D : SevenManifold) (s : ℝ) (u : HVF D s) :
    u ∈ closure {x | ∃ V, SmoothVF D V ∧ smV D s V = x} := by
  refine closure_mono ?_ (SolvOpsAux.smooth_dense (vecSCP D) s u)
  rintro _ ⟨V', hV', hm, rfl⟩
  refine ⟨fun x => V' x, (SolvOpsAux.mem_SmVF_iff _).1 hV', ?_⟩
  have hm' : (vecSCP D).MemSobolev s (distOfV D (fun x => V' x)) := hm
  unfold smV
  rw [dif_pos hm']
  rfl

/-- Smooth functions are dense in `Hˢ(Λ⁰)`, as classes of
`RoughForm.ofFunction`. Same as `smH_dense` (0-forms are functions). -/
theorem smFun_dense (D : SevenManifold) (s : ℝ) (u : HF D 0 s) :
    u ∈ closure {x | ∃ f : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f ∧
      smH D 0 s (TauCeti.RoughForm.ofFunction 𝓘₇ f) = x} := by
  refine closure_mono ?_ (smH_dense D 0 s u)
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨fun x => w x 0, ?_, ?_⟩
  · rw [← TauCeti.isSmoothForm_ofFunction_iff, ← TauCeti.RoughForm.eq_ofFunction w]
    exact hw
  · rw [← TauCeti.RoughForm.eq_ofFunction w]

/-- The class of the zero form is `0`. -/
theorem smH_zero (D : SevenManifold) (k : ℕ) (s : ℝ) : smH D k s (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ k) = 0 := by
  unfold smH
  split_ifs with h
  · apply (formSCP D k).toDistribution_injective s
    rw [(formSCP D k).toDistribution_ofMemSobolev s h]
    have : distOf D (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ k) = 0 := BundleDistribution.ofSection_zero
    rw [this]
    simp
  · rfl

/-- The inclusion `Hˢ ⊆ Hʳ` maps the class of a smooth form to its class. -/
theorem smH_incl {D : SevenManifold} {k : ℕ} {s r : ℝ} (hrs : r ≤ s) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    (formSCP D k).inclusion hrs (smH D k s w) = smH D k r w := by
  have h1 := memSobolev_ofSection D w hw s
  have h2 := memSobolev_ofSection D w hw r
  unfold smH
  rw [dif_pos h1, dif_pos h2]
  exact (formSCP D k).inclusion_ofMemSobolev hrs h1

variable {D : G2Datum}

/-- `P_φ` maps smooth 3-forms to smooth 4-forms (via the weak form of `P`). -/
theorem isSmoothForm_P (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (D.P w) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  have hd := SolvOpsAux.isWeakOp_d (D := D.toSevenManifold) o (k := 3) (by norm_num)
  have hA := SolvOpsAux.isWeakOp_pt (SolvOpsAux.smoothHom_form (SolvOpsAux.dThetaL D) (SolvOpsAux.isSmoothForm_dThetaL D))
  have hA' := (hA.smul (-D.τ₀) (SolvOpsAux.smF_smul (-D.τ₀))).mono (r' := ((1 : ℕ) : ℝ)) (by norm_num)
  have hsum := SolvOpsAux.IsWeakOp.add SolvOpsAux.smF_locInt SolvOpsAux.smF_add hd hA'
  have hP : SolvOpsAux.IsWeakOp 7 (FormFibre 3) (FormFibre 4) (SolvOpsAux.SmF D.toSevenManifold 3)
      (SolvOpsAux.SmF D.toSevenManifold 4) ((1 : ℕ) : ℝ) (fun w => D.P w) := by
    refine hsum.congr fun w _ => ?_
    funext x
    simp only [G2Datum.P, atPoint, neg_smul]
    rfl
  obtain ⟨_, -, -, hmem⟩ := hP
  exact (SolvOpsAux.mem_SmF_iff _).1 (hmem w ((SolvOpsAux.mem_SmF_iff w).2 hw)).1

end Existence
end EinsteinSmallDiameter
