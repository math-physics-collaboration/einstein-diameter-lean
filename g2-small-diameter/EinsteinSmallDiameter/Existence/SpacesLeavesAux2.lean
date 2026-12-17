import EinsteinSmallDiameter.Existence.PackageFieldsAux
import EinsteinSmallDiameter.Existence.CoreMultiplierDefs
import EinsteinSmallDiameter.Existence.Data

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The metric `g_w(a,b) = ⟪A a, A b⟫` of a 3-form `w` (through its chosen frame). -/
noncomputable def slvMet (w : Alt 3) (a b : E7) : ℝ :=
  inner ℝ ((frame w : E7 ≃L[ℝ] E7) a) ((frame w : E7 ≃L[ℝ] E7) b)

theorem slv_met_frame (A : E7 ≃L[ℝ] E7) (a b : E7) :
    slvMet (pullAlt (A : E7 →L[ℝ] E7) stdPhi) a b = inner ℝ (A a) (A b) := by
  have hn := norm_frame_apply_eq A
  unfold slvMet
  set F := (frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi) : E7 ≃L[ℝ] E7) with hF
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (A a) (A b),
    ← map_add, ← map_add, hn, hn, hn]

theorem slv_met_pullAlt {w : Alt 3} (hw : IsPositive w) (S : E7 ≃L[ℝ] E7) (a b : E7) :
    slvMet (pullAlt (S : E7 →L[ℝ] E7) w) a b = slvMet w (S a) (S b) := by
  obtain ⟨A, rfl⟩ := hw
  have h1 : pullAlt (S : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi) =
      pullAlt ((S.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [← pullAlt_comp]; rfl
  rw [h1, slv_met_frame, slv_met_frame]
  rfl

theorem slv_contDiffOn_met :
    ContDiffOn ℝ ∞ (fun p : Alt 3 × (E7 × E7) => slvMet p.1 p.2.1 p.2.2) {p | IsPositive p.1} := by
  intro p hp
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame hp
  have hU1 : U ∈ 𝓝 p.1 := hU
  have hF1 : ContDiffAt ℝ ∞ (fun q : Alt 3 × (E7 × E7) => F q.1) p :=
    (hF.contDiffAt hU1).comp p contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun q : Alt 3 × (E7 × E7) =>
      inner ℝ (F q.1 q.2.1) (F q.1 q.2.2)) p :=
    (hF1.clm_apply (contDiffAt_fst.comp p contDiffAt_snd)).inner ℝ
      (hF1.clm_apply (contDiffAt_snd.comp p contDiffAt_snd))
  refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hev : ∀ᶠ q : Alt 3 × (E7 × E7) in 𝓝 p, q.1 ∈ U :=
    (continuous_fst.continuousAt.preimage_mem_nhds hU1)
  filter_upwards [hev] with q hq
  obtain ⟨A, hA, hAw⟩ := hFw q.1 hq
  show slvMet q.1 q.2.1 q.2.2 = inner ℝ (F q.1 q.2.1) (F q.1 q.2.2)
  have e : slvMet q.1 q.2.1 q.2.2 = inner ℝ (A q.2.1) (A q.2.2) := by
    rw [hAw, slv_met_frame]
  rw [e, ← hA]
  rfl

theorem slv_isSmoothForm_flatφ (D : G2Datum) (V : (x : D.M) → TangentSpace 𝓘₇ x)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7).prod 𝓘(ℝ, E7)) ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘₇ D.M))) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (flatφ D.φ V) := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  set e := trivializationAt E7 (TangentSpace 𝓘₇) x with he
  have hbase : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)
  have hφ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 D.smooth) x
  set rφ : D.M → Alt 3 := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (D.φ y) with hrφ
  have hrφs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3) ∞ rφ x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hφ' w
  set rW : D.M → E7 := fun y => e.continuousLinearMapAt ℝ y (V y) with hrW
  have hrWs : ContMDiffAt 𝓘₇ 𝓘₇ ∞ rW x := by
    have h1 := (contMDiffAt_section_iff (F := E7) (E := TangentSpace 𝓘₇) (n := ∞) (s := V) x).1
      (hV.contMDiffAt (x := x))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hbase] with y hy
    simp only [hrW]
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hy]
  have hpair : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3 × (E7 × E7)) ∞ (fun y => (rφ y, (rW y, v 0))) x :=
    hrφs.prodMk_space (hrWs.prodMk_space contMDiffAt_const)
  let Bf : ∀ y, y ∈ e.baseSet → (E7 ≃L[ℝ] E7) := fun y hy => (e.continuousLinearEquivAt ℝ y hy).symm
  have hBf : ∀ y (hy : y ∈ e.baseSet), ((Bf y hy : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      e.symmL ℝ y := fun y hy => Trivialization.symm_continuousLinearEquivAt_eq' e hy
  have hmem : ∀ y (hy : y ∈ e.baseSet), IsPositive (rφ y) := fun y hy => by
    have := isPositive_pullAlt (D.positive y) (Bf y hy)
    rw [hBf y hy] at this
    exact this
  have hUo : IsOpen {p : Alt 3 × (E7 × E7) | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have hGat : ContDiffAt ℝ ∞ (fun p : Alt 3 × (E7 × E7) => slvMet p.1 p.2.1 p.2.2)
      (rφ x, (rW x, v 0)) :=
    slv_contDiffOn_met.contDiffAt (hUo.mem_nhds
      (hmem x (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)))
  have hcomp := hGat.contMDiffAt.comp x hpair
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hbase] with y hy
  simp only [Function.comp]
  have h1 := slv_met_pullAlt (D.positive y) (Bf y hy) ((Bf y hy).symm (V y)) (v 0)
  have e1 : rW y = (Bf y hy).symm (V y) := by
    simp only [hrW, Bf, ContinuousLinearEquiv.symm_symm]
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hy]
    rfl
  have e2 : rφ y = pullAlt ((Bf y hy : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (D.φ y) := by
    rw [hBf y hy]
  have e3 : (Bf y hy) (v 0) = (e.symmL ℝ y) (v 0) := by
    rw [← hBf y hy]; rfl
  show slvMet (D.φ y) (V y) (e.symmL ℝ y (v 0)) = slvMet (rφ y) (rW y) (v 0)
  rw [e1, e2, h1]
  have e4 : (Bf y hy) ((Bf y hy).symm (V y)) = V y := ContinuousLinearEquiv.apply_symm_apply _ _
  exact congrArg₂ (fun a b => slvMet (atPoint (k := 3) D.φ y) a b) e4.symm e3.symm

end Existence
end EinsteinSmallDiameter
