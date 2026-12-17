import EinsteinSmallDiameter.Assembly.MetricRescale
import EinsteinSmallDiameter.Existence.Data
import EinsteinSmallDiameter.Existence.ThetaSmooth

/-!
# The metric of a positive 3-form


For a positive 3-form `ω = A^*φ₀` on `ℝ⁷` (`Existence.IsPositive`, chosen frame
`Existence.frame ω = A`) the metric is `g_ω(u,v) = ⟪A u, A v⟫`. It does not depend on the choice of
`A` because the stabiliser of `φ₀` in `GL(7)` lies in `O(7)` (`Existence.norm_frame_apply_eq`, file `Existence/G2Frame.lean`). For a smooth positive 3-form `φ` on a
manifold modelled on `E7` this gives a smooth Riemannian metric `formMetric` (lemma
`formInner_contMDiff`).

Lemmas `formInner_contMDiff`, `exists_formInner_add_le`: proved.
Smoothness of the sum is `TauCeti.IsSmoothForm.add`.
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Bundle Filter Metric

namespace EinsteinSmallDiameter
namespace Assembly

open Existence

/-- The inner product `g_w(u,v) = ⟪A u, A v⟫` of a 3-form `w` on `ℝ⁷`, `A = frame w` (meaningful for
positive `w`; for non-positive `w` the junk frame is the identity and this is the Euclidean product). -/
noncomputable def formInner (w : Alt 3) : E7 →L[ℝ] E7 →L[ℝ] ℝ :=
  (innerSL ℝ (E := E7)).bilinearComp ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
    ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)

theorem formInner_apply (w : Alt 3) (u v : E7) :
    formInner w u v = ⟪(frame w) u, (frame w) v⟫ := rfl

theorem formInner_symm (w : Alt 3) (u v : E7) : formInner w u v = formInner w v u := by
  simp only [formInner_apply, real_inner_comm]

theorem formInner_pos (w : Alt 3) (v : E7) (hv : v ≠ 0) : 0 < formInner w v v := by
  rw [formInner_apply, real_inner_self_eq_norm_sq]
  have : (frame w) v ≠ 0 := fun h ↦ hv ((frame w).map_eq_zero_iff.1 h)
  positivity

/-- The unit ball of `g_w` is bounded: it lies in the closed ball of radius `‖A⁻¹‖`. -/
theorem formInner_isVonNBounded (w : Alt 3) :
    Bornology.IsVonNBounded ℝ {v : E7 | formInner w v v < 1} := by
  rw [NormedSpace.isVonNBounded_iff]
  refine (Metric.isBounded_closedBall (x := (0 : E7))
    (r := ‖(((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)‖)).subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq, formInner_apply, real_inner_self_eq_norm_sq] at hv
  have h1 : ‖(frame w) v‖ ≤ 1 := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg ((frame w) v)]
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖v‖ = ‖((frame w).symm : E7 →L[ℝ] E7) ((frame w) v)‖ := by simp
    _ ≤ ‖(((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)‖ * ‖(frame w) v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)‖ * 1 := by gcongr
    _ = _ := mul_one _

/-- For an automorphism `A`, `g_{A^*φ₀}(u,v) = ⟪Au, Av⟫` (frame independence, polarised). -/
theorem formInner_frame (A : E7 ≃L[ℝ] E7) (u v : E7) :
    formInner (pullAlt (A : E7 →L[ℝ] E7) stdPhi) u v = ⟪A u, A v⟫ := by
  rw [formInner_apply]
  set F := frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi)
  have h := norm_frame_apply_eq A
  have key : ∀ a b : E7, ⟪F a, F b⟫ = ⟪A a, A b⟫ := by
    intro a b
    have h1 := real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (F a) (F b)
    have h2 := real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (A a) (A b)
    rw [← map_add] at h1 h2
    rw [h1, h2, h, h a, h b]
  exact key u v

/-- Pull-back of a positive form by an automorphism is positive. -/
theorem isPositive_pullAlt {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) :
    IsPositive (pullAlt (B : E7 →L[ℝ] E7) w) := by
  obtain ⟨A, rfl⟩ := hw
  refine ⟨B.trans A, ?_⟩
  rw [← pullAlt_comp]; rfl

/-- Equivariance: `g_{B^*w}(u,v) = g_w(Bu,Bv)` for positive `w`. -/
theorem formInner_pullAlt {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) (u v : E7) :
    formInner (pullAlt (B : E7 →L[ℝ] E7) w) u v = formInner w (B u) (B v) := by
  obtain ⟨A, rfl⟩ := hw
  have : pullAlt (B : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi) =
      pullAlt ((B.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [← pullAlt_comp]; rfl
  rw [this, formInner_frame, formInner_frame]
  rfl

/-- `w ↦ g_w` is smooth near every positive form (smooth local frames). -/
theorem contDiffAt_formInner {w₀ : Alt 3} (h₀ : IsPositive w₀) :
    ContDiffAt ℝ ∞ formInner w₀ := by
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame h₀
  have h1 : ContDiffOn ℝ ∞ (fun w => (ContinuousLinearMap.precomp ℝ (F w)).comp
      ((innerSL ℝ (E := E7)).comp (F w))) U :=
    (ContinuousLinearMap.contDiff_precomp_comp.comp_contDiffOn
      (contDiffOn_const.prodMk hF) : _)
  refine (h1.contDiffAt hU).congr_of_eventuallyEq ?_
  filter_upwards [hU] with w hw
  obtain ⟨A, hA, hwA⟩ := hFw w hw
  ext u v
  have := formInner_frame A u v
  rw [← hwA] at this
  rw [this, ← hA]
  rfl


/-- `φ₀` is positive. -/
theorem isPositive_stdPhi : IsPositive stdPhi :=
  ⟨ContinuousLinearEquiv.refl ℝ E7, by ext v; rfl⟩

/-- Uniform bound on the frame of `φ₀ + β` for small `β`. -/
theorem exists_frame_bound : ∃ δ > 0, ∀ β : Alt 3, ‖β‖ ≤ δ →
    IsPositive (stdPhi + β) ∧ ∀ u : E7, ‖frame (stdPhi + β) u‖ ≤ 2 * ‖u‖ := by
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame isPositive_stdPhi
  have hc : ContinuousAt F stdPhi := (hF.contDiffAt hU).continuousAt
  have h1 : ∀ᶠ w in nhds stdPhi, w ∈ U ∧ dist (F w) (F stdPhi) < 1 :=
    (Filter.eventually_of_mem hU fun _ h => h).and (hc.eventually (ball_mem_nhds _ one_pos))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨A₀, hA₀, hφ₀⟩ := hFw stdPhi (mem_of_mem_nhds hU)
  have hnorm₀ : ∀ u, ‖F stdPhi u‖ = ‖u‖ := by
    intro u
    have e1 := norm_frame_apply_eq (ContinuousLinearEquiv.refl ℝ E7) u
    have e2 := norm_frame_apply_eq A₀ u
    rw [← hφ₀] at e2
    have e3 : pullAlt ((ContinuousLinearEquiv.refl ℝ E7 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi = stdPhi := by
      ext v; rfl
    rw [e3] at e1
    rw [← hA₀]
    simp only [ContinuousLinearEquiv.coe_coe] 
    rw [← e2, e1]; simp
  refine ⟨ε / 2, half_pos hε, fun β hβ => ?_⟩
  have hd : dist (stdPhi + β) stdPhi < ε := by
    rw [dist_eq_norm, add_sub_cancel_left]; linarith
  obtain ⟨hwU, hwF⟩ := hball hd
  obtain ⟨D, hD, hwD⟩ := hFw _ hwU
  refine ⟨⟨D, hwD⟩, fun u => ?_⟩
  have e := norm_frame_apply_eq D u
  rw [← hwD] at e
  rw [e, ← ContinuousLinearEquiv.coe_coe, hD]
  have h2 : ‖(F (stdPhi + β) - F stdPhi) u‖ ≤ ‖u‖ := by
    calc _ ≤ ‖F (stdPhi + β) - F stdPhi‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖u‖ := by gcongr; rw [← dist_eq_norm]; exact hwF.le
      _ = ‖u‖ := one_mul _
  have h3 : F (stdPhi + β) u = F stdPhi u + (F (stdPhi + β) - F stdPhi) u := by simp
  rw [h3]
  calc _ ≤ ‖F stdPhi u‖ + ‖(F (stdPhi + β) - F stdPhi) u‖ := norm_add_le _ _
    _ ≤ 2 * ‖u‖ := by rw [hnorm₀]; linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]

/-- **A1.** For a smooth 3-form `φ` on `M` which is positive at every point, the field of
bilinear forms `x ↦ g_{φ(x)}` is smooth (as a section of the bundle of bilinear forms on `TM`).

Proof plan: (1) on the open set `{IsPositive}` (L2: `Existence.isOpen_setOf_isPositive`), there are
local smooth frames `w ↦ A(w)` with `w = A(w)^*φ₀` (L2: `Existence.exists_local_frame`); (2) by
frame independence (`Existence.norm_frame_apply_eq`) `formInner w u v = ⟪A(w)u, A(w)v⟫` locally, a
smooth function of `w`; (3) compose with the smooth form `φ` read in charts (`TauCeti.IsSmoothForm`;
in the trivial charts of `TangentSpace 𝓘(ℝ,E7)` the total-space map is `x ↦ (x, formInner (φ x))`,
use `contMDiff_totalSpace`-type lemmas of `Mathlib.Geometry.Manifold.VectorBundle.Basic`). -/
theorem formInner_contMDiff (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3)
    (hφ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ) (hpos : ∀ x, IsPositive (φ x)) :
    ContMDiff 𝓘(ℝ, E7) (𝓘(ℝ, E7).prod 𝓘(ℝ, E7 →L[ℝ] E7 →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E7 →L[ℝ] E7 →L[ℝ] ℝ)
        (E := fun b : M ↦ TangentSpace 𝓘(ℝ, E7) b →L[ℝ] TangentSpace 𝓘(ℝ, E7) b →L[ℝ] ℝ) x
        (formInner (φ x))) := by
  intro x₀
  refine (contMDiffAt_section_iff x₀).2 ?_
  rw [TauCeti.isSmoothForm_def] at hφ
  have h1 := hφ x₀
  rw [contMDiffAt_section_iff x₀] at h1
  simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd] at h1
  set e := trivializationAt E7 (TangentSpace 𝓘(ℝ, E7) : M → Type) x₀ with he
  have hbase : e.baseSet ∈ nhds x₀ :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E7 (TangentSpace 𝓘(ℝ, E7) : M → Type) x₀)
  have hex : ∀ x ∈ e.baseSet, ∃ B : E7 ≃L[ℝ] E7, (B : E7 →L[ℝ] E7) = e.symmL ℝ x := by
    intro x hx
    refine ⟨(e.continuousLinearEquivAt ℝ x hx).symm, ?_⟩
    exact Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) e hx
  obtain ⟨B₀, hB₀⟩ := hex x₀ (mem_baseSet_trivializationAt E7 (TangentSpace 𝓘(ℝ, E7) : M → Type) x₀)
  have hpos₀ : IsPositive ((φ x₀).compContinuousLinearMap (e.symmL ℝ x₀)) := by
    rw [← hB₀]; exact isPositive_pullAlt (hpos x₀) B₀
  have hG := ContDiffAt.comp_contMDiffAt (f := fun x => (φ x).compContinuousLinearMap (e.symmL ℝ x))
    (g := formInner) (contDiffAt_formInner hpos₀) h1
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [hbase] with x hx
  obtain ⟨B, hB⟩ := hex x hx
  have hx' : x ∈ (chartAt E7 x₀).source := by simpa [he] using hx
  have hQ : tangentCoordChange 𝓘(ℝ, E7) x₀ x x = e.symmL ℝ x :=
    (TangentBundle.symmL_trivializationAt_eq_core hx').symm
  ext v w
  refine (trivializationAt_bilinearForm_apply hx' _ v w).trans ?_
  change _ = formInner ((φ x).compContinuousLinearMap (e.symmL ℝ x)) v w
  rw [hQ, ← hB]
  exact (formInner_pullAlt (hpos x) B v w).symm


/-- **Node A1.** The smooth Riemannian metric `g_φ` of a smooth positive 3-form `φ`. -/
noncomputable def formMetricOf (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3)
    (hφ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ) (hpos : ∀ x, IsPositive (φ x)) : Metric7 M where
  inner x := formInner (φ x)
  symm x u v := formInner_symm (φ x) u v
  pos x v hv := formInner_pos (φ x) v hv
  isVonNBounded x := formInner_isVonNBounded (φ x)
  contMDiff := formInner_contMDiff φ hφ hpos

/-- The metric `g_{φ_app}` of a datum (`G2Datum.φ`). -/
noncomputable def formMetric (D : G2Datum) : Metric7 D.M :=
  formMetricOf D.φ D.smooth D.positive

theorem formMetricOf_inner (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) (hφ hpos) (x : M) (u v : E7) :
    (formMetricOf φ hφ hpos).inner x u v = formInner (φ x) u v := rfl

/-- **A4 (pointwise `G₂` algebra).** There is `δ > 0` such that if `w` is positive and
`|η|_{g_w} ≤ δ` (`formNorm`), then `w + η` is positive and `g_{w+η} ≤ 4 g_w`.

True: by `GL(7)`-equivariance (`formNorm (A^*φ₀) η = ‖(A⁻¹)^*η‖`, frame independence
`Existence.formNorm_eq`) it suffices to treat `w = φ₀`; positivity of `φ₀ + η'` for small `η'` is
openness of the orbit (L2: `Existence.exists_isPositive_add`), and `g_{φ₀+η'} → g_{φ₀}` as `η' → 0`
because a local smooth frame `A(w)` with `A(φ₀) = 1` exists (`Existence.exists_local_frame`);
take `δ` with `‖A(φ₀+η')‖ ≤ 2` for `‖η'‖ ≤ δ`. Then for `w = B^*φ₀`,
`w + η = (A(φ₀+η')B)^*φ₀` with `η' = (B⁻¹)^*η`, and `g_{w+η}(v,v) = ‖A(φ₀+η')Bv‖² ≤ 4‖Bv‖²`. -/
theorem exists_formInner_add_le :
    ∃ δ > 0, ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ v : E7, formInner (w + η) v v ≤ 2 ^ 2 * formInner w v v := by
  obtain ⟨δ, hδ, hb⟩ := exists_frame_bound
  refine ⟨δ, hδ, fun w η hw hη => ?_⟩
  set A := frame w with hA
  have hwA : w = pullAlt (A : E7 →L[ℝ] E7) stdPhi := frame_spec hw
  set β := pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η with hβ
  have hnβ : ‖β‖ ≤ δ := by
    rw [formNorm, ← hA] at hη
    exact hη
  obtain ⟨⟨D, hD⟩, hDn⟩ := hb β hnβ
  have hηβ : η = pullAlt (A : E7 →L[ℝ] E7) β := by
    rw [hβ, ← pullAlt_comp]
    have : ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) =
        ContinuousLinearMap.id ℝ E7 := by ext v; simp
    rw [this, pullAlt_id]
  have hsum : w + η = pullAlt ((A.trans D : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    have h1 : pullAlt (A : E7 →L[ℝ] E7) stdPhi + pullAlt (A : E7 →L[ℝ] E7) β =
        pullAlt (A : E7 →L[ℝ] E7) (stdPhi + β) := by ext v; rfl
    rw [hηβ, hwA, h1, hD, ← pullAlt_comp]
    rfl
  refine ⟨⟨A.trans D, hsum⟩, fun v => ?_⟩
  rw [hsum, formInner_frame]
  have hw2 : formInner w v v = ⟪A v, A v⟫ := by
    conv_lhs => rw [hwA]
    exact formInner_frame A v v
  rw [hw2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have := hDn (A v)
  have e := norm_frame_apply_eq D (A v)
  rw [← hD] at e
  rw [e] at this
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply]
  have h0 := norm_nonneg (D (A v))
  nlinarith [norm_nonneg (A v)]


/-- The sum of a smooth positive form and a smooth correction, as a rough form. -/
theorem isSmoothForm_add {φ η : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3}
    (hφ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ) (hη : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ η) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (fun y ↦ φ y + η y) :=
  hφ.add hη

end Assembly
end EinsteinSmallDiameter
