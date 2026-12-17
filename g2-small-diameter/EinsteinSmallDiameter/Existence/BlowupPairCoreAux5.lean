import EinsteinSmallDiameter.Existence.PairChartDefs
import EinsteinSmallDiameter.Existence.BlowupPairCoreAux1
import EinsteinSmallDiameter.Existence.CoreVectorVAux
import EinsteinSmallDiameter.Existence.ChartSystemFactor
import EinsteinSmallDiameter.Existence.SpacesLeavesAux2

/-!
# Helpers of `BlowupPairCore.lean` (5): `pcFlat`, `pcSharp` and norms
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set Bundle
namespace EinsteinSmallDiameter
namespace Existence
open Models Construction G2
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem cpcA_formNorm_pcFlat (w : Alt 3) (V : E7) : formNorm w (pcFlat w V) = ‖(frame w : E7 ≃L[ℝ] E7) V‖ := by
  unfold formNorm
  have : pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (pcFlat w V) =
      ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (innerSL ℝ ((frame w : E7 ≃L[ℝ] E7) V)) := by
    ext v
    simp [pcFlat, pullAlt_apply]
  rw [this, ContinuousAlternatingMap.norm_ofSubsingleton (ι := Fin 1) 0, innerSL_apply_norm]

theorem cpcA_formNorm_sharp (w : Alt 3) (v : Alt 1) : formNorm w v = ‖(frame w : E7 ≃L[ℝ] E7) (pcSharp w v)‖ := by
  rw [← cpcA_formNorm_pcFlat, pcFlat_pcSharp]

theorem cpcA_pcFlat_zero (w : Alt 3) : pcFlat w 0 = 0 := by
  ext z; simp [pcFlat]

theorem cpcA_alt0_ext {a b : Alt 0} (h : a ![] = b ![]) : a = b := by
  ext v
  have : v = ![] := Subsingleton.elim _ _
  rw [this]; exact h

theorem cpcA_pcFlat_apply (w : Alt 3) (X Z : E7) :
    pcFlat w X ![Z] = slvMet w X Z := by
  simp [pcFlat, slvMet]

theorem cpcA_pcSharp_pullAlt {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) (v : Alt 1) :
    pcSharp (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) v) =
      B.symm (pcSharp w v) := by
  set X := pcSharp w v with hX
  have hv : v = pcFlat w X := (pcFlat_pcSharp w v).symm
  have key : pullAlt (B : E7 →L[ℝ] E7) (pcFlat w X) =
      pcFlat (pullAlt (B : E7 →L[ℝ] E7) w) (B.symm X) := by
    ext z
    have e1 : (fun i : Fin 1 => (B : E7 →L[ℝ] E7) (z i)) = ![B (z 0)] := by
      ext i; fin_cases i; rfl
    have e2 : z = ![z 0] := by ext i; fin_cases i; rfl
    rw [pullAlt_apply, e1]
    conv_rhs => rw [e2]
    rw [cpcA_pcFlat_apply, cpcA_pcFlat_apply, slv_met_pullAlt hw B]
    simp
  rw [hv, key]
  exact pcSharp_pcFlat _ _


theorem cpcA_sharp_smooth {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφs : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hpos : ∀ x, IsPositive (φ x)) (ζ : TauCeti.RoughForm 𝓘₇ M ℝ 1)
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) :
    ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞
      (fun x => (⟨x, pcSharp (atPoint (k := 3) φ x) (atPoint (k := 1) ζ x)⟩ : TangentBundle 𝓘₇ M)) := by
  intro x
  set V : (y : M) → TangentSpace 𝓘₇ y := fun y => pcSharp (atPoint (k := 3) φ y) (atPoint (k := 1) ζ y)
    with hV
  refine (contMDiffAt_section_iff (F := E7) (E := TangentSpace 𝓘₇) (n := ∞) (s := V) x).2 ?_
  set e := trivializationAt E7 (TangentSpace 𝓘₇) x with he
  have hbase : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)
  have hφ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hφs) x
  have hζ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hζ) x
  set rφ : M → Alt 3 := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (φ y) with hrφ
  set rζ : M → Alt 1 := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (ζ y) with hrζ
  have hrφs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3) ∞ rφ x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hφ' w
  have hrζs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 1) ∞ rζ x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hζ' w
  have hpair : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3 × Alt 1) ∞ (fun y => (rφ y, rζ y)) x :=
    hrφs.prodMk_space hrζs
  let Bf : ∀ y, y ∈ e.baseSet → (E7 ≃L[ℝ] E7) := fun y hy => (e.continuousLinearEquivAt ℝ y hy).symm
  have hBf : ∀ y (hy : y ∈ e.baseSet), ((Bf y hy : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      e.symmL ℝ y := fun y hy => Trivialization.symm_continuousLinearEquivAt_eq' e hy
  have hmem : ∀ y (hy : y ∈ e.baseSet), IsPositive (rφ y) := fun y hy => by
    have := isPositive_pullAlt (hpos y) (Bf y hy)
    rw [hBf y hy] at this
    exact this
  have hx0 : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x
  have hSm : ContDiffAt ℝ ∞ (fun p : Alt 3 × Alt 1 =>
      ∑ i, (∑ j, symGw p.1 i j * p.2 ![E7.e j]) • E7.e i) (rφ x, rζ x) := by
    refine ContDiffAt.sum fun i _ => ?_
    have hs : ContDiffAt ℝ ∞ (fun p : Alt 3 × Alt 1 => ∑ j, symGw p.1 i j * p.2 ![E7.e j])
        (rφ x, rζ x) := by
      refine ContDiffAt.sum fun j _ => ?_
      have hfst : ContDiffAt ℝ ∞ (Prod.fst : Alt 3 × Alt 1 → Alt 3) (rφ x, rζ x) := contDiffAt_fst
      have hsnd : ContDiffAt ℝ ∞ (Prod.snd : Alt 3 × Alt 1 → Alt 1) (rφ x, rζ x) := contDiffAt_snd
      have hG : ContDiffAt ℝ ∞ (fun p : Alt 3 × Alt 1 => symGw p.1 i j) (rφ x, rζ x) :=
        ContDiffAt.comp (g := fun w => symGw w i j) (f := Prod.fst) (rφ x, rζ x)
          ((fac_symGw_smooth i j).contDiffAt
            (isOpen_setOf_isPositive.mem_nhds (hmem x hx0))) hfst
      have hA : ContDiffAt ℝ ∞ (fun p : Alt 3 × Alt 1 => p.2 ![E7.e j]) (rφ x, rζ x) :=
        ContDiffAt.comp (g := fun v : Alt 1 => v ![E7.e j]) (f := Prod.snd) (rφ x, rζ x)
          ((ContinuousAlternatingMap.apply ℝ E7 ℝ ![E7.e j]).contDiff.contDiffAt) hsnd
      exact hG.mul hA
    exact ContDiffAt.smul hs
      (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Alt 3 × Alt 1 => E7.e i) (rφ x, rζ x))
  have hcomp := hSm.contMDiffAt.comp x hpair
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hbase] with y hy
  have h1 := cpcA_pcSharp_pullAlt (hpos y) (Bf y hy) (ζ y)
  rw [hBf y hy] at h1
  have e1 : (e ⟨y, V y⟩).2 = (Bf y hy).symm (V y) := by
    show (e ⟨y, V y⟩).2 = (e.continuousLinearEquivAt ℝ y hy) (V y)
    simp [Trivialization.continuousLinearEquivAt_apply]
  show (e ⟨y, V y⟩).2 = pcSharp (rφ y) (rζ y)
  rw [e1]
  exact h1.symm

end Existence
end EinsteinSmallDiameter
