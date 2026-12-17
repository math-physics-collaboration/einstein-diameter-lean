import EinsteinSmallDiameter.Existence.UniformEstimatesAux1
import EinsteinSmallDiameter.Existence.BlowupEg
import EinsteinSmallDiameter.Existence.PackageSpaces
import EinsteinSmallDiameter.Existence.BlowupFlatAuxD4

/-!
# Pair contradiction sequence: homogeneity helpers (`PairContra.lean`)

Homogeneity of `diracForm`, `d*` and the weighted norms under `(V, u) ↦ (cV, cu)`, `c > 0`, on an
arbitrary manifold (general-`M` copies of the model-space lemmas `bpf_*` of `BlowupPairFlatAux1.lean`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction Assembly G2
local notation "𝓘₇" => 𝓘(ℝ, E7)

section Gen
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

theorem pce_muGen_smul (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V : (x : M) → TangentSpace 𝓘₇ x)
    (u : M → ℝ) (W : ℝ) :
    muGen φ (fun x => W • V x) (fun x => W * u x) = W • muGen φ V u := by
  have e : ∀ (X : (x : M) → TangentSpace 𝓘₇ x) (t : M → ℝ), muGen φ X t = TauCeti.mextDeriv
      (TauCeti.RoughForm.interior X (fun y => (Theta (φ y) : Alt 4)) + fun y => t y • φ y) := fun _ _ => rfl
  rw [e, e]
  have h1 : TauCeti.RoughForm.interior (fun x => W • V x) (fun y => (Theta (φ y) : Alt 4)) =
      W • TauCeti.RoughForm.interior V (fun y => (Theta (φ y) : Alt 4)) :=
    TauCeti.RoughForm.interior_smul_field (fun _ => W) V _
  rw [h1, ← TauCeti.mextDeriv_smul]
  congr 1
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]

theorem pce_basisForm_smul (c : ℝ) (f : E7 → ℝ) :
    basisForm (fun Z => c * f Z) = c • basisForm f := by
  simp only [basisForm, Finset.smul_sum, smul_smul]

theorem pce_topRatio_smul (w : Alt 3) (c : ℝ) (a : Alt 7) :
    topRatio w (c • a) = c * topRatio w a := by
  unfold topRatio
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_div_assoc]

set_option maxRecDepth 100000 in
theorem pce_diracForm_smul (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V : (x : M) → TangentSpace 𝓘₇ x)
    (u : M → ℝ) (W : ℝ) :
    diracForm φ (fun x => W • V x) (fun x => W * u x) = W • diracForm φ V u := by
  funext x
  have h1 : atPoint (k := 1) (diracForm φ (fun x => W • V x) (fun x => W * u x)) x =
      basisForm fun Z => topRatio (φ x) (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z)
        (atPoint (k := 4) (muGen φ (fun x => W • V x) (fun x => W * u x)) x)) := rfl
  have h2 : atPoint (k := 1) (diracForm φ V u) x =
      basisForm fun Z => topRatio (φ x) (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z)
        (atPoint (k := 4) (muGen φ V u) x)) := rfl
  show atPoint (k := 1) (diracForm φ (fun x => W • V x) (fun x => W * u x)) x =
    W • atPoint (k := 1) (diracForm φ V u) x
  rw [h1, h2, pce_muGen_smul]
  have h3 : atPoint (k := 4) (W • muGen φ V u) x = W • atPoint (k := 4) (muGen φ V u) x := rfl
  rw [h3]
  have h4 : ∀ Z : E7, topRatio (φ x) (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z)
      (W • atPoint (k := 4) (muGen φ V u) x)) =
      W * topRatio (φ x) (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z)
        (atPoint (k := 4) (muGen φ V u) x)) := fun Z => by
    rw [ContinuousAlternatingMap.wedge_smul_right]
    exact pce_topRatio_smul _ _ _
  simp only [h4]
  exact pce_basisForm_smul _ _

end Gen

/-- Scaling of all quantities entering `Eg_contra_seq'` under `(V, u) ↦ (cV, cu)`, `c > 0`. -/
theorem pce_scale_data (H : L2Hyps D α δ) (i : ℕ) (V : (x : (D i).M) → TangentSpace 𝓘₇ x)
    (u : (D i).M → ℝ) (hV : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D i).φ V))
    (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u) (c : ℝ) (hc : 0 < c) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D i).φ (fun x => c • V x)) ∧
    ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 (fun x => c * u x) ∧
    (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ (fun x => c • V x)) =
      ENNReal.ofReal c * (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) ∧
    (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (fun x => c * u x)) =
      ENNReal.ofReal c * (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ∧
    (H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ (fun x => c • V x) (fun x => c * u x)) =
      ENNReal.ofReal c * (H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ V u) ∧
    (H.G.atlas i).weightedNorm 0 δ 1 (TauCeti.RoughForm.ofFunction 𝓘₇
        (codiff1 (D i).φ (flatφ (D i).φ (fun x => c • V x)))) =
      ENNReal.ofReal c * (H.G.atlas i).weightedNorm 0 δ 1
        (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D i).φ (flatφ (D i).φ V))) ∧
    |(D i).intU (fun x => c * u x)| = c * |(D i).intU u| := by
  have hfl : flatφ (D i).φ (fun x => c • V x) = c • flatφ (D i).φ V := flatφ_smul _ c V
  have hu1 : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hu
  have hof : TauCeti.RoughForm.ofFunction 𝓘₇ (fun x => c * u x) =
      c • TauCeti.RoughForm.ofFunction 𝓘₇ u := (TauCeti.RoughForm.ofFunction_smul c u)
  have hcod : codiff1 (D i).φ (flatφ (D i).φ (fun x => c • V x)) =
      c • codiff1 (D i).φ (flatφ (D i).φ V) := by
    funext x
    rw [hfl]
    exact codiff1_smul (D i) c _ hV x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfl]; exact hV.smul c
  · exact (contMDiff_const : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 (fun _ : (D i).M => c)).smul hu
  · rw [hfl, (H.G.atlas i).weightedNorm_one_smul δ 0 c _ hV, abs_of_pos hc]
  · rw [hof, (H.G.atlas i).weightedNorm_one_smul δ 0 c _ hu1, abs_of_pos hc]
  · rw [pce_diracForm_smul]
    show (H.G.atlas i).weightedNorm 0 δ 1 (c • diracForm (D i).φ V u) = _
    rw [(H.G.atlas i).weightedNorm_zero_smul, abs_of_pos hc]
  · rw [hcod, TauCeti.RoughForm.ofFunction_smul, (H.G.atlas i).weightedNorm_zero_smul,
      abs_of_pos hc]
  · rw [show (fun x => c * u x) = c • u from rfl, (D i).intU_smul', abs_mul, abs_of_pos hc]

end Existence
end EinsteinSmallDiameter
