import EinsteinSmallDiameter.Existence.PackageSpaces

/-!
# Helpers of `PackageSplit1.lean`: linearity of `noetherForm` in `(f, df)`

Pointwise algebra written with fibre-typed `φ x`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

set_option maxRecDepth 100000
section GH
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

theorem gh_basisForm_add (f g : E7 → ℝ) :
    basisForm (fun Z => f Z + g Z) = basisForm f + basisForm g := by
  simp only [basisForm, add_smul, Finset.sum_add_distrib]

theorem gh_basisForm_smul (c : ℝ) (f : E7 → ℝ) :
    basisForm (fun Z => c * f Z) = c • basisForm f := by
  simp only [basisForm, Finset.smul_sum, smul_smul]

theorem gh_topRatio_add (w : Alt 3) (a b : Alt 7) :
    topRatio w (a + b) = topRatio w a + topRatio w b := by
  simp [topRatio, add_div]

theorem gh_topRatio_smul (w : Alt 3) (c : ℝ) (a : Alt 7) :
    topRatio w (c • a) = c * topRatio w a := by
  simp [topRatio, mul_div_assoc]

theorem gh_fin (t c : ℝ) (A B : Alt 1) : -(t • c • A) + t • c • B = c • (-(t • A) + t • B) := by
  module

theorem gh_trNeg (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (x : M) (a : Alt 7) :
    topRatio (φ x) (-a) = - topRatio (φ x) a := by
  simp [topRatio, neg_div]

theorem gh_basisForm_neg (f : E7 → ℝ) : basisForm (fun Z => - f Z) = - basisForm f := by
  unfold basisForm
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => neg_smul (f (E7.e i)) (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ 0 (E7.coord i))

theorem gh_trAdd (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (x : M) (a b : Alt 7) :
    topRatio (φ x) (a + b) = topRatio (φ x) a + topRatio (φ x) b := gh_topRatio_add _ _ _

theorem gh_trSmul (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (x : M) (c : ℝ) (a : Alt 7) :
    topRatio (φ x) (c • a) = c * topRatio (φ x) a := gh_topRatio_smul _ _ _

theorem gh_wedgeAddR (u : Alt 2) (a b : Alt 5) :
    (ContinuousAlternatingMap.wedge u (a + b) : Alt 7) =
      (ContinuousAlternatingMap.wedge u a : Alt 7) + (ContinuousAlternatingMap.wedge u b : Alt 7) :=
  ContinuousAlternatingMap.wedge_add_right _ _ _

theorem gh_wedgeAddR4 (u : Alt 3) (a b : Alt 4) :
    (ContinuousAlternatingMap.wedge u (a + b) : Alt 7) =
      (ContinuousAlternatingMap.wedge u a : Alt 7) + (ContinuousAlternatingMap.wedge u b : Alt 7) :=
  ContinuousAlternatingMap.wedge_add_right _ _ _

theorem gh_noetherForm_add (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (τ₀ : ℝ) (f g : TauCeti.RoughForm 𝓘₇ M ℝ 4)
    (df dg : TauCeti.RoughForm 𝓘₇ M ℝ 5) :
    noetherForm φ τ₀ (f + g) (df + dg) = noetherForm φ τ₀ f df + noetherForm φ τ₀ g dg := by
  funext x
  refine Eq.trans ?_ (Pi.add_apply (noetherForm φ τ₀ f df) (noetherForm φ τ₀ g dg) x).symm
  unfold noetherForm
  have h5 : @Eq (TangentSpace 𝓘₇ x [⋀^Fin 5]→L[ℝ] Bundle.Trivial M ℝ x)
      (atPoint (k := 5) (df + dg) x)
      (@id (TangentSpace 𝓘₇ x [⋀^Fin 5]→L[ℝ] Bundle.Trivial M ℝ x)
        (atPoint (k := 5) df x + atPoint (k := 5) dg x)) := rfl
  have h4 : @Eq (TangentSpace 𝓘₇ x [⋀^Fin 4]→L[ℝ] Bundle.Trivial M ℝ x)
      (atPoint (k := 4) (f + g) x)
      (@id (TangentSpace 𝓘₇ x [⋀^Fin 4]→L[ℝ] Bundle.Trivial M ℝ x)
        (atPoint (k := 4) f x + atPoint (k := 4) g x)) := rfl
  rw [h5, h4]
  simp only [id, ContinuousAlternatingMap.wedge_add_right, neg_add, gh_trAdd φ x, gh_trNeg φ x, gh_basisForm_neg, gh_basisForm_add, smul_add]
  exact add_add_add_comm _ _ _ _

theorem gh_noetherForm_smul (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (τ₀ c : ℝ) (f : TauCeti.RoughForm 𝓘₇ M ℝ 4)
    (df : TauCeti.RoughForm 𝓘₇ M ℝ 5) :
    noetherForm φ τ₀ (c • f) (c • df) = c • noetherForm φ τ₀ f df := by
  funext x
  refine Eq.trans ?_ (Pi.smul_apply c (noetherForm φ τ₀ f df) x).symm
  unfold noetherForm
  have h5 : @Eq (TangentSpace 𝓘₇ x [⋀^Fin 5]→L[ℝ] Bundle.Trivial M ℝ x)
      (atPoint (k := 5) (c • df) x)
      (@id (TangentSpace 𝓘₇ x [⋀^Fin 5]→L[ℝ] Bundle.Trivial M ℝ x)
        (c • atPoint (k := 5) df x)) := rfl
  have h4 : @Eq (TangentSpace 𝓘₇ x [⋀^Fin 4]→L[ℝ] Bundle.Trivial M ℝ x)
      (atPoint (k := 4) (c • f) x)
      (@id (TangentSpace 𝓘₇ x [⋀^Fin 4]→L[ℝ] Bundle.Trivial M ℝ x)
        (c • atPoint (k := 4) f x)) := rfl
  rw [h5, h4]
  simp only [id, ContinuousAlternatingMap.wedge_smul_right, gh_trAdd φ x, gh_trNeg φ x,
    gh_trSmul φ x, gh_basisForm_add, gh_basisForm_neg, gh_basisForm_smul, smul_add, smul_neg]
  exact gh_fin _ _ _ _

end GH
end Existence
end EinsteinSmallDiameter
