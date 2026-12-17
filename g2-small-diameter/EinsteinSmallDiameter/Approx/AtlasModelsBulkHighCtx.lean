import EinsteinSmallDiameter.Approx.AtlasModelsDefsModels

/-!
# Context of the upper-bulk models lemmas (M4, `models_bulkHigh`): abbreviations and the scale lemmas

Abbreviations used by the clause lemmas `AtlasModelsBulkHigh<Topic>.lean` (each clause lemma is stated for the point
`x = bulkMap p₀` of member `k` with scale `s = hiS … p₀ = ρ(x)`):
* `TailHyp C K Kt Cp N₁ Sf` — the family hypotheses of the tail form (`Sf.C = C`, `Sf.K = K`, band data, `N₁ ≤ Sf.N₀`);
* `hiMV` — the capped type (v) model at `x`; `hiMIV t` — the coarse type (iv) model at `x` for the threshold `t`
  (window `hiW t`); `hiPsi m R` — the chart family `mdlPsi` of the model `m` at size `R`.

Scale lemmas (this file, together with `AtlasModelsBulkHighScales.lean`): `hi_scale`,
`hiErr_nonneg`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- The family hypotheses of the tail form (as in `models_bulkHigh`). -/
def TailHyp (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) (N₁ : ℕ) (Sf : SolFamily Is) : Prop :=
  Sf.C = C ∧ Sf.K = K ∧ (∀ k, TubeBounds4 (Sf.S k) Kt Cp) ∧ N₁ ≤ Sf.N₀

/-- Scale conditions hold at every point of every member: `0 < ρ ≤ L_b`, `L₂ = L₃`. -/
theorem hi_scale (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D) :
    MdlScale (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) :=
  ⟨(Sf.datum hI k).ρ_pos _, (Sf.datum hI k).ρ_le_Lb _, hI.L2_eq_L3 _⟩

/-- `hiErr ≥ 0`. -/
theorem hiErr_nonneg (Sf : SolFamily Is) (k : ℕ) : 0 ≤ hiErr Sf k :=
  Real.rpow_nonneg (div_nonneg (Is (k + Sf.N₀)).P.LT_pos.le (Real.sqrt_nonneg _)) _

/-- The capped type (v) model at `x = bulkMap p₀`. -/
noncomputable def hiMV (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D) :
    FlatModel :=
  mdlV (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hi_scale hI Sf k p₀)

/-- The cluster of the coarse model at `x = bulkMap p₀`, threshold `t`. -/
noncomputable def hiCl (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D) (t : ℝ) :
    Set (AffineSubspace ℝ E7) :=
  mdlLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t)

/-- The coarse type (iv) model at `x = bulkMap p₀`, threshold `t` (cluster assumed non-empty). -/
noncomputable def hiMIV (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (t : ℝ) (hne : (hiCl hI Sf k p₀ t).Nonempty) : FlatModel :=
  mdlIV (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t) (hi_scale hI Sf k p₀) hne

/-- The chart family of a flat model `m` at `x = bulkMap p₀`, size `R` (codomain: the manifold of the datum). -/
noncomputable def hiPsi (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (m : FlatModel) (R : ℝ) : E7 → E7 → (Sf.datum hI k).M :=
  mdlPsi (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) m R

end Approx
end EinsteinSmallDiameter
