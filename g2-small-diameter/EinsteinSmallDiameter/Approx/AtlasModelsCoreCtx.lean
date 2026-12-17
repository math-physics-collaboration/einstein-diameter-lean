import EinsteinSmallDiameter.Approx.AtlasModelsDefsCore
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx

/-!
# Context of the core models lemmas (M1, `models_core`)

Point data: member `k`, a core cover point `q` of family `F` with
`x = Sf.coreMapD hI k F q` (`n_x = q.1.1`, `y_x = q.1.2`), scale `s = coS = ρ(x)`, `κ = coK = g_s/s`; a good `Y`-atlas
`chartY` with constant `Cy` (`GoodChartY`).
* honest model (`1 ≤ κR`): `coMH = coreMdl κ`, charts `coPsiH = corePsi … (ycast hY⁻¹)`, base point `coY0H = y_x`;
* crude model (`κR < 1`): `coMC R = coreMdl (1/R)`, charts `coPsiC R = corePsi … (ycast hY⁻¹ ∘ yCollapse z_x (1/(κR)))` with
  `z_x = zPre y_x`, base point `coY0C R = yRay z_x R`.
Sequences: `coErr = (g_s/L_T)^{1/4}`, `coRX = (L_T/g_s)^{1/8}` (of member `k`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models Construction.AHEndModel

variable {Is : ℕ → ConstructionInput}

/-- The scale `s = ρ(x)` at `x = coreMap F q` (member `k`). -/
noncomputable def coS (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (F : Fam)
    (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) : ℝ :=
  (Sf.datum hI k).ρ (Sf.coreMapD hI k F q)

/-- The core scale `κ = g_s/s`. -/
noncomputable def coK (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (F : Fam)
    (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) : ℝ :=
  (Is (k + Sf.N₀)).P.gs / coS hI Sf k F q

/-- The honest core model (scale `κ`). -/
noncomputable def coMH (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (k : ℕ) (F : Fam)
    (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) {Cy : ℝ} (chartY : Yc.ah.Y → E4 → Yc.ah.Y)
    (hc : GoodChartY Yc.ah Cy chartY) : CoreModel Yc.ah :=
  coreMdl Yc.ah (coK hI Sf k F q) chartY hc

/-- The crude core model (scale `1/R`). -/
noncomputable def coMC (Yc : CoreY) {Cy : ℝ} (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY)
    (R : ℝ) : CoreModel Yc.ah :=
  coreMdl Yc.ah (1 / R) chartY hc

/-- The honest core charts `(t, y) ↦ coreMap F (n_x · nScale(s t), y)`. -/
noncomputable def coPsiH (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (k : ℕ) (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) :
    EuclideanSpace ℝ (Fin 3) → Yc.ah.Y → (Sf.datum hI k).M :=
  corePsi (Is (k + Sf.N₀)) F q q.1.1 (coS hI Sf k F q) (ycast (hY (k + Sf.N₀)).symm)

/-- The end preimage `z_x` of `y_x` (in `Yc.ah`). -/
noncomputable def coZ (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) : C2 :=
  zPre Yc.ah (ycast (hY (k + Sf.N₀)) q.1.2)

/-- The crude core charts `(t, y) ↦ coreMap F (n_x · nScale(s t), yCollapse z_x (1/(κR)) y)`. -/
noncomputable def coPsiC (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (k : ℕ) (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (R : ℝ) :
    EuclideanSpace ℝ (Fin 3) → Yc.ah.Y → (Sf.datum hI k).M :=
  corePsi (Is (k + Sf.N₀)) F q q.1.1 (coS hI Sf k F q)
    (ycast (hY (k + Sf.N₀)).symm ∘ yCollapse Yc.ah (coZ Sf Yc hY k q) (1 / (coK hI Sf k F q * R)))

/-- Base point of the honest model: `y_x`. -/
def coY0H (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) : Yc.ah.Y :=
  ycast (hY (k + Sf.N₀)) q.1.2

/-- Base point of the crude model: the point at radius `R` on the ray of `z_x`. -/
noncomputable def coY0C (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (R : ℝ) : Yc.ah.Y :=
  yRay Yc.ah (coZ Sf Yc hY k q) R

/-- `g_s/L_T` of member `k`. -/
noncomputable def coRatio (Sf : SolFamily Is) (k : ℕ) : ℝ := (Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT

/-- Error scale of the core models: `(g_s/L_T)^{1/4}`. -/
noncomputable def coErr (Sf : SolFamily Is) (k : ℕ) : ℝ := coRatio Sf k ^ (1 / 4 : ℝ)

/-- Size bound of the core models: `(L_T/g_s)^{1/8}`. -/
noncomputable def coRX (Sf : SolFamily Is) (k : ℕ) : ℝ := (coRatio Sf k)⁻¹ ^ (1 / 8 : ℝ)

/-- `coErr ≥ 0`. -/
theorem coErr_nonneg (Sf : SolFamily Is) (k : ℕ) : 0 ≤ coErr Sf k :=
  Real.rpow_nonneg (div_nonneg (Is (k + Sf.N₀)).P.gs_pos.le (Is (k + Sf.N₀)).P.LT_pos.le) _

end Approx
end EinsteinSmallDiameter
