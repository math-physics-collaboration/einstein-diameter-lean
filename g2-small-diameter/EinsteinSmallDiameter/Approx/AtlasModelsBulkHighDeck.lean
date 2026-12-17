import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiLeaves

/-!
# M4 clause lemmas: deck transformations (B3′), (B4′)

The deck transformations and the group of type (v) of the blow-up models lemma.
Notation: `x = Sf.bulkMapD hI k p₀`, `s = hiS hI Sf k p₀ = ρ(x)`, `I = Is (k + Sf.N₀)`; `hiMV` (capped type (v)),
`hiMIV t hne` (coarse type (iv), window `hiW t`), `hiPsi m R` (charts `mdlPsi`), all in `AtlasModelsBulkHighCtx.lean`.
Every lemma has the tail form of `models_bulkHigh` (threshold `N₁` and constants chosen before the family), the size range
`modelRlo ≤ R ≤ hiRX Sf k` (coarse models: size `min R (modelS t)`, regime `s/L_b < hiC1 t`), and error `ε ≥ C · hiErr Sf k`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **M4-V5' ((B3′) with `q ∈ ball w (rad w / 2)`, capped model).** Plan: `Ψ_v p = Ψ_w q`
gives `h ∈ Π̂` (`deck_diff`, `raw_lift'`-type local inverse) with `h c_v`, `c_w` lifts of base points with equal base
coordinates up to the lattice; `g` = the induced map of `h` (class `k`, lattice `2γ`, fibre/circle part of `b` read off from
`τ p = q`); then as M4-V6. -/
theorem hiV_coinc' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cd * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ w ∈ (hiMV hI Sf k p₀).Adm R, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v / 2),
          ∀ q ∈ ball w ((hiMV hI Sf k p₀).rad w/2), (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p = (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) w q →
          ∃ g ∈ (hiMV hI Sf k p₀).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((hiMV hI Sf k p₀).rad v) ((hiMV hI Sf k p₀).rad w) / 4), (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) w (τ p') = (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p') ∧
            holderENormOn 2 0 (ball p (min ((hiMV hI Sf k p₀).rad v) ((hiMV hI Sf k p₀).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε := by
  exact trh_hiV_coinc' hI hF Yc hY C K Kt Cp

/-- **M4-IV5' ((B3′) with `q ∈ ball w (rad w / 2)`, coarse model).** As M4-V5'. -/
theorem hiIV_coinc' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cd * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ w ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2),
          ∀ q ∈ ball w ((hiMIV hI Sf k p₀ t hne).rad w/2), (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p = (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) w q →
          ∃ g ∈ (hiMIV hI Sf k p₀ t hne).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((hiMIV hI Sf k p₀ t hne).rad v) ((hiMIV hI Sf k p₀ t hne).rad w) / 4), (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) w (τ p') = (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p') ∧
            holderENormOn 2 0 (ball p (min ((hiMIV hI Sf k p₀ t hne).rad v) ((hiMIV hI Sf k p₀ t hne).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε := by
  exact trh_hiIV_coinc' hI hF Yc hY C K Kt Cp

/-- **M4-V6 ((B4′), capped model).** Every induced map `g` with `g v` admissible, `‖g v − v‖ ≤ R` is realised:
take the element `h ∈ Π̂` of class `k` and lattice vector `2γ` (the lemma on the groups `Π ⊂ Π̂`, (c)), composed with a central lattice element and a
circle rotation (meshes `2L_T/s`, `2πg_s/s`) to match the fibre and circle parts of `g.b` up to `C L_T/s`; `τ = Ψ_{gv}⁻¹ ∘ h ∘ Ψ_v`
(local inverse of the flow chart at `gv`; `h` maps `Ψ_v(B(v, rad v/2))` into `Ψ_{gv}(B(gv, rad v/2 + C hiErr))`,
`rad(gv) = rad v` since `g` preserves `L`). Base part of `τ − g`: `0` (exact); fibre part: BCH terms `m̃ s|·||·| ≲ (L_T/L_b)R²`;
circle part: gauge difference `s⁻¹f`, `D(s⁻¹f) = O(hiErr)` (curvature over a path of length `≤ 2R`), constant part matched up
to the mesh. Needs `C·hiErr ≤ rad v/4` (true: `rad v ≥ 1/(2R)`, `hiErr·hiRX = (L_T/L_b)^{3/16} → 0`, tail). -/
theorem hiV_realize (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cd * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ g ∈ (hiMV hI Sf k p₀).allowed, g.toFun v ∈ (hiMV hI Sf k p₀).Adm R → ‖g.toFun v - v‖ ≤ R →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((hiMV hI Sf k p₀).rad v / 2), (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) (g.toFun v) (τ p') = (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p') ∧
            holderENormOn 2 0 (ball v ((hiMV hI Sf k p₀).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε ∧
            ContDiffOn ℝ 2 τ (ball v ((hiMV hI Sf k p₀).rad v / 2)) := by
  exact trh_hiV_realize hI hF Yc hY C K Kt Cp

/-- **M4-IV6 ((B4′), coarse model).** As M4-V6; the allowed maps preserve the cluster, and the window
contains `v, g v`. -/
theorem hiIV_realize (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cd * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ g ∈ (hiMIV hI Sf k p₀ t hne).allowed, g.toFun v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)) → ‖g.toFun v - v‖ ≤ (min R (modelS t)) →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2), (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) (g.toFun v) (τ p') = (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p') ∧
            holderENormOn 2 0 (ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε ∧
            ContDiffOn ℝ 2 τ (ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2)) := by
  exact trh_hiIV_realize hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
