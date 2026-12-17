import EinsteinSmallDiameter.Approx.AtlasModelsTransHi
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiBounds
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiGroup
import EinsteinSmallDiameter.Approx.AtlasCptAux1
import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.Approx.VolumeBulk
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCorAuxK3
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCorAuxK1
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCorAuxK2e

/-!
# Transitions of the bulkHigh model charts: the three clauses for a general model

(A4) `trh_compat_gen`, (B3′) `trh_coinc_gen`, (B4′) `trh_realize_gen`, for every model `m` with `TrhModel` and size
`2 ≤ R ≤ hiRX`, from `mdl_transition`. Common steps (each corollary):
1. constants: `mdl_transition hI hF` gives `N₁, Ct`; the final constant `C★` is an explicit multiple of `Ct + 1`
   (e.g. `C★ = 3·(Ct + 40) + 8`; jets: `holder_of_jets` with `j = 2` gives `5 ×` the jet bound); `trh_tail hI K` with
   `K := 16 (C★ + Ct + 40)` gives the ball margins; threshold `max N₁ N₁'`.
2. `sqBall = id` on `closedBall 0 (rad)` (`acpt_sqBall_eq`), so on the chart balls `hiPsi … v x = bulkMap (Φ_v (x − v))`
   (`mdlPsi`, `v ∈ m.Adm R`); `bulkMap (h • z) = bulkMap z` (`bulkMap_invariant`).
3. `τ x` differs from `trhAff x` only in the circle coordinate, by `≤ π g_s/s + Ct hiErr · diam U` (`trh_tail`:
   `g_s/s ≤ hiErr`; mean value on the convex `U`); with `trh_aff_dev` and `trh_tail` this keeps `τ x` in
   `closedBall w (rad w)` (`rad w ≥ 1/(2R)`, `K hiErr ≤ 1/(16R)`).
4. `holder_of_jets` (`ShellReduceAux7`) for `j ≤ 2`; derivatives of `τ − g = (τ − trhAff) + (trhAff − g)`
   (`iteratedFDeriv_add_apply`, both `C²`; `trhAff − g` is affine: order 1 = `trhAffL − ε` (`trh_affL_dev`), order 2 = 0).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- **K1 ((A4) for a general model).** Plan: for `v, w ∈ Adm`, `p` in both half balls, take `h = 1`,
`ε = fun _ => false` (`trh_sign_one`, `trh_delta_one`: `δ₀ = 0`, `signIso` of the zero vector is the identity),
`U = B(p, r)`, `r = min(rad v, rad w)/4` (`U ⊆ B(v, rad v)`), `x₀ = p`, `a = p⁰`. Then `trhAff x = x + s·bch(v − w, x)`
(`trh_aff_eq`), deviation `≤ 4 m̃ s (R + 2)` (`|v − w| ≤ 1`), so `trhAff U ⊆ B(w, 7/8 rad w)` and `‖trhAffL‖ ≤ 2`
(`trh_affL_norm`, `trh_tail`). Steps 2–4 of the module docstring; `τ − id`: order 0 `≤ π g_s/s + Ct hiErr + 4m̃s(R+2)`,
order 1 `≤ Ct hiErr + 4m̃s`, order 2 `≤ Ct hiErr`. `ContDiffOn ℝ 2 τ` from `mdl_transition`. -/
theorem trh_compat_gen (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (N₁ : ℕ) (Cc : ℝ), ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ (m : FlatModel) (R : ℝ),
        TrhModel (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) m R →
        2 ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cc * hiErr Sf k ≤ ε → ChartCompat (hiPsi hI Sf k p₀ m R) m R ε := by
  exact k1_compat_gen hI hF

/-- **K2 ((B3′) for a general model).** Extra hypothesis `hcl`: induced maps moving a point of
norm `≤ R + 1` to a point of norm `≤ R + 1` are allowed (`m.allowed = inducedMaps` for `hiMV`; window lemma
`trh_hcl_IV` for `hiMIV`). Plan: `Ψ_v p = Ψ_w q` and step 2 give `bulkMap (Φ_w(q − w)) = bulkMap (Φ_v(p − v))`, hence
(`bulkMap_eq_iff`) `h : Pihat` with `Φ_w(q − w) = h • Φ_v(p − v)`; `trh_sign_exists` gives its class `k`, `γ`;
`ε = sgnV k`, `δ₀ = trhDelta …`. `mdl_transition` on `U = B(p, r)` (as K1; `trhAff U ⊆ B(w, rad w)` because
`trhAff p = q` off the circle coordinate — base points: `trh_geo_base` at `q − w` and at `trhAff p − w` agree with
`h(base of Φ_v(p − v))` (`trh_aff_base`, `trh_deck_E`), so `trh_cf_injective` and `trh_star_inv` give equal
horizontal parts — and `‖D trhAff‖ ≤ 2`), `x₀ = p`, `a = q⁰`. Upstairs `Φ_w(τ p − w) = Φ_w(q − w)` and equal horizontal
parts give `τ⁰(p) − q⁰ ∈ (2π g_s/s) ℤ` (`trh_chartUp_rot`, `D.rot_free` via `bsa_valid_exp`); replace `τ` by the shifted
`τ − (τ⁰(p) − q⁰) e₀` (`trh_shift`), so `τ p = q`. `g := ⟨signIso ε, q − signIso ε p, fix_phi⟩` (`fix_phi` from
`signIso_sgnV_mem` and the `Fg` field of the group lemmas); `g ∈ inducedMaps` by `trh_delta_base` (the base part of
`q − ε p` equals that of `δ₀`, from `trhAff p = q` and `trh_aff_eq`), then `hcl` (`‖p‖, ‖q‖ ≤ R + 1/2`). `τ − g` vanishes
at `p` with derivative `≤ Ct hiErr + 4 m̃ s (|v| + |δ₀| + |w|)`, `|δ₀| ≤ 2R + 3` (from `trh_aff_dev` at `p` and
`trh_tail`), so the order-0 bound is `r ×` that. -/
theorem trh_coinc_gen (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ (m : FlatModel) (R : ℝ),
        TrhModel (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) m R →
        2 ≤ R → R ≤ hiRX Sf k →
        (∀ g ∈ inducedMaps (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀),
          ∀ p : E7, ‖p‖ ≤ R + 1 → ‖g.toFun p‖ ≤ R + 1 → g ∈ m.allowed) →
      ∀ ε : ℝ, Cd * hiErr Sf k ≤ ε →
        ∀ v ∈ m.Adm R, ∀ w ∈ m.Adm R, ∀ p ∈ ball v (m.rad v / 2), ∀ q ∈ ball w (m.rad w / 2),
          hiPsi hI Sf k p₀ m R v p = hiPsi hI Sf k p₀ m R w q →
          ∃ g ∈ m.allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min (m.rad v) (m.rad w) / 4), hiPsi hI Sf k p₀ m R w (τ p') = hiPsi hI Sf k p₀ m R v p') ∧
            holderENormOn 2 0 (ball p (min (m.rad v) (m.rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤
              ENNReal.ofReal ε := by
  exact k2_main hI hF

/-- **K3 ((B4′) for a general model).** Plan: `g ∈ m.allowed ⊆ inducedMaps` (`hm.allowed_sub`);
`trh_realize_exists` gives `h, ε` (`g.A = signIso ε`, base of `δ₀` = base of `g.b`, fibre within `2L_T/s`);
`w := g v`; `U := B(v, rad v/2)`, `x₀ = v`, `a = (g v)⁰`. Then
`trhAff x − g x = (δ₀ − g.b)_{off circle} + O(4 m̃ s (|v||x| + |δ₀||x| + |w||δ₀| + |w||x|))` (`trh_aff_dev`), with
`|v|, |g v| ≤ R`, `|g.b| ≤ 2R`, `|δ₀| ≤ 2R + 4L_T/s`, `|x| ≤ R + 1`: `≤ 4L_T/s + 4m̃s(2R + 4)² ≤ 5 hiErr` (`trh_tail`);
`rad (g v) = rad v` (`g` is an isometry preserving `m.L`: `m.allowed_L`, `infDist_image`), so `trhAff U ⊆ B(g v, rad (g v))`
for `hiErr` small. Steps 2–4; `ContDiffOn` from `mdl_transition`. -/
theorem trh_realize_gen (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ (m : FlatModel) (R : ℝ),
        TrhModel (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) m R →
        2 ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cd * hiErr Sf k ≤ ε →
        ∀ v ∈ m.Adm R, ∀ g ∈ m.allowed, g.toFun v ∈ m.Adm R → ‖g.toFun v - v‖ ≤ R →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v (m.rad v / 2), hiPsi hI Sf k p₀ m R (g.toFun v) (τ p') = hiPsi hI Sf k p₀ m R v p') ∧
            holderENormOn 2 0 (ball v (m.rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε ∧
            ContDiffOn ℝ 2 τ (ball v (m.rad v / 2)) := by
  exact trh_realize_gen' hI hF

end Approx
end EinsteinSmallDiameter
