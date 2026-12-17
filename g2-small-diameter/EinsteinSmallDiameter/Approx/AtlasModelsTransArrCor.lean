import EinsteinSmallDiameter.Approx.AtlasModelsTransArr
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiBounds
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCorAuxA1
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCorAuxA2
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCorAuxA5
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCorAuxK2d

/-!
# Array-chart transitions, part 4: the lemmas (A4), (B3′), (B4′) with error `traE`

The lemmas `arr_compat`, `arr_coinc`, `arr_realize` are stated with the error `Ca · arrErr = Ca (hiErr + g_s Rm/s)`; the
transitions have `C²` deviation `≍ g_s Rm²/s` at admissible centres with `dist(v,L) ≍ 1/Rm` (module docstring of
`AtlasModelsTransArrGeom`), so they are FALSE for `Rm ≫ Ca` in the regime `s ≈ 50 R₁ g_s Rm` that `ArrHyp` allows.
The primed versions have error `Ca · traE = Ca (hiErr + g_s Rm²/s)`, and the smallness `Ca · traE ≤ 1` (needed so
that the transition `τ` stays in the unsquashed ball `B(w, 13/10 rad w)`, where `arrPsi = bulkMap ∘ traPhi`).
The interface: `arrErr := hiErr + g_s Rm³/s` (covers `arr_reading`'s `C^{1,α}` too) and the
hypothesis `Ca · arrErr ≤ 1` in the three lemmas; in `models_near'` the coarse regime must then be `t < min nearT0 t₁`
with `8 t₁^{1/4} + hiErr ≤ 1/Ca` (`g_s Rm³/s ≤ t·S(t)³ = 8 t^{1/4}`; η t = 8 Ctot |t|^{1/4}), in `models_bulkLow'`
nothing changes (`g_s R³/s ≤ 32 ε R³ ≪ hiErr`).

Lemmas (plans in docstrings): B1 `tra_aff_eq`, B2 `tra_aff_dev`, T `tra_tail`, K1 `arr_compat'`, K2 `arr_coinc'`,
K3 `arr_realize'`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- **B1 (algebra).** Explicit form of the base transition for a sign-matrix `g`:
`traAff x = g x + κ e₀ + s (g.A (bch(ξ+v, x − v)) − bch(ξ + w, ξ + g x))`.
Plan: `(ξ+v) ⋆ (x−v) = ξ + x + s B(ξ+v)(x−v)`; `g` is affine; `B(a)` of a fibre-valued vector is `0` and `signIso`
keeps fibre vectors fibre-valued (`trh_B_coord`, `GroupAux.coord_signIso`); `ext i; fin_cases i; simp [...]; ring`
as in `trh_aff_eq`. -/
theorem tra_aff_eq (P : Params) (s : ℝ) (ξ : E7) (g : AllowedMap) (ε : Fin 7 → Bool) (hg : g.A = signIso ε)
    (κ : ℝ) (v w x : E7) :
    traAff P s ξ g κ v w x = g.toFun x + κ • E7.e 0 +
      s • (g.A (trhB P (ξ + v) (x - v)) - trhB P (ξ + w) (ξ + g.toFun x)) := by
  exact traA_aff_eq P s ξ g ε hg κ v w x

/-- **B2 (bounds).** With `Mξ` a bound of the BASE coordinates `2..5` of `ξ` (only these enter
`trhB`; the fibre coordinates of `ξ = X/s` are not small): value and derivative of `traAff − (g + κ e₀)`.
Plan: B1, `trhB P ξ ξ = 0` (antisymmetry), coordinatewise `|B(a)x|_i ≤ m̃ Σ|a_b||x_b|`, `‖·‖ ≤ √2 max`; `traAffL − g.A
= s(g.A ∘ B(ξ+v) − B(ξ+w) ∘ g.A)` (the `s²` term vanishes, fibre-valued). Constants generous (true with `8`). -/
theorem tra_aff_dev (P : Params) (s : ℝ) (hs : 0 ≤ s) (ξ : E7) (g : AllowedMap) (ε : Fin 7 → Bool)
    (hg : g.A = signIso ε) (κ : ℝ) (v w : E7) (Mξ : ℝ) (hξ : ∀ i : Fin 4, |E7.coord (bIdx i) ξ| ≤ Mξ) :
    (∀ x, ‖traAff P s ξ g κ v w x - (g.toFun x + κ • E7.e 0)‖ ≤
      16 * Scales.mt P * s * ((Mξ + ‖v‖) * ‖x - v‖ + Mξ * ‖g.toFun x‖ + ‖w‖ * Mξ + ‖w‖ * ‖g.toFun x‖)) ∧
    ‖traAffL P s ξ g v w - g.A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
      16 * Scales.mt P * s * (2 * Mξ + ‖v‖ + ‖w‖) := by
  exact traA_aff_dev P s hs ξ g ε hg κ v w Mξ hξ

/-- **T (tail).** Scale inequalities of the array transitions, for every constant `Kc` (before
the threshold). Test (by hand): `|X²| ≤ L₂ = L_b`, `|X³| ≤ L₃ = L_b` (`ArrFrameAt`), `|X⁴|, |X⁵| ≤ √2 L_b` (the own plane
realises `rmin`, spacing `2` lattice units of length `L₂ = L₃`); `m̃ = L_T/(2L_b²)` (`L₂ = L₃`), so `m̃ (2L_b + s(Rm+2))(Rm+2)
≤ (L_T/L_b)(Rm+2) + q (Rm+2)²/2 ≤ C q^{7/8} ≤ hiErr/Kc` for `Rm ≤ hiRX = q^{-1/16}` and `q` small; `hiErr ≤ 1/(Kc Rm)`
(`hi_tail`-type). Plan: `hsa_Lb_eq`, `hiErr_mul_hiRX`, `hiRX_ge`; the base bound of `ξ` from `ArrFrameAt` (`rPlane`
of the realising plane `≤ rPlane` of the plane through `o`'s labels). -/
theorem tra_tail (hI : FamilyScales Is) (Kc : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
        (∀ i : Fin 4, |E7.coord (bIdx i) (arrXi fr (hiS hI Sf k p₀))| ≤
          2 * Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀) ∧
        Kc * Scales.mt (Is (k + Sf.N₀)).P * (2 * Scales.Lb (Is (k + Sf.N₀)).P + hiS hI Sf k p₀ * (Rm + 2)) *
          (Rm + 2) ≤ hiErr Sf k ∧
        Kc * hiErr Sf k ≤ 1 / Rm := by
  exact tra_tail' hI Kc

/-- **K1 (A4).** Plan: `h = 1`, `g = id` (`arrAllowed_transl` with `u = 0`;
`wPihat 1 = 1`), `κ := 0`, `U = B(p, min(rad v, rad w)/4)`, `x₀ = p`, `a = p⁰`; domains: `U − v ⊆ B(0, 3/4 rad v)`,
`traAff U − w ⊆ B(0, 3/4 rad w + dev)` (B2, T); `arr_transition` gives `τ`; then `arrPsi w (τ x) = arrPsi v x`
by `tra_psi_eq` twice (`τ x` stays in `B(w, 13/10 rad w)`: off-circle `= traAff x`, circle within `π g_s/s + Ct traE·rad/4`,
needs `Ca traE ≤ 1`) and `bulkMap_invariant`; `‖τ − id‖_{C²}`: order 0 at `p` (`≤ dev + π g_s/s`, `g_s/s ≤ traE`), orders
1, 2 from `arr_transition` + B2 (`traAff − id` affine), mean value on the ball, `holder_of_jets` as in K1 of the
bulkHigh case (`AtlasModelsTransHiCorAuxK1`: copy its plumbing). -/
theorem arr_compat' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * traE hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * traE hI Sf k p₀ Rm ≤ E →
        ChartCompat (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) (arrM hI Sf k p₀ fr) Rm E := by
  exact tra_compat_gen hI hF Yc hY C K Kt Cp

/-- **K2 (B3′).** Plan: `arrPsi v p = arrPsi w q` with `p, q` in the half balls
(unsquashed: `tra_psi_eq`) gives `bulkMap (traPhi v (p−v)) = bulkMap (traPhi w (q−w))`, so `traPhi w (q − w) = h •
traPhi v (p − v)` for some `h` (`bulkMap_eq_iff`); base points: `Φ_F⁻¹`-frame `tra_base_cf` ⇒ `h(arrPt z) = arrPt z'` for
window points `z = (ξ+v)⋆(p−v) − ξ`, `z'` likewise (`‖z‖ ≤ Rm + 2`); D2 `tra_deck_window` gives `g₀`, D1 the circle sign,
D0 sets the circle part of `g` so that `(g p)⁰ = q⁰` (then `g ∈ arrAllowed` with witness `h`); `κ := 0` (circle carried by `g`);
`U = B(p, min/4)`, `x₀ = p`, `a = q⁰`; `arr_transition`; `τ p = q`: off-circle by injectivity of the base curves
(`trh_cf_injective`) and the base identity, circle: `traPhi w (τ p − w) = traPhi w (q − w)` and `rot_free` force a
multiple of `2π g_s/s`, `|·| ≤ π g_s/s` forces `0`; identity on `U` and bounds as in K1. -/
theorem arr_coinc' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * traE hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * traE hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ w ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v / 2),
          ∀ q ∈ ball w ((arrM hI Sf k p₀ fr).rad w / 2), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) w q →
          ∃ g ∈ (arrM hI Sf k p₀ fr).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((arrM hI Sf k p₀ fr).rad v) ((arrM hI Sf k p₀ fr).rad w) / 4), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) w (τ p') = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p') ∧
            holderENormOn 2 0 (ball p (min ((arrM hI Sf k p₀ fr).rad v) ((arrM hI Sf k p₀ fr).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E := by
  exact arr_coinc_main hI hF Yc hY C K Kt Cp tra_aff_dev (tra_tail hI 64)

/-- **K3 (B4′).** Plan: `g ∈ arrAllowed` gives `ε = sgnV k` and `h` with
`h ∘ arrPt = arrPt ∘ g` (no realisation problem); D1 for the circle sign; `κ := 0`, `w := g v` (`rad (g v) = rad v`, D3);
`U = B(v, rad v/2)`, `x₀ = v`, `a = (g v)⁰`; `traAff v = g v` exactly off the circle (B1: the `s`-terms vanish at `x = v`
since `ξ + g v = ...`, or directly from the base identity), so `traAff U − g v ⊆ B(0, rad v/2 + dev)`; `arr_transition`;
identity via `tra_psi_eq` + `bulkMap_invariant`; bounds as in K1; `ContDiffOn` from `arr_transition`. -/
theorem arr_realize' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * traE hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * traE hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ g ∈ (arrM hI Sf k p₀ fr).allowed, g.toFun v ∈ (arrM hI Sf k p₀ fr).Adm Rm → ‖g.toFun v - v‖ ≤ Rm →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((arrM hI Sf k p₀ fr).rad v / 2), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) (g.toFun v) (τ p') = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p') ∧
            holderENormOn 2 0 (ball v ((arrM hI Sf k p₀ fr).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E ∧
            ContDiffOn ℝ 2 τ (ball v ((arrM hI Sf k p₀ fr).rad v / 2)) := by
  exact tra_realize_gen hI hF Yc hY C K Kt Cp

end Approx
end EinsteinSmallDiameter
