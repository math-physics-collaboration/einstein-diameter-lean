import EinsteinSmallDiameter.Approx.AtlasModelsTransArrGeom
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrGroupAux1
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrGroupAux2
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrGroupAux3
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrGroupAuxD1

/-!
# Array-chart transitions, part 3: deck elements in the window

* D0 `tra_allowed_circ`: the circle part of an induced map is free (`arrPt` does not see `v⁰`).
* D1 `tra_sign_char`: the orientation character of `h` is the circle sign of the induced map `g`.
* D2 `tra_deck_window`: a deck element relating two window points induces a sign-matrix map (fixes the base
  point of `o`).
* D3 `tra_rad_allowed`: allowed maps preserve `rad`.
`bulkMap` identifies EXACTLY the `Π̂`-orbits: `bulkMap_invariant` (`Approx/Maps.lean`) and `bulkMap_eq_iff`
(`Approx/VolumeBulk.lean`, = `vbulk_eq_iff`, proved from `OpenPartialHomeomorph.glueInl_inj` and `Quotient.exact`);

-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- `arrPt` does not see the circle coordinate. -/
theorem tra_arrPt_e0 (P : Params) (fr : ArrFrame) (s : ℝ) (u : E7) (c : ℝ) :
    arrPt P fr s (u + c • E7.e 0) = arrPt P fr s u := by
  have h : v16 (u + c • E7.e 0) = v16 u := by
    ext j
    simp [trh_v16_coord, Fin.succ_ne_zero]
  unfold arrPt
  rw [h]

/-- **D0.** Changing the circle part of an induced map keeps it induced by the same deck element. -/
theorem tra_allowed_circ (P : Params) (fr : ArrFrame) (s : ℝ) (h : Equiv.Perm H) (g : AllowedMap)
    (hh : ∀ z : E7, h (arrPt P fr s z) = arrPt P fr s (g.toFun z)) (c : ℝ) :
    ∀ z : E7, h (arrPt P fr s z) =
      arrPt P fr s ((⟨g.A, g.b + c • E7.e 0, g.fix_phi⟩ : AllowedMap).toFun z) := by
  intro z
  have e : (⟨g.A, g.b + c • E7.e 0, g.fix_phi⟩ : AllowedMap).toFun z = g.toFun z + c • E7.e 0 := by
    simp only [AllowedMap.toFun]; abel
  rw [e, tra_arrPt_e0, hh]

/-- **D1.** The orientation character of a deck element inducing a sign-matrix map `g` on the array
coordinates is the circle sign of `g`: `w(h) = ε₀`. Plan: `arrPt` is onto `H`
(`s ≠ 0`, `abxCFt P · u 1` onto by `trh_cf_inv`), so `h` is determined by `g`; `Φ_F⁻¹ h Φ_F` acts on `E_o` by `g`
(`tra_deck_hat`), hence its linear part on the base is the base part of `ε` (conjugated by `afVec F`, which fixes the
circle); the class `k` of `h` (`trh_sign_exists`, `AtlasModelsTransHiGroup`, `TrhSign P h
(sgnV k)`, whose second component is exactly `w(h) = sgnV k 0`) has base pattern determined by `h`; `g.fix_phi` and
`signFg`/`signVecs` (`AtlasModelsLeavesGroup*`) show that the base pattern determines the circle sign among the eight
`φ₀`-preserving patterns. -/
theorem tra_sign_char (P : Params) (hP : P.L2 = P.L3) (fr : ArrFrame) {s : ℝ} (hs : 0 < s) (h : Pihat)
    (g : AllowedMap) (ε : Fin 7 → Bool) (hg : g.A = signIso ε)
    (hh : ∀ z : E7, (h.1 : Equiv.Perm H) (arrPt P fr s z) = arrPt P fr s (g.toFun z)) :
    (((wPihat h : ℤˣ) : ℤ) : ℝ) = GroupAux.sgn ε 0 := by
  exact TraGroupAux.sign_char P fr hs h g ε hg hh

/-- **D2b (geometric half of D2; `AtlasModelsTransArrGroupAuxD1`: pure parity, no other plane family needed).** A deck element relating two window points
fixes the base point of `o` after conjugation by `Φ_F`: `((Φ_F⁻¹ h Φ_F) o)` has the base coordinates `y²..y⁵` of `o`.
Reduction (`TraGroupAux.deck_of_basefix`, `AtlasModelsTransArrGroupAux3`): with this, D2 follows.
Where the proof is not elementary: write `h' = L_γ L_{s_k} g_k` (`lem_groups_c_decomposition`), `d_i = (e_i − 1) o_i + 2γ_i + s_i`
the base shift (`d_i ∈ 2ℤ`, `o_2, o_3` odd, `o_4, o_5` even). The base equations of `h'(o·exp W) = o·exp W'`,
`W = X + s v⁶ z`, give `L_i d_i = W'_i − e_i W_i`. For `e_i = +1`: `|d_i| ≤ 2(Rm+2)s/L_b ≤ 1/4`, so `d_i = 0`. For `e_i = −1`
`|d_i| ≤ (2|X_i| + 2(Rm+2)s)/L_b`: for `i = y²,y³` `|X_i| ≤ L_i` (`ArrFrameAt`) gives only `|d_i| ≤ 2 + 1/4`, and for `y⁴,y⁵`
NO bound on `X_3, X_4` is in `ArrFrameAt`/`ArrHyp` except `rmin(y₀) = r_q` (and `rmin ≤ √(L₂²+L₃²+L_T²)`, `rml_rmin_le`, is too
weak: `r_q ≥ 0.87 √2 L_b` vs `√2 L_b`). Parity (`γ₀ ≡ γ₂`, `γ₁ ≡ γ₃ mod 2`, `s_k`) kills the classes `g₁, g₂, g_σg₁, g_σg₂`
(parity sums `d₂/2 + d₄/2`, `d₃/2 + d₅/2` odd while two translation coordinates must vanish) except `g_σg₁` (needs `|X_1| ≈ L₂`,
`|X_4| ≈ L₃`) and `g_σg₂` (needs `|X_3| ≈ L₂`, `|X_2| ≈ L₃`), and for the classes `g₃, g_σg₃` (all four `d_i = ±2`, corner
`X ≈ (L,L,L,L)`). In every surviving case `y₀` lies within `≈ L_T` of a plane of ANOTHER family (e.g. the corner point is on
an `F1` plane: `y² ≡ 0, y⁵ ≡ 1 mod 2`), contradicting `r_q = rmin` once `L_b/L_T` is large (this is the reason for `∃ N₁`).
That is the plane-geometry lemma of `arr_rmin` (G1, comment of `tra_geo`: "all other planes at true distance
`≥ L_b/4`"); it needs `rPlane` of the families `F' ≠ F` expressed in the `Φ_F`-frame of `o` (`Xpl`, `Phi{1,2,3}inv`), which no
proved lemma gives. -/
theorem tra_window_basefix (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ (h : Pihat) (z z' : E7), ‖z‖ ≤ Rm + 2 → ‖z'‖ ≤ Rm + 2 →
        (h.1 : Equiv.Perm H) (arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) z) =
          arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) z' →
        (((Phi fr.F)⁻¹ * h.1 * Phi fr.F) fr.o).y2 = fr.o.y2 ∧
        (((Phi fr.F)⁻¹ * h.1 * Phi fr.F) fr.o).y3 = fr.o.y3 ∧
        (((Phi fr.F)⁻¹ * h.1 * Phi fr.F) fr.o).y4 = fr.o.y4 ∧
        (((Phi fr.F)⁻¹ * h.1 * Phi fr.F) fr.o).y5 = fr.o.y5 := by
  exact ⟨0, fun Sf _ k p₀ fr Rm hA h z z' hz hz' hrel =>
    TraD2b.tra_window_basefix' hI Sf k p₀ fr Rm hA h z z' hz hz' hrel⟩

/-- **D2 (window lemma).** A deck element relating two window points of the array chart family
induces a sign-matrix map: it fixes the base point of `o`. Test (by hand):
window points are `≤ 2(Rm+2)s` apart in `H` (true distance), every deck element not fixing the base point of `o` moves
all points within `L_b` of `o` by `≥ L_b/2` (lattice glides by `2L₂`, point reflections about other meeting points,
classes `g₁, g₂` have no fixed base point) and `4(Rm+2)s ≤ L_b/2` by `ArrHyp`. Plan: write `h = L_γ ∘ Q_k`
(`trh_sign_exists`), compute `Φ_F⁻¹ h Φ_F` on `E_o(ξ + z)` (`tra_arrPt_cf`), show its base offset at `o` vanishes, then
the induced map is `z ↦ ε z + b` with `b` central (`trh_aff_base`-type algebra). -/
theorem tra_deck_window (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ (h : Pihat) (z z' : E7), ‖z‖ ≤ Rm + 2 → ‖z'‖ ≤ Rm + 2 →
        (h.1 : Equiv.Perm H) (arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) z) =
          arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) z' →
        ∃ (g : AllowedMap) (kk : Fin 8), g.A = signIso (sgnV kk) ∧
          ∀ u : E7, (h.1 : Equiv.Perm H) (arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) u) =
            arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) (g.toFun u) := by
  obtain ⟨N₁, hN⟩ := tra_window_basefix hI hF Yc hY C K Kt Cp
  refine ⟨N₁, fun Sf hT k p₀ fr Rm hA h z z' hz hz' hrel => ?_⟩
  obtain ⟨f2, f3, f4, f5⟩ := hN Sf hT k p₀ fr Rm hA h z z' hz hz' hrel
  exact TraGroupAux.deck_of_basefix _ fr (hi_scale hI Sf k p₀).pos h f2 f3 f4 f5

/-- **D3.** Allowed maps of a flat model preserve the distance to `L`, hence `rad`:
`g.A` is a linear isometry, `g.toFun` an isometry of `E7` with `g '' L = L` (`m.allowed_L`), so
`infDist (g v) L = infDist v L` (`Metric.infDist_image` for isometries). -/
theorem tra_rad_allowed (m : FlatModel) {g : AllowedMap} (hg : g ∈ m.allowed) (v : E7) :
    m.rad (g.toFun v) = m.rad v ∧ infDist (g.toFun v) m.L = infDist v m.L := by
  exact TraGroupAux.rad_allowed m hg v

end Approx
end EinsteinSmallDiameter
