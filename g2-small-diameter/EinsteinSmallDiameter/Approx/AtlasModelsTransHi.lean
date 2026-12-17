import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCore

/-!
# Transitions of the bulkHigh model charts: the generic theorem `mdl_transition`

`mdl_transition`: for every member of the family in the upper bulk, every model `m` with `TrhModel` (margin to all base
planes, allowed maps induced; `hiMV`, `hiMIV`), every size `2 ≤ R ≤ hiRX`, admissible `v, w`, deck element `h` of
sign class `ε`, and open convex `U ⊆ B(v, rad v)` mapped into `B(w, rad w)` by the base transition `ℓ = trhAff`
(`‖Dℓ‖ ≤ 2`), there is a `C²` transition `τ` with `Φ_w(τ x − w) = h • Φ_v(x − v)` upstairs, `τ = ℓ` off the circle
coordinate, a prescribed circle value at one point up to `π g_s/s`, and `‖D^j(τ − ℓ)‖ ≤ Ct · hiErr` (`j = 1, 2`).
The constants `N₁, Ct` come before the family. Dependence: `Ct = 9K` with `K` the constant of `hiB_theta_close`; the
underlying error is `K R³(m̃ s + ε log(1/ε) R)`, `≤ K hiErr` for `R ≤ hiRX` (`trh_tail`). The distance `ℓ − g` to the
target allowed map is pure algebra (`trh_aff_eq`): `‖ℓ − (εx + δ₀)‖ ≤ 4 m̃ s (|v||x| + |δ₀||x| + |w||δ₀| + |w||x|)`.
The six lemmas follow in `AtlasModelsTransHiCor` (generic model) and `AtlasModelsTransHiLeaves` (`hiMV`, `hiMIV`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- **The generic transition theorem of the bulkHigh model charts** (from `trh_read`, `trh_tail`, `trh_core`; see the module docstring). Proof (plumbing,
about 80 lines): `trh_read hI hF` gives `K, N₀`; `trh_tail hI 0` gives `N₁'`; `N₁ := max ⌈N₀⌉₊ N₁'`, `Ct := 9 K`;
then `trh_core` with `δ = K R³(m̃ s + E R)` (`TrhScale` and `R³(…) ≤ hiErr` from `trh_tail`) and
`(1 + ‖trhAffL‖)² δ ≤ 9 K hiErr`. -/
theorem mdl_transition (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (N₁ : ℕ) (Ct : ℝ), 0 ≤ Ct ∧ ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ (m : FlatModel) (R : ℝ),
        TrhModel (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) m R →
        2 ≤ R → R ≤ hiRX Sf k →
      ∀ v ∈ m.Adm R, ∀ w ∈ m.Adm R, ∀ (h : Pihat) (ε : Fin 7 → Bool), TrhSign (Is (k + Sf.N₀)).P h ε →
      ‖trhAffL (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) ε
          (trhDelta (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) h (toE6 (bulkProj (Is (k + Sf.N₀)).D p₀))) v w‖ ≤ 2 →
      ∀ U : Set E7, IsOpen U → Convex ℝ U → U ⊆ ball v (m.rad v) →
      (∀ x ∈ U, trhAff (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) ε
          (trhDelta (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) h (toE6 (bulkProj (Is (k + Sf.N₀)).D p₀))) v w x ∈
            ball w (m.rad w)) →
      ∀ x₀ ∈ U, ∀ a : ℝ,
      ∃ τ : E7 → E7, ContDiffOn ℝ 2 τ U ∧
        (∀ x ∈ U, bulkChartUp (Is (k + Sf.N₀)) (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) w) (hiS hI Sf k p₀)
            (τ x - w) =
          h • bulkChartUp (Is (k + Sf.N₀)) (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v) (hiS hI Sf k p₀) (x - v)) ∧
        (∀ x, ∀ i : Fin 7, i ≠ 0 → E7.coord i (τ x) = E7.coord i (trhAff (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) ε
          (trhDelta (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) h (toE6 (bulkProj (Is (k + Sf.N₀)).D p₀))) v w x)) ∧
        |E7.coord 0 (τ x₀) - a| ≤ Real.pi * (Is (k + Sf.N₀)).P.gs / hiS hI Sf k p₀ ∧
        ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (fun x => τ x - trhAff (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) ε
          (trhDelta (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) h (toE6 (bulkProj (Is (k + Sf.N₀)).D p₀))) v w x) x‖ ≤
            Ct * hiErr Sf k := by
  obtain ⟨K, N₀, hK, hread⟩ := trh_read hI hF
  obtain ⟨N₁', htail⟩ := trh_tail hI 0
  refine ⟨max ⌈N₀⌉₊ N₁', 9 * K, by positivity, ?_⟩
  intro Sf hN k p₀ hreg m R hm hR2 hRX v hv w hw h ε hh hT U hUo hUc hUv hUw x₀ hx₀ a
  obtain ⟨hsc, herr, -, -, -, -⟩ := htail Sf ((le_max_right _ _).trans hN) k p₀ hreg R hR2 hRX
  have hNk : N₀ ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 : ⌈N₀⌉₊ ≤ k + Sf.N₀ := (le_max_left _ _).trans (hN.trans (Nat.le_add_left _ _))
    exact (Nat.le_ceil N₀).trans (by exact_mod_cast h1)
  have hr := hread (k + Sf.N₀) hNk p₀ (hiS hI Sf k p₀) m R hm hsc
  set X : ℝ := R ^ 3 * (Scales.mt (Is (k + Sf.N₀)).P * hiS hI Sf k p₀ + Scales.ε (Is (k + Sf.N₀)).P *
    Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) * R) with hX
  have hδeq : ∀ y ∈ ball (0 : E7) (m.rad v), ∀ j ≤ 1,
      ‖iteratedFDeriv ℝ j (trhErr (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v) y‖ ≤ K * X := by
    intro y hy j hj
    have := (hr v hv).2 y hy j hj
    rw [hX, ← mul_assoc]
    exact this
  have hR0 : 0 < R := by linarith
  have hδ0 : 0 ≤ K * X := by
    have h0 : (0 : E7) ∈ ball (0 : E7) (m.rad v) := mem_ball_self (trh_rad_pos hR0 hv).1
    exact (norm_nonneg _).trans (hδeq 0 h0 0 (Nat.zero_le _))
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := trh_core (Is (k + Sf.N₀)) p₀ m hm hsc hδ0
    (fun v' hv' => ⟨(hr v' hv').1, fun y hy j hj => by
      have := (hr v' hv').2 y hy j hj
      rw [hX, ← mul_assoc]
      exact this⟩) hv hw h ε hh hUo hUc hUv hUw hx₀ a
  refine ⟨τ, h1, h2, h3, h4, fun x hx j hj1 hj2 => (h5 x hx j hj1 hj2).trans ?_⟩
  have hTn := norm_nonneg (trhAffL (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) ε
    (trhDelta (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) h (toE6 (bulkProj (Is (k + Sf.N₀)).D p₀))) v w)
  have h9 : (1 + ‖trhAffL (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) ε
      (trhDelta (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) h (toE6 (bulkProj (Is (k + Sf.N₀)).D p₀))) v w‖) ^ 2 ≤ 9 := by
    nlinarith
  calc _ ≤ 9 * (K * X) := mul_le_mul_of_nonneg_right h9 hδ0
    _ ≤ 9 * K * hiErr Sf k := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr hK) (by norm_num)

end Approx
end EinsteinSmallDiameter
