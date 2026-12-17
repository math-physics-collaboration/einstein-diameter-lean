import EinsteinSmallDiameter.Approx.AtlasModelsTransArrGroup

/-!
# Array-chart transitions: the generic theorem `arr_transition`

From `tra_core` (abstract transition), `tra_base_rel` (exact base algebra in the `o`-frame), and the two
lemmas `tra_geo` (G1) and `tra_theta_close` (R1). For admissible `v, w`, a deck element `h` inducing `g` on the array
coordinates (`h ∘ arrPt = arrPt ∘ g`) whose orientation character is the circle sign of `g`, a free circle constant
`κ`, and an open convex `U` with `U − v ⊆ B(0, 13/10 rad v)`, `traAff U − w ⊆ B(0, 13/10 rad w)`: a `C²` transition `τ`
with `Φ_w(τ x − w) = h • Φ_v(x − v)` upstairs, `τ = traAff` off the circle coordinate, a prescribed circle value at one
point up to `π g_s/s`, and `‖D^j(τ − traAff)‖ ≤ (1 + ‖traAffL‖)² Kθ traE` (`j = 1, 2`). (The trh-K3 circle defect does not
arise: `κ` is part of `traAff`.)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

theorem tra_traE_nonneg (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (Rm : ℝ) : 0 ≤ traE hI Sf k p₀ Rm := by
  unfold traE
  have hs := (hi_scale hI Sf k p₀).pos
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have := hiErr_nonneg Sf k
  positivity

/-- Circle coordinate of `traAffL` when `g.A` multiplies the circle coordinate by `c`. -/
theorem tra_affL_coord0' (P : Params) (s : ℝ) (ξ : E7) (g : AllowedMap) (c : ℝ)
    (hA0 : ∀ ζ : E7, E7.coord 0 (g.A ζ) = c * E7.coord 0 ζ) (v w ζ : E7) :
    E7.coord 0 (traAffL P s ξ g v w ζ) = c * E7.coord 0 ζ := by
  simp only [traAffL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, E7.coord_add, E7.coord_smul, trh_B_coord,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
  rw [hA0]
  simp [trh_B_coord]

/-- **The generic transition theorem of the array charts** (from G1, R1; see the module docstring). -/
theorem arr_transition (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Kθ : ℝ), 0 ≤ Kθ ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ w ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ (h : Pihat) (g : AllowedMap),
      (∀ z : E7, (h.1 : Equiv.Perm H) (arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) z) =
        arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) (g.toFun z)) →
      (∀ ζ : E7, E7.coord 0 (g.A ζ) = (((wPihat h : ℤˣ) : ℤ) : ℝ) * E7.coord 0 ζ) →
      ∀ (κ : ℝ) (U : Set E7), IsOpen U → Convex ℝ U →
      (∀ x ∈ U, x - v ∈ ball (0 : E7) (13 / 10 * (arrM hI Sf k p₀ fr).rad v)) →
      (∀ x ∈ U, traAff (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) (arrXi fr (hiS hI Sf k p₀)) g κ v w x - w ∈
        ball (0 : E7) (13 / 10 * (arrM hI Sf k p₀ fr).rad w)) →
      ∀ x₀ ∈ U, ∀ a : ℝ,
      ∃ τ : E7 → E7, ContDiffOn ℝ 2 τ U ∧
        (∀ x ∈ U, traPhi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) w (τ x - w) =
          h • traPhi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v (x - v)) ∧
        (∀ x, ∀ i : Fin 7, i ≠ 0 → E7.coord i (τ x) =
          E7.coord i (traAff (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) (arrXi fr (hiS hI Sf k p₀)) g κ v w x)) ∧
        |E7.coord 0 (τ x₀) - a| ≤ Real.pi * (Is (k + Sf.N₀)).P.gs / hiS hI Sf k p₀ ∧
        ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (fun x => τ x -
          traAff (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) (arrXi fr (hiS hI Sf k p₀)) g κ v w x) x‖ ≤
          (1 + ‖traAffL (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) (arrXi fr (hiS hI Sf k p₀)) g v w‖) ^ 2 *
            (Kθ * traE hI Sf k p₀ Rm) := by
  obtain ⟨N1, hgeo⟩ := tra_geo hI hF Yc hY C K Kt Cp
  obtain ⟨N2, Kθ, hK, hth⟩ := tra_theta_close hI hF Yc hY C K Kt Cp
  refine ⟨max N1 N2, Kθ, hK, ?_⟩
  intro Sf hT k p₀ fr Rm hA v hv w hw h g hh hA0 κ U hUo hUc hUv hUw x₀ hx₀ a
  have hT1 : TailHyp C K Kt Cp N1 Sf := ⟨hT.1, hT.2.1, hT.2.2.1, (le_max_left _ _).trans hT.2.2.2⟩
  have hT2 : TailHyp C K Kt Cp N2 Sf := ⟨hT.1, hT.2.1, hT.2.2.1, (le_max_right _ _).trans hT.2.2.2⟩
  have hs := (hi_scale hI Sf k p₀).pos
  have h23 := hI.L2_eq_L3 (k + Sf.N₀)
  obtain ⟨hlv, hdv⟩ := hgeo Sf hT1 k p₀ fr Rm hA v hv
  obtain ⟨hlw, hdw⟩ := hgeo Sf hT1 k p₀ fr Rm hA w hw
  have hδ : 0 ≤ Kθ * traE hI Sf k p₀ Rm := mul_nonneg hK (tra_traE_nonneg hI Sf k p₀ Rm)
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact tra_core (Is (k + Sf.N₀)) hs hδ
    (tra_smooth _ p₀ fr _ v (fun y hy => hdv y hy 1 h01))
    (tra_smooth _ p₀ fr _ w (fun y hy => hdw y hy 1 h01))
    (tra_phi_rot _ p₀ fr _ w) (hth Sf hT2 k p₀ fr Rm hA v hv) (hth Sf hT2 k p₀ fr Rm hA w hw) h
    (tra_aff_hasFDerivAt _ _ _ g κ v w) (tra_aff_contDiff _ _ _ g κ v w)
    (tra_affL_coord0' _ _ _ g _ hA0 v w) hUo hUc hUv hUw
    (fun x hx => tra_base_rel (Is (k + Sf.N₀)) h23 p₀ fr hs.ne' h g hh κ v w x hlv hlw
      (hdv _ (hUv x hx) 1 h01) (hdw _ (hUw x hx) 1 h01)) hx₀ a

end Approx
end EinsteinSmallDiameter
