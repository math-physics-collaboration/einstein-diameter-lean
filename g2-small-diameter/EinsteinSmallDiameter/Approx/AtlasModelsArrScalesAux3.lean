import EinsteinSmallDiameter.Approx.AtlasModelsArrScalesAux2

/-!
Helpers for `AtlasModelsArrScales.lean`: the lifts NS5, NS6 (NS6
with the hypothesis `32 R ≤ L_T`, which holds in the tail) and the tail lemma `ars_R32`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem ars_two_gs_lt_R (I : ConstructionInput) : 2 * I.P.gs < I.P.R := by
  have h1 := I.hR
  have h2 := I.AH.two_lt_R₁
  have h3 := I.P.gs_pos
  nlinarith

theorem ars_R₁_gt_two {R₁ : ℝ} (I : ConstructionInput) (h : I.P.R = R₁ * I.P.gs) : 2 < R₁ := by
  have h1 := ars_two_gs_lt_R I
  have h3 := I.P.gs_pos
  rw [h] at h1
  nlinarith

theorem ars_nearT0_le {R₁ : ℝ} (h : 2 < R₁) : R₁ * nearT0 R₁ < 1 := by
  unfold nearT0
  have h0 : 0 < (100 * R₁)⁻¹ := by positivity
  have h1 : (100 * R₁)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; linarith
  have h2 : (100 * R₁)⁻¹ ^ (4 / 3 : ℝ) ≤ (100 * R₁)⁻¹ ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num)
  rw [Real.rpow_one] at h2
  have h3 : R₁ * (100 * R₁)⁻¹ = 1 / 100 := by field_simp
  nlinarith

/-- Unfolded form of the scale at `x`. -/
theorem ars_rho_le (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (x : (Sf.datum hI k).M) :
    (Sf.datum hI k).ρ x ≤ max ((Is (k + Sf.N₀)).rM x) (Is (k + Sf.N₀)).P.gs :=
  min_le_left _ _

/-- NS5. -/
theorem ars_near_lift (hI : FamilyScales Is) (Sf : SolFamily Is) (R₁ : ℝ)
    (hR₁ : ∀ N, (Is N).P.R = R₁ * (Is N).P.gs)
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (htN : t < nearT0 R₁) (k : ℕ) (x : (Sf.datum hI k).M)
    (hx : RegNear hI Sf k t x) : ∃ p₀ : BulkCover (Is (k + Sf.N₀)).D, Sf.bulkMapD hI k p₀ = x := by
  have hR1 : 2 < R₁ := ars_R₁_gt_two (Is (k + Sf.N₀)) (hR₁ _)
  have hgs := (Is (k + Sf.N₀)).P.gs_pos
  have hgsd : (Sf.datum hI k).gs = (Is (k + Sf.N₀)).P.gs := rfl
  have hx2 : (Is (k + Sf.N₀)).P.gs < t * (Sf.datum hI k).ρ x := by rw [← hgsd]; exact hx.2
  have hρ := ars_rho_le hI Sf k x
  have h0 := ars_nearT0_le hR1
  have hρpos : 0 < (Sf.datum hI k).ρ x := (Sf.datum hI k).ρ_pos x
  have hRt : R₁ * t < 1 := by nlinarith
  have h1 : R₁ * (Is (k + Sf.N₀)).P.gs < (Sf.datum hI k).ρ x := by
    have : R₁ * (Is (k + Sf.N₀)).P.gs < R₁ * (t * (Sf.datum hI k).ρ x) :=
      mul_lt_mul_of_pos_left hx2 (by linarith)
    nlinarith
  have hr : (Is (k + Sf.N₀)).P.R < (Is (k + Sf.N₀)).rM x := by
    rw [hR₁]
    by_contra hcon
    push_neg at hcon
    have h2 : max ((Is (k + Sf.N₀)).rM x) (Is (k + Sf.N₀)).P.gs ≤ R₁ * (Is (k + Sf.N₀)).P.gs :=
      max_le hcon (by nlinarith)
    linarith
  exact bulkMap_onto _ x hr

/-- Tail: `32 R ≤ L_T` for all members. -/
theorem ars_R32 (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k,
      32 * (Is (k + Sf.N₀)).P.R ≤ (Is (k + Sf.N₀)).P.LT := by
  obtain ⟨R₁, hR₁pos, hR₁⟩ := hI.R_eq
  obtain ⟨N₁, h⟩ := hsa_hiRX_ge hI (80 * R₁ + 2)
  refine ⟨N₁, fun Sf hN k => ?_⟩
  have hu := h Sf hN k
  have hgs := ars_gs hI Sf k
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hu1 : 1 ≤ hiRX Sf k := by linarith
  have hu32 : hiRX Sf k ≤ hiRX Sf k ^ 32 := le_self_pow₀ hu1 (by norm_num)
  have hp := Real.pi_gt_three
  rw [hR₁, hgs]
  generalize hiRX Sf k = u at *
  generalize (Is (k + Sf.N₀)).P.LT = T at *
  have hu0 : 0 < u := by linarith
  have h32 : 0 < u ^ 32 := by positivity
  rw [mul_div_assoc', mul_div_assoc', ← mul_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_pos hT h32]

/-- NS6 (extra hypothesis `32 R ≤ L_T`, true in the tail by `ars_R32`). -/
theorem ars_lo_lift (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (t : ℝ)
    (h32 : 32 * (Is (k + Sf.N₀)).P.R ≤ (Is (k + Sf.N₀)).P.LT) (x : (Sf.datum hI k).M)
    (hx : RegBulkLow hI Sf k t x) : ∃ p₀ : BulkCover (Is (k + Sf.N₀)).D, Sf.bulkMapD hI k p₀ = x := by
  have hgs := ars_two_gs_lt_R (Is (k + Sf.N₀))
  have hR0 := (Is (k + Sf.N₀)).P.R_pos
  have hρ := ars_rho_le hI Sf k x
  have hLT : (Sf.datum hI k).LT = (Is (k + Sf.N₀)).P.LT := rfl
  have hx1 : (Is (k + Sf.N₀)).P.LT / 32 < (Sf.datum hI k).ρ x := by rw [← hLT]; exact hx.1
  have hr : (Is (k + Sf.N₀)).P.R < (Is (k + Sf.N₀)).rM x := by
    by_contra hcon
    push_neg at hcon
    have h2 : max ((Is (k + Sf.N₀)).rM x) (Is (k + Sf.N₀)).P.gs ≤ (Is (k + Sf.N₀)).P.R :=
      max_le hcon (by linarith)
    linarith
  exact bulkMap_onto _ x hr

end Approx
end EinsteinSmallDiameter
