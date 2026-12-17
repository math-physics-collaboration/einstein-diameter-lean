import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC6
import EinsteinSmallDiameter.Existence.BlowupHyps

/-!
# Helpers of `UniformEstimates.lean` (C, 7): `half_full_core`

`half_full_core` is `half_full_comparison` (same statement, `C¹` hypothesis included) proved from (A5)
(`H.trans`, with the `C²` clause), `rho_compare`, the atlas chain rule `brc_atlas_read`, the
pull-back estimates (`pullAlt_comp_holder_bound'` at level 1, `brc_comp0` at level 0, packaged as
`BrcLocalComp`) and the patching lemmas `brc_Nj_patch`. The constant is
`C = κ Λ + 1` with `κ = 3 (1 + 2 r^{-α})`, `r = min r₁ 1`, `Λ = 2^k K (1+C_T)^e 2^{m − δ}`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The pull-back estimate at level `j ∈ {0,1}`, as a predicate. -/
def BrcLocalComp (j k : ℕ) (α : ℝ≥0) (K : ℝ) (e : ℕ) : Prop :=
  ∀ (c : E7) (ρ CT Cg : ℝ) (B' : Set E7) (τ : E7 → E7) (g : E7 → Alt k),
      ρ ≤ 1 → 0 ≤ CT → 0 ≤ Cg → IsOpen B' → ContDiffOn ℝ 2 τ (ball c ρ) →
      holderENormOn 2 α (ball c ρ) τ ≤ ENNReal.ofReal CT → (∀ q ∈ ball c ρ, τ q ∈ B') →
      ContDiffOn ℝ 1 g B' → holderENormOn j α B' g ≤ ENNReal.ofReal Cg →
      holderENormOn j α (ball c ρ) (fun q => pullAlt (fderiv ℝ τ q) (g (τ q))) ≤
        ENNReal.ofReal (K * (1 + CT) ^ e * Cg)

/-- The pull-back estimate holds at levels `0` and `1` with some constant `K ≥ 0` and exponent `e`. -/
theorem brcLocalComp_exists (j k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) (hj : j ≤ 1) :
    ∃ (K : ℝ) (e : ℕ), 0 ≤ K ∧ BrcLocalComp j k α K e := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
  · obtain ⟨K, hK0, hK⟩ := brc_comp0 k hα
    exact ⟨K, k + 1, hK0, fun c ρ CT Cg B' τ g hρ hCT hCg _ h2 hN hm _ hgN =>
      hK c ρ CT Cg B' τ g hρ hCT hCg h2 hN hm hgN⟩
  · obtain ⟨K, hK0, hK⟩ := brcSpec_exists k hα
    exact ⟨K, k + 2, hK0, fun c ρ CT Cg B' τ g hρ hCT hCg hB' h2 hN hm hg hgN =>
      hK c ρ CT Cg B' τ g hρ hCT hCg hB' h2 hN hm hg hgN⟩

/-- Patching of `C^{j,α}` norms on balls `ball q ρ` (`q ∈ s`) to `s`, `j ≤ 1`. -/
theorem brc_Nj_patch {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) {α : ℝ≥0}
    (hj : j ≤ 1) {f : E7 → F} {s : Set E7} {ρ Y : ℝ} (hρ : 0 < ρ) (hY : 0 ≤ Y)
    (h : ∀ q ∈ s, holderENormOn j α (ball q ρ) f ≤ ENNReal.ofReal Y) :
    holderENormOn j α s f ≤ ENNReal.ofReal (3 * (Y + 2 * Y * (ρ ^ (-(α : ℝ))))) := by
  have hA : 0 ≤ Y + 2 * Y * (ρ ^ (-(α : ℝ))) := by positivity
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
  · refine (brc_N0_patch hρ hY h).trans ?_
    rw [← ENNReal.ofReal_add hY hA]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ 2 * Y * (ρ ^ (-(α : ℝ))) := by positivity
    linarith
  · refine (brc_N1_patch hρ hY h).trans ?_
    rw [← ENNReal.ofReal_add hA hA, ← ENNReal.ofReal_add (by positivity) hA]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `‖c f‖_{C^{j,α}} ≤ c ‖f‖_{C^{j,α}}`, `j ≤ 1`, `c ≥ 0`. -/
theorem brc_Nj_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) (hj : j ≤ 1)
    (α : ℝ≥0) (s : Set E7) (f : E7 → F) {c : ℝ} (hc : 0 ≤ c) :
    holderENormOn j α s (c • f) ≤ ENNReal.ofReal c * holderENormOn j α s f := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
  · exact brc_smul0 α s f hc
  · exact brc_smul α s f hc

/-- Weight ratio: `ω(z) = ω(x) (ρ z/ρ x)^(m − δ)` for `ω = w_δ⁻¹ ρ^m`. -/
theorem brc_omega_ratio (D : G2Datum) (δ : ℝ) (m : ℝ) (x z : D.M) :
    (D.w δ z)⁻¹ * D.ρ z ^ m = ((D.w δ x)⁻¹ * D.ρ x ^ m) * (D.ρ z / D.ρ x) ^ (m - δ) := by
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hx := D.ρ_pos x
  have hz := D.ρ_pos z
  unfold G2Datum.w
  rw [← Real.rpow_neg (div_pos hz hLb).le, ← Real.rpow_neg (div_pos hx hLb).le,
    Real.div_rpow hz.le hLb.le, Real.div_rpow hx.le hLb.le, Real.div_rpow hz.le hx.le,
    Real.rpow_sub hz, Real.rpow_sub hx]
  have h1 : D.ρ x ^ δ ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have h2 : D.ρ x ^ m ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have h3 : D.Lb ^ (-δ) ≠ 0 := (Real.rpow_pos_of_pos hLb _).ne'
  rw [Real.rpow_neg hz.le, Real.rpow_neg hx.le, Real.rpow_neg hLb.le]
  field_simp


variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Half-ball / full-ball comparison** (the statement of `half_full_comparison`). -/
theorem half_full_core (H : L2Hyps D α δ) {k : ℕ} (j m : ℕ) (hj : j ≤ 1) :
    ∃ C : ℝ≥0, ∀ i (u : TauCeti.RoughForm 𝓘₇ (D i).M ℝ k), TauCeti.IsSmoothForm 𝓘₇ 1 u →
      (H.G.atlas i).weightedNorm j δ m u ≤ C * (H.G.atlas i).weightedNormOn (H.G.c₀ / 2) j δ m u := by
  classical
  have hα1 : α ≤ 1 := H.hα1.le
  obtain ⟨r₁, hr₁, CT, htr⟩ := H.trans
  obtain ⟨K, e, hK0, hK⟩ := brcLocalComp_exists j k hα1 hj
  set r : ℝ := min r₁ 1 with hr
  have hrpos : 0 < r := lt_min hr₁ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set CT' : ℝ := max CT 0 with hCT'
  have hCT0 : 0 ≤ CT' := le_max_right _ _
  set κ : ℝ := 3 * (1 + 2 * (r ^ (-(α : ℝ)))) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set Λ : ℝ := (2 : ℝ) ^ k * K * (1 + CT') ^ e * (2 : ℝ) ^ ((m : ℝ) - δ) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hCpos : 0 < κ * Λ + 1 := by positivity
  refine ⟨(κ * Λ + 1).toNNReal, ?_⟩
  intro i u hu
  set A := H.G.atlas i with hA
  have hC0 : (((κ * Λ + 1).toNNReal : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    simpa using hCpos
  by_cases hWt : (A.weightedNormOn (H.G.c₀ / 2) j δ m u) = ⊤
  · rw [hWt, ENNReal.mul_top hC0]; exact le_top
  set W := A.weightedNormOn (H.G.c₀ / 2) j δ m u with hW
  set Wr : ℝ := W.toReal with hWr
  have hWr0 : 0 ≤ Wr := ENNReal.toReal_nonneg
  have hWeq : W = ENNReal.ofReal Wr := (ENNReal.ofReal_toReal hWt).symm
  unfold ScaleAtlas.weightedNorm
  refine iSup_le fun x => ?_
  have hρx := (D i).ρ_pos x
  set ωx : ℝ := ((D i).w δ x)⁻¹ * (D i).ρ x ^ (m : ℝ) with hωx
  have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
  have hwpos : ∀ y : (D i).M, 0 < (D i).w δ y := fun y =>
    Real.rpow_pos_of_pos (div_pos ((D i).ρ_pos y) hLb) _
  have hωpos : ∀ y : (D i).M, 0 < ((D i).w δ y)⁻¹ * (D i).ρ y ^ (m : ℝ) := fun y =>
    mul_pos (inv_pos.2 (hwpos y)) (Real.rpow_pos_of_pos ((D i).ρ_pos y) _)
  have hωx0 : 0 < ωx := hωpos x
  set Y : ℝ := Λ * Wr / ωx with hY
  have hY0 : 0 ≤ Y := by positivity
  have hclaim : ∀ p ∈ ball (0 : E7) H.G.c₀, holderENormOn j α (ball p r)
      (fun y => ((D i).ρ x)⁻¹ ^ k • chartReading (A.chart x) u y) ≤ ENNReal.ofReal Y := by
    intro p hp
    obtain ⟨τ, hτ0, hτ, hτN, hτ2⟩ := htr i x p hp
    set z := A.chart x p with hz
    have hρz := (D i).ρ_pos z
    have hsub : ball p r ⊆ ball p r₁ := ball_subset_ball (min_le_left _ _)
    have hρcmp := A.rho_compare x p hp
    set g : E7 → Alt k := fun y => ((D i).ρ z)⁻¹ ^ k • chartReading (A.chart z) u y with hg
    have hg1 : ContDiffOn ℝ 1 g (ball (0 : E7) (H.G.c₀ / 2)) :=
      ((contDiff_chartReading _ (A.smooth z) u hu).const_smul _).contDiffOn
    have hgW : ENNReal.ofReal (((D i).w δ z)⁻¹ * (D i).ρ z ^ (m : ℝ)) *
        holderENormOn j α (ball (0 : E7) (H.G.c₀ / 2)) g ≤ W :=
      le_iSup (fun y => ENNReal.ofReal (((D i).w δ y)⁻¹ * (D i).ρ y ^ (m : ℝ)) *
        holderENormOn j α (ball (0 : E7) (H.G.c₀ / 2))
          (fun p => ((D i).ρ y)⁻¹ ^ k • chartReading (A.chart y) u p)) z
    have hωz0 := hωpos z
    have hgfin : holderENormOn j α (ball (0 : E7) (H.G.c₀ / 2)) g ≠ ⊤ := by
      intro h
      rw [h, ENNReal.mul_top (by simpa using hωz0)] at hgW
      exact hWt (top_le_iff.1 hgW)
    set Cg : ℝ := (holderENormOn j α (ball (0 : E7) (H.G.c₀ / 2)) g).toReal with hCg
    have hCg0 : 0 ≤ Cg := ENNReal.toReal_nonneg
    have hgN : holderENormOn j α (ball (0 : E7) (H.G.c₀ / 2)) g ≤ ENNReal.ofReal Cg :=
      (ENNReal.ofReal_toReal hgfin).ge
    have hωCg : (((D i).w δ z)⁻¹ * (D i).ρ z ^ (m : ℝ)) * Cg ≤ Wr := by
      have h1 : ENNReal.ofReal ((((D i).w δ z)⁻¹ * (D i).ρ z ^ (m : ℝ)) * Cg) ≤ ENNReal.ofReal Wr := by
        calc ENNReal.ofReal ((((D i).w δ z)⁻¹ * (D i).ρ z ^ (m : ℝ)) * Cg)
            = ENNReal.ofReal (((D i).w δ z)⁻¹ * (D i).ρ z ^ (m : ℝ)) * ENNReal.ofReal Cg :=
              ENNReal.ofReal_mul hωz0.le
          _ = ENNReal.ofReal (((D i).w δ z)⁻¹ * (D i).ρ z ^ (m : ℝ)) *
              holderENormOn j α (ball (0 : E7) (H.G.c₀ / 2)) g := by
              rw [hCg, ENNReal.ofReal_toReal hgfin]
          _ ≤ W := hgW
          _ = ENNReal.ofReal Wr := hWeq
      exact (ENNReal.ofReal_le_ofReal_iff hWr0).1 h1
    -- comparison of weights
    set t : ℝ := (D i).ρ z / (D i).ρ x with ht
    have ht1 : 1 / 2 ≤ t := by
      rw [ht, le_div_iff₀ hρx]; linarith [hρcmp.1]
    have ht2 : t ≤ 2 := by
      rw [ht, div_le_iff₀ hρx]; linarith [hρcmp.2]
    have hexp : 0 ≤ (m : ℝ) - δ := by
      have : δ ≤ 0 := H.hδ0.le
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hωz : ((D i).w δ z)⁻¹ * (D i).ρ z ^ (m : ℝ) = ωx * t ^ ((m : ℝ) - δ) :=
      brc_omega_ratio (D i) δ m x z
    have h2e : 0 < (2 : ℝ) ^ ((m : ℝ) - δ) := Real.rpow_pos_of_pos (by norm_num) _
    have hhalf : ((2 : ℝ) ^ ((m : ℝ) - δ))⁻¹ ≤ t ^ ((m : ℝ) - δ) := by
      have := Real.rpow_le_rpow (by norm_num) ht1 hexp
      rw [one_div, Real.inv_rpow (by norm_num)] at this
      exact this
    have hωxz : ωx ≤ (2 : ℝ) ^ ((m : ℝ) - δ) * (((D i).w δ z)⁻¹ * (D i).ρ z ^ (m : ℝ)) := by
      rw [hωz]
      have := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hωx0.le h2e.le)
      calc ωx = (2 : ℝ) ^ ((m : ℝ) - δ) * ωx * ((2 : ℝ) ^ ((m : ℝ) - δ))⁻¹ := by
            field_simp
        _ ≤ _ := by nlinarith [this]
    have hCgY : Cg ≤ (2 : ℝ) ^ ((m : ℝ) - δ) * Wr / ωx := by
      rw [le_div_iff₀ hωx0]
      calc Cg * ωx ≤ Cg * ((2 : ℝ) ^ ((m : ℝ) - δ) * (((D i).w δ z)⁻¹ * (D i).ρ z ^ (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hωxz hCg0
        _ = (2 : ℝ) ^ ((m : ℝ) - δ) * ((((D i).w δ z)⁻¹ * (D i).ρ z ^ (m : ℝ)) * Cg) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hωCg h2e.le
    -- the local estimate
    have hτ2' : ContDiffOn ℝ 2 τ (ball p r) := hτ2.mono hsub
    have hΨ : ∀ q ∈ ball p r, A.chart z (τ q) = A.chart x q := fun q hq => (hτ q (hsub hq)).2
    have hread : ∀ q ∈ ball p r, ((D i).ρ x)⁻¹ ^ k • chartReading (A.chart x) u q =
        (t ^ k) • (fun q => pullAlt (fderiv ℝ τ q) (g (τ q))) q := fun q hq =>
      brc_atlas_read (A.smooth z) u hρx hρz hτ2' hΨ hq
    have hcongr := holderENormOn_congr_open j α (isOpen_ball (x := p) (ε := r))
      (f := fun y => ((D i).ρ x)⁻¹ ^ k • chartReading (A.chart x) u y)
      (g := (t ^ k) • (fun q => pullAlt (fderiv ℝ τ q) (g (τ q)))) hread
    rw [hcongr]
    have ht0 : 0 ≤ t ^ k := pow_nonneg (by linarith) k
    refine (brc_Nj_smul j hj α _ _ ht0).trans ?_
    have hP := hK p r CT' Cg (ball (0 : E7) (H.G.c₀ / 2)) τ g hr1 hCT0 hCg0 isOpen_ball hτ2'
      ((holderENormOn_mono 2 α hsub τ).trans (hτN.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
      (fun q hq => (hτ q (hsub hq)).1) hg1 hgN
    refine (mul_le_mul' le_rfl hP).trans ?_
    rw [← ENNReal.ofReal_mul ht0]
    refine ENNReal.ofReal_le_ofReal ?_
    have htk : t ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) ht2 k
    have hKc : 0 ≤ K * (1 + CT') ^ e := by positivity
    calc t ^ k * (K * (1 + CT') ^ e * Cg) ≤ 2 ^ k * (K * (1 + CT') ^ e * ((2 : ℝ) ^ ((m : ℝ) - δ) * Wr / ωx)) := by
          gcongr
      _ = Y := by rw [hY, hΛ]; ring
  have hpatch := brc_Nj_patch j hj hrpos hY0 hclaim
  calc ENNReal.ofReal ωx * holderENormOn j α (ball (0 : E7) H.G.c₀)
        (fun y => ((D i).ρ x)⁻¹ ^ k • chartReading (A.chart x) u y)
      ≤ ENNReal.ofReal ωx * ENNReal.ofReal (3 * (Y + 2 * Y * (r ^ (-(α : ℝ))))) :=
        mul_le_mul' le_rfl hpatch
    _ = ENNReal.ofReal (κ * Λ * Wr) := by
        rw [← ENNReal.ofReal_mul hωx0.le]
        congr 1
        rw [hY, hκ]
        field_simp
    _ ≤ ((κ * Λ + 1).toNNReal : ℝ≥0∞) * W := by
        rw [hWeq]
        rw [show (((κ * Λ + 1).toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (κ * Λ + 1) from rfl,
          ← ENNReal.ofReal_mul hCpos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_nonneg hκ0 hΛ0, hWr0]

end Existence
end EinsteinSmallDiameter
