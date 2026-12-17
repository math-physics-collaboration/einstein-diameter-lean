import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx

/-!
Helpers for `AtlasModelsBulkHighScales.lean`: `(L_b/L_T)² = 5/3 (k + N₀ + N₁')`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem hsa_Lb_eq (hI : FamilyScales Is) (N : ℕ) : Scales.Lb (Is N).P = (Is N).P.L2 := by
  unfold Scales.Lb
  rw [← hI.L2_eq_L3 N, Real.sqrt_mul_self (Is N).P.L2_pos.le]

/-- `(L_b/L_T)² = 5/3 (k + N₀ + N₁')` for some `N₁'` independent of the member. -/
theorem hsa_inv_sq (hI : FamilyScales Is) : ∃ N₁' : ℕ, ∀ (Sf : SolFamily Is) (k : ℕ),
    (famRatio Sf k)⁻¹ ^ 2 = 5 / 3 * ((k + Sf.N₀ + N₁' : ℕ) : ℝ) := by
  obtain ⟨N₁', h⟩ := hI.L2_sq
  refine ⟨N₁', fun Sf k => ?_⟩
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hL := hsa_Lb_eq hI (k + Sf.N₀)
  unfold famRatio
  rw [hL, inv_div, div_pow, h (k + Sf.N₀)]
  field_simp

theorem hsa_pos (Sf : SolFamily Is) (hI : FamilyScales Is) (k : ℕ) : 0 < (famRatio Sf k)⁻¹ := by
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hL := hsa_Lb_eq hI (k + Sf.N₀)
  have := (Is (k + Sf.N₀)).P.L2_pos
  unfold famRatio
  rw [hL]; positivity

theorem hsa_tendsto (hI : FamilyScales Is) (Sf : SolFamily Is) : Tendsto (fun k => (famRatio Sf k)⁻¹) atTop atTop := by
  obtain ⟨N₁', h⟩ := hsa_inv_sq hI
  have h2 : Tendsto (fun k => (famRatio Sf k)⁻¹ ^ 2) atTop atTop := by
    simp_rw [h Sf]
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    exact tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id)
  have := (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp h2
  refine this.congr (fun k => ?_)
  simp only [Function.comp]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (hsa_pos Sf hI k).le]

theorem hsa_hiRX_tendsto (hI : FamilyScales Is) (Sf : SolFamily Is) : Tendsto (hiRX Sf) atTop atTop :=
  (tendsto_rpow_atTop (show (0:ℝ) < 1/16 by norm_num)).comp (hsa_tendsto hI Sf)

theorem hsa_hiErr_tendsto (hI : FamilyScales Is) (Sf : SolFamily Is) : Tendsto (hiErr Sf) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k => famRatio Sf k) atTop (𝓝 0) := by
    have := (hsa_tendsto hI Sf).inv_tendsto_atTop
    refine this.congr (fun k => ?_)
    simp
  have hc : ContinuousAt (fun x : ℝ => x ^ (1 / 4 : ℝ)) 0 :=
    Real.continuousAt_rpow_const 0 (1/4) (Or.inr (by norm_num))
  have := hc.tendsto.comp h0
  rw [Real.zero_rpow (by norm_num)] at this
  exact this

theorem hsa_hiRX_ge (hI : FamilyScales Is) (B : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, B ≤ hiRX Sf k := by
  obtain ⟨N₁', h⟩ := hsa_inv_sq hI
  set M : ℝ := max B 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  refine ⟨⌈(M ^ 16) ^ 2⌉₊, fun Sf hN k => ?_⟩
  have hu := hsa_pos Sf hI k
  have hsq := h Sf k
  have hN' : (M ^ 16) ^ 2 ≤ ((Sf.N₀ : ℕ) : ℝ) := by
    have := Nat.le_ceil ((M ^ 16) ^ 2)
    have h2 : ((⌈(M ^ 16) ^ 2⌉₊ : ℕ) : ℝ) ≤ (Sf.N₀ : ℝ) := by exact_mod_cast hN
    linarith
  have hge : M ^ 16 ≤ (famRatio Sf k)⁻¹ := by
    by_contra hlt
    push_neg at hlt
    have h3 : (famRatio Sf k)⁻¹ ^ 2 < (M ^ 16) ^ 2 := by
      exact pow_lt_pow_left₀ hlt hu.le (by norm_num)
    have h4 : ((Sf.N₀ : ℕ) : ℝ) ≤ ((k + Sf.N₀ + N₁' : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Sf.N₀ ≤ k + Sf.N₀ + N₁')
    have h5 : 0 ≤ ((k + Sf.N₀ + N₁' : ℕ) : ℝ) := by positivity
    nlinarith
  unfold hiRX
  calc B ≤ M := le_max_left _ _
    _ = (M ^ 16) ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hge (by norm_num)

theorem hsa_hi_lift (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (x : (Sf.datum hI k).M)
    (hx : RegBulkHigh hI Sf k 1 x) : ∃ p₀ : BulkCover (Is (k + Sf.N₀)).D, Sf.bulkMapD hI k p₀ = x := by
  have hP := (Is (k + Sf.N₀)).P
  unfold RegBulkHigh at hx
  have hρ : (Sf.datum hI k).ρ x = min (max ((Is (k + Sf.N₀)).rM x) (Is (k + Sf.N₀)).P.gs) (Scales.Lb (Is (k + Sf.N₀)).P) := rfl
  have hLT : (Sf.datum hI k).LT = (Is (k + Sf.N₀)).P.LT := rfl
  have hLb : (Sf.datum hI k).Lb = Scales.Lb (Is (k + Sf.N₀)).P := rfl
  rw [hLT, hLb] at hx
  rw [hρ] at hx
  have hRlt := (Is (k + Sf.N₀)).P.R_lt_LT
  have hTb := fam_LT_lt hI (k + Sf.N₀)
  have hgs := fam_gs_lt hI (k + Sf.N₀)
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hsq : (Is (k + Sf.N₀)).P.LT < Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) := by
    rw [Real.lt_sqrt hT.le]; nlinarith
  have hmin := hx.trans_le (min_le_left _ _)
  have hr : (Is (k + Sf.N₀)).P.R < (Is (k + Sf.N₀)).rM x := by
    by_contra hcon
    push_neg at hcon
    have h1 : max ((Is (k + Sf.N₀)).rM x) (Is (k + Sf.N₀)).P.gs ≤ max (Is (k + Sf.N₀)).P.R (Is (k + Sf.N₀)).P.gs :=
      max_le_max hcon le_rfl
    have h2 : max (Is (k + Sf.N₀)).P.R (Is (k + Sf.N₀)).P.gs < Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) :=
      max_lt (by linarith) (by linarith)
    linarith
  exact bulkMap_onto _ x hr

end Approx
end EinsteinSmallDiameter
