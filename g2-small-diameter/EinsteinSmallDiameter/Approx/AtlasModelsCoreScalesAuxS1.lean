import EinsteinSmallDiameter.Approx.AtlasModelsCoreCtx

/-!
Helpers for the four easy lemmas of `AtlasModelsCoreScales.lean`:
`(g_s/L_T)⁻¹ = 2π(k + N₀ + N₁')/3`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem csa_inv (hI : FamilyScales Is) : ∃ N₁' : ℕ, ∀ (Sf : SolFamily Is) (k : ℕ),
    (coRatio Sf k)⁻¹ = 2 * Real.pi / 3 * ((k + Sf.N₀ + N₁' : ℕ) : ℝ) := by
  obtain ⟨N₁', h⟩ := hI.L2_sq
  refine ⟨N₁', fun Sf k => ?_⟩
  set N := k + Sf.N₀ with hN
  have hT := (Is N).P.LT_pos
  have h2 := (Is N).P.L2_pos
  have h3 : (Is N).P.L3 = (Is N).P.L2 := (hI.L2_eq_L3 N).symm
  have hg := hI.gs_eq N
  have hs := h N
  unfold coRatio
  rw [hg]
  unfold Scales.mt
  rw [h3]
  have hn : (0:ℝ) < ((N + N₁' : ℕ) : ℝ) := by
    by_contra hc
    have : ((N + N₁' : ℕ) : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
    rw [this] at hs
    have : (Is N).P.L2 ^ 2 = 0 := by rw [hs]; ring
    nlinarith
  have hn' : (k + Sf.N₀ + N₁' : ℕ) = N + N₁' := by omega
  rw [hn']
  have hpi := Real.pi_pos
  field_simp
  rw [← hN, hs]
  ring

theorem csa_pos (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) : 0 < (coRatio Sf k)⁻¹ := by
  have := (Is (k + Sf.N₀)).P.gs_pos
  have := (Is (k + Sf.N₀)).P.LT_pos
  unfold coRatio; positivity

theorem csa_tendsto (hI : FamilyScales Is) (Sf : SolFamily Is) : Tendsto (fun k => (coRatio Sf k)⁻¹) atTop atTop := by
  obtain ⟨N₁', h⟩ := csa_inv hI
  simp_rw [h Sf]
  refine Tendsto.const_mul_atTop (by positivity) ?_
  exact tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id)

theorem csa_coRX_tendsto (hI : FamilyScales Is) (Sf : SolFamily Is) : Tendsto (coRX Sf) atTop atTop :=
  (tendsto_rpow_atTop (show (0:ℝ) < 1/8 by norm_num)).comp (csa_tendsto hI Sf)

theorem csa_coErr_tendsto (hI : FamilyScales Is) (Sf : SolFamily Is) : Tendsto (coErr Sf) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k => coRatio Sf k) atTop (𝓝 0) := by
    have := (csa_tendsto hI Sf).inv_tendsto_atTop
    refine this.congr (fun k => ?_)
    simp
  have hc : ContinuousAt (fun x : ℝ => x ^ (1 / 4 : ℝ)) 0 :=
    Real.continuousAt_rpow_const 0 (1/4) (Or.inr (by norm_num))
  have := hc.tendsto.comp h0
  rw [Real.zero_rpow (by norm_num)] at this
  exact this

theorem csa_coRX_ge (hI : FamilyScales Is) (B : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, B ≤ coRX Sf k := by
  obtain ⟨N₁', h⟩ := csa_inv hI
  set M : ℝ := max B 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  refine ⟨⌈(M ^ 8)⌉₊, fun Sf hN k => ?_⟩
  have hsq := h Sf k
  have hN' : M ^ 8 ≤ ((Sf.N₀ : ℕ) : ℝ) := by
    have := Nat.le_ceil (M ^ 8)
    have h2 : ((⌈M ^ 8⌉₊ : ℕ) : ℝ) ≤ (Sf.N₀ : ℝ) := by exact_mod_cast hN
    linarith
  have h4 : ((Sf.N₀ : ℕ) : ℝ) ≤ ((k + Sf.N₀ + N₁' : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Sf.N₀ ≤ k + Sf.N₀ + N₁')
  have hge : M ^ 8 ≤ (coRatio Sf k)⁻¹ := by
    rw [hsq]
    have : 2 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
    have h8 : 0 ≤ M ^ 8 := by positivity
    nlinarith
  unfold coRX
  calc B ≤ M := le_max_left _ _
    _ = (M ^ 8) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hge (by norm_num)

theorem csa_co_lift (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (x : (Sf.datum hI k).M)
    (hx : (Sf.datum hI k).ρ x ≤ (Sf.datum hI k).LT / 32) :
    ∃ (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH), Sf.coreMapD hI k F q = x := by
  have hρ : (Sf.datum hI k).ρ x = min (max ((Is (k + Sf.N₀)).rM x) (Is (k + Sf.N₀)).P.gs) (Scales.Lb (Is (k + Sf.N₀)).P) := rfl
  have hLT : (Sf.datum hI k).LT = (Is (k + Sf.N₀)).P.LT := rfl
  rw [hρ, hLT] at hx
  have hTb := fam_LT_lt hI (k + Sf.N₀)
  have hgs := fam_gs_lt hI (k + Sf.N₀)
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hr1 := hI.r1_eq (k + Sf.N₀)
  have : (Is (k + Sf.N₀)).rM x < (Is (k + Sf.N₀)).P.r1 := by
    rcases min_le_iff.1 hx with h | h
    · have := (le_max_left _ _).trans h
      rw [hr1]; linarith
    · exfalso; linarith
  exact coreMap_onto _ x this

end Approx
end EinsteinSmallDiameter
