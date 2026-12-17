import EinsteinSmallDiameter.Approx.Verify
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndCoreY

/-!
# Helpers for `diam_core` / `diam_bulk`

* `dp_finite_diam`: a closed connected datum has finite diameter for `g_φ` (finitely many unit balls). It disposes of
  the finitely many indices for which `ApproxSolution.err` is not small.
* `dp_hit_path`: in the Atiyah–Hitchin manifold, from `y` with `r y ≤ ρ` there is a `C¹` path inside `{r ≤ ρ}` ending
  on `{r = ρ}` of length `≤ C_d(2 + 2ρ) + η` (from `AHEndFacts.dist_le_of_end`).
-/

open Filter Set Bundle MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal Topology
open Manifold

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- A closed connected datum has finite diameter for `g_φ` (compactness: finitely many balls of radius 1). -/
theorem dp_finite_diam (D : G2Datum) :
    ∃ B : ℝ, ∀ x y : D.M,
      riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) x)
        (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) y) ≤ ENNReal.ofReal B := by
  set W := TauCeti.WithMetric (Assembly.formMetric D) with hW
  have hU : ∀ w : W, IsOpen {y : W | riemannianEDist 𝓘(ℝ, E7) w y < 1} :=
    fun w ↦ TauCeti.Manifold.isOpen_setOfPred_riemannianEDist_lt 𝓘(ℝ, E7) w 1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hU (fun y _ ↦
    Set.mem_iUnion.2 ⟨y, show riemannianEDist 𝓘(ℝ, E7) y y < 1 by rw [riemannianEDist_self]; exact zero_lt_one⟩)
  have hfin : ∀ w w' : W, riemannianEDist 𝓘(ℝ, E7) w w' ≠ ⊤ := fun w w' ↦
    (TauCeti.Manifold.riemannianEDist_lt_top 𝓘(ℝ, E7) w w').ne
  refine ⟨2 + ∑ w ∈ s, ∑ w' ∈ s, (riemannianEDist 𝓘(ℝ, E7) w w').toReal, fun x y ↦ ?_⟩
  obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (TauCeti.WithMetric.toWithMetric _ x)))
  obtain ⟨w', hw', hyw⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (TauCeti.WithMetric.toWithMetric _ y)))
  have hxw' : riemannianEDist 𝓘(ℝ, E7) w (TauCeti.WithMetric.toWithMetric _ x) < 1 := hxw
  have hyw' : riemannianEDist 𝓘(ℝ, E7) w' (TauCeti.WithMetric.toWithMetric _ y) < 1 := hyw
  have t1 := riemannianEDist_triangle (I := 𝓘(ℝ, E7)) (x := TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) x)
    (y := w) (z := TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) y)
  have t2 := riemannianEDist_triangle (I := 𝓘(ℝ, E7)) (x := w) (y := w')
    (z := TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) y)
  have hsum : (riemannianEDist 𝓘(ℝ, E7) w w').toReal ≤ ∑ a ∈ s, ∑ b ∈ s, (riemannianEDist 𝓘(ℝ, E7) a b).toReal :=
    le_trans (Finset.single_le_sum (f := fun b ↦ (riemannianEDist 𝓘(ℝ, E7) w b).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) hw')
      (Finset.single_le_sum (f := fun a ↦ ∑ b ∈ s, (riemannianEDist 𝓘(ℝ, E7) a b).toReal)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hw)
  have hww : riemannianEDist 𝓘(ℝ, E7) w w' ≤ ENNReal.ofReal (∑ a ∈ s, ∑ b ∈ s, (riemannianEDist 𝓘(ℝ, E7) a b).toReal) :=
    (ENNReal.ofReal_toReal (hfin w w')).symm.le.trans (ENNReal.ofReal_le_ofReal hsum)
  rw [riemannianEDist_comm (x := TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) x) (y := w)] at t1
  have hS : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (riemannianEDist 𝓘(ℝ, E7) a b).toReal :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have h1 : riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) x)
      (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) y) ≤
      1 + (ENNReal.ofReal (∑ a ∈ s, ∑ b ∈ s, (riemannianEDist 𝓘(ℝ, E7) a b).toReal) + 1) :=
    t1.trans (add_le_add hxw'.le (t2.trans (add_le_add hww hyw'.le)))
  refine h1.trans ?_
  rw [show (2 : ℝ) + _ = 1 + (_ + 1) by ring]
  rw [ENNReal.ofReal_add zero_le_one (add_nonneg hS zero_le_one), ENNReal.ofReal_add hS zero_le_one]
  simp


/-- **Path in `Y` to a level set of `r`.** There is `C_d ≥ 0` such that for every `y` with `r y ≤ ρ` and every `η > 0`
there is a `C¹` path from `y`, on `[0,T]`, `T ≤ 1`, staying in `{r ≤ ρ}`, ending on `{r = ρ}`, of length
`≤ C_d(2 + 2ρ) + η` (`dist_le_of_end`, near-minimal path, first hitting time). -/
theorem dp_hit_path (AH : AtiyahHitchinData) : ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ (y : AH.Y) (ρ : ℝ), AH.r y ≤ ρ →
    ∀ η : ℝ, 0 < η → ∃ (γ : ℝ → AH.Y) (T : ℝ), 0 ≤ T ∧ T ≤ 1 ∧ γ 0 = y ∧
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 γ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, AH.r (γ t) ≤ ρ) ∧ AH.r (γ T) = ρ ∧
      Manifold.pathELength 𝓘₄ γ 0 T ≤ ENNReal.ofReal (Cd * (2 + 2 * ρ) + η) := by
  obtain ⟨y₀, Cd, hCd⟩ := AHEndFacts.dist_le_of_end AH
  have hCd0 : 0 ≤ Cd := by
    have := hCd y₀
    rw [dist_self] at this
    have h1 : 0 < 1 + AH.r y₀ := by linarith [AH.r_nonneg y₀]
    exact nonneg_of_mul_nonneg_left this h1
  refine ⟨Cd, hCd0, fun y ρ hyρ η hη ↦ ?_⟩
  have hρ0 : 0 ≤ ρ := (AH.r_nonneg y).trans hyρ
  by_cases hyeq : AH.r y = ρ
  · refine ⟨fun _ ↦ y, 0, le_rfl, zero_le_one, rfl, contMDiffOn_const, ?_, hyeq, ?_⟩
    · intro t _; exact hyρ
    · simp
  have hylt : AH.r y < ρ := lt_of_le_of_ne hyρ hyeq
  -- a point with `r = ρ`
  have hnc := AHEndFacts.noncompact_of_end AH
  obtain ⟨y₂, hy₂⟩ : ∃ y₂, ρ ≤ AH.r y₂ :=
    ((tendsto_atTop.1 AH.r_tendsto ρ)).exists
  obtain ⟨y₁, -, hy₁⟩ := isPreconnected_univ.intermediate_value (mem_univ y) (mem_univ y₂)
    AH.r_continuous.continuousOn ⟨hyρ, hy₂⟩
  -- distance bound
  have hd1 : edist y y₁ ≤ ENNReal.ofReal (Cd * (2 + 2 * ρ)) := by
    have e1 : edist y y₁ ≤ edist y₀ y + edist y₀ y₁ := by
      rw [edist_comm y₀ y]; exact edist_triangle _ _ _
    have e2 : edist y₀ y = ENNReal.ofReal (dist y₀ y) := edist_dist _ _
    have e3 : edist y₀ y₁ = ENNReal.ofReal (dist y₀ y₁) := edist_dist _ _
    rw [e2, e3, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at e1
    refine e1.trans (ENNReal.ofReal_le_ofReal ?_)
    have a1 := hCd y
    have a2 := hCd y₁
    rw [hy₁] at a2
    nlinarith
  have hlt : Manifold.riemannianEDist 𝓘₄ y y₁ < ENNReal.ofReal (Cd * (2 + 2 * ρ) + η) := by
    rw [← IsRiemannianManifold.out (I := 𝓘₄)]
    refine lt_of_le_of_lt hd1 ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  obtain ⟨γ, hγ0, hγ1, hγs, hγl⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
  have hrγ : ContinuousOn (fun t ↦ AH.r (γ t)) (Icc 0 1) :=
    AH.r_continuous.comp_continuousOn hγs.continuousOn
  set S : Set ℝ := Icc 0 1 ∩ {t | ρ ≤ AH.r (γ t)} with hS
  have hSc : IsClosed S := hrγ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simp [hγ1, hy₁]⟩
  have hSne : S.Nonempty := ⟨1, h1S⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  have hTS : sInf S ∈ S := hSc.csInf_mem hSne hSbdd
  set T := sInf S with hT
  have hT0 : 0 ≤ T := hTS.1.1
  have hT1 : T ≤ 1 := hTS.1.2
  have hbelow : ∀ t, 0 ≤ t → t < T → AH.r (γ t) < ρ := fun t ht0 htT ↦ by
    by_contra h
    push Not at h
    have : T ≤ t := csInf_le hSbdd ⟨⟨ht0, htT.le.trans hT1⟩, h⟩
    linarith
  have hrT : AH.r (γ T) = ρ := by
    refine le_antisymm ?_ hTS.2
    rcases hT0.eq_or_lt with h0 | hpos
    · rw [← h0, hγ0]; exact hyρ
    · have hcw : ContinuousWithinAt (fun t ↦ AH.r (γ t)) (Ico 0 T) T :=
        (hrγ.continuousWithinAt ⟨hT0, hT1⟩).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans hT1⟩
      exact hcw.closure_le (by rw [closure_Ico hpos.ne]; exact right_mem_Icc.2 hpos.le)
        continuousWithinAt_const fun t ht ↦ (hbelow t ht.1 ht.2).le
  refine ⟨γ, T, hT0, hT1, hγ0, hγs.mono (Icc_subset_Icc le_rfl hT1), fun t ht ↦ ?_, hrT, ?_⟩
  · rcases ht.2.eq_or_lt with h | h
    · rw [h]; exact hrT.le
    · exact (hbelow t ht.1 h).le
  · exact (Manifold.pathELength_mono (le_refl 0) hT1).trans hγl.le

end Approx
end EinsteinSmallDiameter
