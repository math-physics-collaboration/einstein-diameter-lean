import EinsteinSmallDiameter.Existence.HolderBall

open scoped ContDiff Manifold Topology ENNReal NNReal
open Metric Set

/-!
# Helpers for `ShellBoundsLeavesLoc.lean`, part 2: Hölder norms on balls

Congruence of `holderENormOn` on open sets, and the limit `r → 1` of balls of radius `sbloRad n = 1 - 1/(n+2)`:
`sblo_holder_ball_limit` (a bound `‖f‖_{B_r} ≤ r⁻ʲ M` for all `r < 1` gives `‖f‖_{B_1} ≤ M`).
-/


namespace EinsteinSmallDiameter
namespace Approx
open Existence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `iteratedFDeriv` on an open set only depends on the values there. -/
theorem sblo_iteratedFDeriv_congr {S : Set E7} (hS : IsOpen S) {f g : E7 → F} (h : EqOn f g S) (n : ℕ)
    {x : E7} (hx : x ∈ S) : iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  rw [← iteratedFDerivWithin_of_isOpen n hS hx, ← iteratedFDerivWithin_of_isOpen n hS hx]
  exact iteratedFDerivWithin_congr h hx n

theorem sblo_holder_congr {S : Set E7} (hS : IsOpen S) {f g : E7 → F} (h : EqOn f g S) (k : ℕ) :
    holderENormOn k 0 S f = holderENormOn k 0 S g := by
  unfold holderENormOn
  have e : ∀ n, ∀ x ∈ S, iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x :=
    fun n x hx => sblo_iteratedFDeriv_congr hS h n hx
  congr 1
  · refine Finset.sum_congr rfl fun n _ => ?_
    exact iSup_congr fun x => iSup_congr fun hx => by rw [e n x hx]
  · have : S.domRestrict (iteratedFDeriv ℝ k f) = S.domRestrict (iteratedFDeriv ℝ k g) := by
      funext x; exact e k x x.2
    rw [this]

/-- the radii `1 - 1/(n+2)` -/
noncomputable def sbloRad (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

theorem sbloRad_pos (n : ℕ) : 0 < sbloRad n := by
  unfold sbloRad
  have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  linarith

theorem sbloRad_lt_one (n : ℕ) : sbloRad n < 1 := by
  unfold sbloRad
  have : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

theorem sbloRad_mono : Monotone sbloRad := by
  intro m n h
  unfold sbloRad
  have : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  linarith

theorem sbloRad_tendsto : Filter.Tendsto sbloRad Filter.atTop (nhds 1) := by
  unfold sbloRad
  have h : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp]; push_cast; ring_nf
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h

theorem sblo_ball_union {p : E7} (hp : p ∈ ball (0 : E7) 1) : ∃ n, p ∈ ball (0 : E7) (sbloRad n) := by
  rw [mem_ball_zero_iff] at hp
  obtain ⟨n, hn⟩ := (sbloRad_tendsto.eventually (lt_mem_nhds hp)).exists
  exact ⟨n, by rwa [mem_ball_zero_iff]⟩

theorem sbloBall_mono {m n : ℕ} (h : m ≤ n) : ball (0 : E7) (sbloRad m) ⊆ ball 0 (sbloRad n) :=
  ball_subset_ball (sbloRad_mono h)

theorem sblo_holder_union_le (f : E7 → F) (j : ℕ) :
    holderENormOn j 0 (ball 0 1) f ≤ ⨆ n : ℕ, holderENormOn j 0 (ball 0 (sbloRad n)) f := by
  set a : ℕ → ℕ → ℝ≥0∞ := fun i n => ⨆ x ∈ ball (0 : E7) (sbloRad n), ‖iteratedFDeriv ℝ i f x‖ₑ with ha
  set b : ℕ → ℝ≥0∞ := fun n => eHolderNorm 0 ((ball (0 : E7) (sbloRad n)).domRestrict (iteratedFDeriv ℝ j f)) with hb
  have ham : ∀ i, Monotone (a i) := fun i m n h => biSup_mono (sbloBall_mono h)
  have hbm : Monotone b := fun m n h => by
    refine holder_domRestrict_le fun x hx y hy => ?_
    exact edist_le_holder_domRestrict _ (sbloBall_mono h hx) (sbloBall_mono h hy)
  have hH : ∀ n, holderENormOn j 0 (ball 0 (sbloRad n)) f = ∑ i ∈ Finset.range (j + 1), a i n + b n :=
    fun n => rfl
  simp_rw [hH]
  have hsm : Monotone (fun n => ∑ i ∈ Finset.range (j + 1), a i n) := fun m n h =>
    Finset.sum_le_sum fun i _ => ham i h
  rw [← ENNReal.iSup_add_iSup_of_monotone hsm hbm, ← ENNReal.finsetSum_iSup_of_monotone ham]
  · unfold holderENormOn
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
    · refine iSup₂_le fun x hx => ?_
      obtain ⟨n, hn⟩ := sblo_ball_union hx
      exact le_iSup_of_le n (le_biSup (fun q => ‖iteratedFDeriv ℝ i f q‖ₑ) hn)
    · refine holder_domRestrict_le fun x hx y hy => ?_
      obtain ⟨n, hn⟩ := sblo_ball_union hx
      obtain ⟨m, hm⟩ := sblo_ball_union hy
      have h1 := edist_le_holder_domRestrict (α := 0) (iteratedFDeriv ℝ j f)
        (sbloBall_mono (le_max_left n m) hn) (sbloBall_mono (le_max_right n m) hm)
      refine h1.trans ?_
      simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
      exact le_iSup_of_le (max n m) le_rfl

theorem sblo_holder_ball_limit (f : E7 → F) (j : ℕ) (M : ℝ≥0∞)
    (h : ∀ n : ℕ, holderENormOn j 0 (ball 0 (sbloRad n)) f ≤ ENNReal.ofReal ((sbloRad n)⁻¹ ^ j) * M) :
    holderENormOn j 0 (ball 0 1) f ≤ M := by
  refine (sblo_holder_union_le f j).trans (iSup_le fun n => ?_)
  have hlim : Filter.Tendsto (fun m : ℕ => ENNReal.ofReal ((sbloRad m)⁻¹ ^ j) * M) Filter.atTop (nhds M) := by
    have h1 : Filter.Tendsto (fun m : ℕ => (sbloRad m)⁻¹ ^ j) Filter.atTop (nhds 1) := by
      simpa using (sbloRad_tendsto.inv₀ one_ne_zero).pow j
    have h2 := ENNReal.tendsto_ofReal h1
    have h3 := ENNReal.Tendsto.mul_const (b := M) h2 (Or.inl (by simp))
    simpa using h3
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  exact (holderENormOn_mono j 0 (sbloBall_mono hm) f).trans (h m)

end Approx
end EinsteinSmallDiameter
