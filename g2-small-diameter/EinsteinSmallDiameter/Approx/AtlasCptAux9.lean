import EinsteinSmallDiameter.Approx.AtlasFamilyDefs

/-!
# Core compact pieces: the scale intervals

`acpt_scales`: finitely many intervals `[s₁, s₂]`, `s₁ < s₂ ≤ min(2 s₁, 2R)`, covering `[g, 3R/2]` when `2g < R`
(geometric ratio `4/3`).
-/

namespace EinsteinSmallDiameter
namespace Approx

theorem acpt_scales_cover {g : ℝ} : ∀ n : ℕ, ∀ s : ℝ, g ≤ s → s ≤ g * (4 / 3) ^ n → 0 < n →
    ∃ j : ℕ, j < n ∧ s ∈ Set.Icc (g * (4 / 3) ^ j) (g * (4 / 3) ^ (j + 1)) := by
  intro n
  induction n with
  | zero => intro s _ _ h; omega
  | succ n ih =>
    intro s hs1 hs2 _
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, by omega, by simpa using ⟨hs1, by simpa using hs2⟩⟩
    · by_cases hsn : s ≤ g * (4 / 3) ^ n
      · obtain ⟨j, hj, hjs⟩ := ih s hs1 hsn (by omega)
        exact ⟨j, by omega, hjs⟩
      · exact ⟨n, by omega, (not_le.1 hsn).le, hs2⟩

theorem acpt_scales {g R : ℝ} (hg : 0 < g) (hR : 2 * g < R) :
    ∃ m : ℕ, ∃ s₁ s₂ : Fin m → ℝ, (∀ j, 0 < s₁ j ∧ s₁ j < s₂ j ∧ s₂ j ≤ 2 * s₁ j ∧ s₂ j ≤ 2 * R) ∧
      ∀ s ∈ Set.Icc g (3 * R / 2), ∃ j, s ∈ Set.Icc (s₁ j) (s₂ j) := by
  classical
  have hex : ∃ n : ℕ, (3 * R / 2) / g < (4 / 3 : ℝ) ^ n := pow_unbounded_of_one_lt _ (by norm_num)
  set J := Nat.find hex with hJ
  have hJs : (3 * R / 2) / g < (4 / 3 : ℝ) ^ J := Nat.find_spec hex
  have hJpos : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h] at hJs
      simp only [pow_zero] at hJs
      rw [div_lt_one hg] at hJs
      linarith
    · exact h
  have hmin : ∀ n < J, ¬ (3 * R / 2) / g < (4 / 3 : ℝ) ^ n := fun n hn => Nat.find_min hex hn
  refine ⟨J, fun j => g * (4 / 3) ^ (j : ℕ), fun j => g * (4 / 3) ^ ((j : ℕ) + 1), fun j => ?_, fun s hs => ?_⟩
  · have hpos : 0 < g * (4 / 3 : ℝ) ^ (j : ℕ) := by positivity
    refine ⟨hpos, ?_, ?_, ?_⟩
    · have : (4 / 3 : ℝ) ^ (j : ℕ) < (4 / 3) ^ ((j : ℕ) + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      exact mul_lt_mul_of_pos_left this hg
    · show g * (4 / 3 : ℝ) ^ ((j : ℕ) + 1) ≤ 2 * (g * (4 / 3) ^ (j : ℕ))
      rw [pow_succ]; nlinarith [hpos]
    · have hj : (j : ℕ) < J := j.2
      have h1 := hmin (j : ℕ) hj
      rw [not_lt, le_div_iff₀ hg] at h1
      show g * (4 / 3 : ℝ) ^ ((j : ℕ) + 1) ≤ 2 * R
      rw [pow_succ]
      nlinarith [hpos]
  · obtain ⟨j, hj, hjs⟩ := acpt_scales_cover J s hs.1 (by
      have := hJs.le
      rw [div_le_iff₀ hg] at this
      nlinarith [hs.2]) hJpos
    exact ⟨⟨j, hj⟩, hjs⟩

end Approx
end EinsteinSmallDiameter
