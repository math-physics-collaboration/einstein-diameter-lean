import EinsteinSmallDiameter.Existence.BlowupHyps

/-!
# Selection of a model class along a subsequence

`select_abstract` is the diagonal argument behind the threshold form of the models assumption;
`select_models` applies it to `L2Hyps.models`: along a subsequence of any sequence of points with
indices `→ ∞`, the points have either flat models with explicit charts and uniform parameter bounds
(`FlatSeq`, sizes `→ ∞`, errors `→ 0`) or good core models with `κ ≥ t > 0` (`CoreSeq`). All proved.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

/-- `1/(j+1) ∈ (0,1]`. -/
theorem one_div_succ_mem_Ioc (j : ℕ) : 1 / ((j : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := by
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

/-- **Diagonal selection.** If for every threshold `t ∈ (0,1]` and every `n` one of
`Pc t n`, `Pf t n`, `Pq t n` holds, then along a subsequence `φ` either `Pc t` holds for a fixed `t`,
or `Pf t` for a fixed `t`, or `Pq (1/(n+1))` holds at the `n`-th term. -/
theorem select_abstract {Pc Pf Pq : ℝ → ℕ → Prop}
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ n, Pc t n ∨ Pf t n ∨ Pq t n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ((∃ t ∈ Ioc (0 : ℝ) 1, ∀ n, Pc t (φ n)) ∨
      (∃ t ∈ Ioc (0 : ℝ) 1, ∀ n, Pf t (φ n)) ∨ (∀ n : ℕ, Pq (1 / ((n : ℝ) + 1)) (φ n))) := by
  by_cases hc : ∃ j : ℕ, ∃ᶠ n in atTop, Pc (1 / ((j : ℝ) + 1)) n
  · obtain ⟨j, hj⟩ := hc
    obtain ⟨φ, hφ, h'⟩ := Filter.extraction_of_frequently_atTop hj
    exact ⟨φ, hφ, Or.inl ⟨_, one_div_succ_mem_Ioc j, h'⟩⟩
  by_cases hf : ∃ j : ℕ, ∃ᶠ n in atTop, Pf (1 / ((j : ℝ) + 1)) n
  · obtain ⟨j, hj⟩ := hf
    obtain ⟨φ, hφ, h'⟩ := Filter.extraction_of_frequently_atTop hj
    exact ⟨φ, hφ, Or.inr (Or.inl ⟨_, one_div_succ_mem_Ioc j, h'⟩)⟩
  simp only [not_exists, Filter.not_frequently] at hc hf
  have hq : ∀ j : ℕ, ∀ᶠ n in atTop, Pq (1 / ((j : ℝ) + 1)) n := fun j =>
    ((hc j).and (hf j)).mono fun n hn =>
      ((h _ (one_div_succ_mem_Ioc j) n).resolve_left hn.1).resolve_left hn.2
  obtain ⟨φ, hφ, h'⟩ := Filter.extraction_forall_of_eventually hq
  exact ⟨φ, hφ, Or.inr (Or.inr h')⟩

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Model selection.** For indices `i n → ∞` and points `x n`, along a
subsequence `φ` there is a flat blow-up sequence (`FlatSeq`, either good flat models at a fixed
threshold, split once more into all capped / all uncapped, or coarse models at thresholds
`1/(n+1) → 0`) or a core blow-up sequence (`CoreSeq`, `κ ≥ t`). -/
theorem select_models (H : L2Hyps D α δ) (i : ℕ → ℕ) (hi : Tendsto i atTop atTop)
    (x : ∀ n, (D (i n)).M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Nonempty (FlatSeq H (i ∘ φ) (fun n => x (φ n))) ∨
      Nonempty (CoreSeq H (i ∘ φ) (fun n => x (φ n)))) := by
  obtain ⟨φ, hφ, hsel⟩ := select_abstract (Pc := fun t n =>
      GoodCore (D (i n)) α H.Yc.ah (H.G.atlas (i n)) H.models.chartY H.models.r₂ H.models.CA t
        (x n) (H.models.R (i n)) (H.models.ε (i n)))
    (Pf := fun t n => FlatAt (D (i n)) α (H.κ (i n)) H.K (H.G.atlas (i n)) H.models.grp
      H.models.r₂ H.models.CA (H.models.Nc t) (H.models.Dc t) (H.models.Cu t) (fun _ => True) (x n)
      (H.models.R (i n)) (H.models.ε (i n)))
    (Pq := fun t n => FlatAt (D (i n)) α (H.κ (i n)) H.K (H.G.atlas (i n)) H.models.grp
      H.models.r₂ H.models.CA H.models.Ncoarse 0 H.models.Cucoarse (fun m => m.cap = none) (x n)
      (min (H.models.R (i n)) (H.models.S t)) (H.models.ε (i n) + H.models.η t))
    (fun t ht n => H.models.model t ht (i n) (x n))
  have hiφ : Tendsto (i ∘ φ) atTop atTop := hi.comp hφ.tendsto_atTop
  have hRφ : Tendsto (fun n => H.models.R ((i ∘ φ) n)) atTop atTop := H.models.hR.comp hiφ
  have hεφ : Tendsto (fun n => H.models.ε ((i ∘ φ) n)) atTop (𝓝 0) := H.models.hε.comp hiφ
  rcases hsel with ⟨t, ht, hc⟩ | ⟨t, ht, hf⟩ | hq
  · -- core
    choose m Ψ y₀ hκ hY hch hat using hc
    exact ⟨φ, hφ, Or.inr ⟨⟨t, ht, m, Ψ, y₀, hκ, hY, hch, hat⟩⟩⟩
  · -- good flat at a fixed threshold: split capped / uncapped
    choose m Ψ _hT hch hcc hat hg using hf
    by_cases hcap : ∃ᶠ n in atTop, (m n).cap.isSome
    · obtain ⟨ψ, hψ, hψc⟩ := Filter.extraction_of_frequently_atTop hcap
      refine ⟨φ ∘ ψ, hφ.comp hψ, Or.inl ⟨⟨fun n => m (ψ n), fun n => Ψ (ψ n),
        fun n => H.models.R (i (φ (ψ n))), fun n => H.models.ε (i (φ (ψ n))),
        hRφ.comp hψ.tendsto_atTop, hεφ.comp hψ.tendsto_atTop, H.models.Nc t, H.models.Dc t,
        H.models.Cu t, fun n => hch (ψ n), fun n => hcc (ψ n), fun n => hat (ψ n),
        fun n => hg (ψ n), Or.inl hψc⟩⟩⟩
    · simp only [Filter.not_frequently, Option.not_isSome_iff_eq_none] at hcap
      obtain ⟨ψ, hψ, hψc⟩ := Filter.extraction_of_eventually_atTop hcap
      refine ⟨φ ∘ ψ, hφ.comp hψ, Or.inl ⟨⟨fun n => m (ψ n), fun n => Ψ (ψ n),
        fun n => H.models.R (i (φ (ψ n))), fun n => H.models.ε (i (φ (ψ n))),
        hRφ.comp hψ.tendsto_atTop, hεφ.comp hψ.tendsto_atTop, H.models.Nc t, H.models.Dc t,
        H.models.Cu t, fun n => hch (ψ n), fun n => hcc (ψ n), fun n => hat (ψ n),
        fun n => hg (ψ n), Or.inr hψc⟩⟩⟩
  · -- coarse at thresholds `1/(n+1)`
    choose m Ψ hnone hch hcc hat hg using hq
    have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => (one_div_succ_mem_Ioc n).1⟩
    have hS : Tendsto (fun n : ℕ => H.models.S (1 / ((n : ℝ) + 1))) atTop atTop :=
      H.models.hS.comp ht0
    have hη : Tendsto (fun n : ℕ => H.models.η (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
      H.models.hη.comp ht0
    refine ⟨φ, hφ, Or.inl ⟨⟨m, Ψ, fun n => min (H.models.R (i (φ n))) (H.models.S (1 / ((n : ℝ) + 1))),
      fun n => H.models.ε (i (φ n)) + H.models.η (1 / ((n : ℝ) + 1)),
      tendsto_atTop.2 fun b => ((tendsto_atTop.1 hRφ b).and (tendsto_atTop.1 hS b)).mono
        fun n h => le_min h.1 h.2,
      by simpa using hεφ.add hη, H.models.Ncoarse, 0, H.models.Cucoarse, hch, hcc, hat, hg,
      Or.inr hnone⟩⟩⟩

end Existence
end EinsteinSmallDiameter
