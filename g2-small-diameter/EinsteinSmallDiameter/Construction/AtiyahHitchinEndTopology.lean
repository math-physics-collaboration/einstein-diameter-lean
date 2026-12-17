import EinsteinSmallDiameter.Construction.AtiyahHitchin
import EinsteinSmallDiameter.Construction.Params
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAux

/-!
# Two topological consequences of the end clause AH4

These were fields of `ConstructionInput` (`core_sublevel`,
`overlap_nonempty`); with AH4 in the package they are consequences, for parameters with `g_s R₁ < R`.
-/

namespace EinsteinSmallDiameter.Construction.AHEndFacts

open EinsteinSmallDiameter.Construction AHEndModel AHEndAux

variable (AH : AtiyahHitchinData)

/-- For `g_s R₁ < r₁` the sublevel set `{g_s r < r₁}` of `Y` is preconnected.
Proof: a separation `A ⊔ B` of it; the shell `{R₁ < r < r₁/g_s}` is the image of the connected annulus
`{R₁ < |z|² < r₁/g_s}` under `endMap` (`endMap_surj`, `r_endMap`, `endMap_smooth` gives continuity), so it lies in
`A`, say; then `B ⊂ {r ≤ R₁}`, and `B` is closed in `Y` (its limit points have `r ≤ R₁ < r₁/g_s`) and open: `B`
is clopen and nonempty, contradicting `ConnectedSpace Y`. (Only `c > g_s R₁` is covered; for smaller `c` the
set `{g_s r < c}` need not be connected as far as the package says.) -/
theorem core_sublevel_of_end (P : Params) (h : P.gs * AH.R₁ < P.r1) :
    IsPreconnected {y : AH.Y | P.gs * AH.r y < P.r1} := by
  have hgs := P.gs_pos
  set c := P.r1 / P.gs with hc
  have hcR : AH.R₁ < c := by
    rw [hc, lt_div_iff₀ hgs]; linarith
  set S : Set AH.Y := {y | P.gs * AH.r y < P.r1} with hS
  have hSo : IsOpen S := isOpen_lt (continuous_const.mul AH.r_continuous) continuous_const
  have hSiff : ∀ y, y ∈ S ↔ AH.r y < c := fun y => by
    simp only [hS, Set.mem_setOf_eq, hc, lt_div_iff₀ hgs]; rw [mul_comm]
  -- the shell
  set T : Set AH.Y := {y | AH.R₁ < AH.r y ∧ AH.r y < c} with hT
  have hTS : T ⊆ S := fun y hy => (hSiff y).2 hy.2
  have hTconn : IsPreconnected T := by
    have hA := annulus_connected AH.R₁ c hcR (by linarith [AH.two_lt_R₁])
    have himg : T = AH.endMap '' {z : C2 | AH.R₁ < sqNorm z ∧ sqNorm z < c} := by
      ext y
      constructor
      · intro hy
        obtain ⟨z, hz, rfl⟩ := AH.endMap_surj y hy.1
        refine ⟨z, ⟨hz, ?_⟩, rfl⟩
        have := hy.2; rwa [AH.r_endMap z hz] at this
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        rw [hT, Set.mem_setOf_eq, AH.r_endMap z hz1]; exact ⟨hz1, hz2⟩
    rw [himg]
    refine (hA.image _ ?_).isPreconnected
    exact AH.endMap_smooth.continuousOn.mono (fun z hz => hz.1)
  rw [isPreconnected_iff_subset_of_disjoint]
  have key : ∀ u v : Set AH.Y, IsOpen u → IsOpen v → S ⊆ u ∪ v → S ∩ (u ∩ v) = ∅ → T ⊆ u → S ⊆ u := by
    intro u v hu hv hSuv hdis hTu
    set B : Set AH.Y := S \ u with hB
    have hB1 : B = {y | AH.r y ≤ AH.R₁} \ u := by
      ext y
      simp only [hB, Set.mem_diff, hSiff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hc; push Not at hc
        exact h2 (hTu ⟨hc, h1⟩)
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, h2⟩
    have hB2 : B = S ∩ v := by
      ext y
      simp only [hB, Set.mem_diff, Set.mem_inter_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (hSuv h1).resolve_left h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun h3 => ?_⟩
        have : y ∈ S ∩ (u ∩ v) := ⟨h1, h3, h2⟩
        rw [hdis] at this; exact this
    have hclosed : IsClosed B := by
      rw [hB1, Set.diff_eq]
      exact (isClosed_le AH.r_continuous continuous_const).inter hu.isClosed_compl
    have hopen : IsOpen B := by rw [hB2]; exact hSo.inter hv
    have hcl : IsClopen B := ⟨hclosed, hopen⟩
    have hne : B ≠ Set.univ := by
      intro hU
      obtain ⟨z, hz⟩ : ∃ z : C2, sqNorm z = AH.R₁ + 1 := by
        refine ⟨(((Real.sqrt (AH.R₁ + 1) : ℝ) : ℂ), 0), ?_⟩
        rw [sqNorm_ofReal, Real.sq_sqrt (by linarith [AH.two_lt_R₁])]
      have hz' : AH.R₁ < sqNorm z := by rw [hz]; linarith
      have hmem : AH.endMap z ∈ B := by rw [hU]; trivial
      rw [hB1] at hmem
      have := hmem.1
      simp only [Set.mem_setOf_eq] at this
      rw [AH.r_endMap z hz', hz] at this
      linarith
    rcases isClopen_iff.1 hcl with h0 | h1
    · intro y hy
      by_contra hyu
      have : y ∈ B := ⟨hy, hyu⟩
      rw [h0] at this; exact this
    · exact absurd h1 hne
  intro u v hu hv hSuv hdis
  have hTuv : T ⊆ u ∪ v := hTS.trans hSuv
  have hdisT : T ∩ (u ∩ v) = ∅ := Set.eq_empty_of_subset_empty (hdis ▸ Set.inter_subset_inter_left _ hTS)
  rcases (isPreconnected_iff_subset_of_disjoint.1 hTconn) u v hu hv hTuv hdisT with h | h
  · exact Or.inl (key u v hu hv hSuv hdis h)
  · refine Or.inr (key v u hv hu (by rwa [Set.union_comm]) (by rwa [Set.inter_comm v u]) h)

/-- For `g_s R₁ < R` there is a point with `R < g_s r < r₁`: `y = endMap(√τ, 0)` with
`g_s τ = (R + r₁)/2` (`r_endMap`; `τ > R₁` since `g_s R₁ < R`). -/
theorem overlap_nonempty_of_end (P : Params) (h : P.gs * AH.R₁ < P.R) :
    ∃ y : AH.Y, P.R < P.gs * AH.r y ∧ P.gs * AH.r y < P.r1 := by
  have hgs := P.gs_pos
  set τ := (P.R + P.r1) / (2 * P.gs) with hτ
  have hτ1 : P.gs * τ = (P.R + P.r1) / 2 := by rw [hτ]; field_simp
  have hRτ : AH.R₁ < τ := by
    by_contra hc; push Not at hc
    nlinarith [P.R_lt_r1]
  have hτ0 : 0 ≤ τ := by linarith [AH.two_lt_R₁]
  have hz : sqNorm ((Real.sqrt τ : ℂ), (0 : ℂ)) = τ := by
    rw [sqNorm_ofReal, Real.sq_sqrt hτ0]
  refine ⟨AH.endMap ((Real.sqrt τ : ℂ), (0 : ℂ)), ?_⟩
  rw [AH.r_endMap _ (by rw [hz]; exact hRτ), hz, hτ1]
  constructor <;> linarith [P.R_lt_r1]

end EinsteinSmallDiameter.Construction.AHEndFacts
