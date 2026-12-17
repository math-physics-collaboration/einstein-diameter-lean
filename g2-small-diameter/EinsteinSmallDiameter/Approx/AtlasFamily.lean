import EinsteinSmallDiameter.Approx.AtlasFamilyLeaves
import EinsteinSmallDiameter.Approx.ShellBounds

/-!
# Chart-family split of the atlas lemma (the charts lemma, the blow-up models lemma, clauses (A1′)–(A8))

The atlas of a member is assembled from finitely many **parametrised chart families** `Ψ : ℝ⁸ × ℝ⁷ → M` (compact
parameter set) whose charts all satisfy the per-chart clauses of `ScaleAtlas` (`GoodScaleChart`) and the per-chart
clauses of `CoverAtlas3` / `KernelAtlas` (`CoverClause3`, `KernelClause`); choosing for every centre one family chart
centred there gives the atlas (`atlas_of_chartFams`, `AtlasFamilyDefs.lean`). The families are DEFINED in
`AtlasFamilyDefs.lean` (bulk, core end, core compact pieces) and their properties are the lemmas of
`AtlasFamilyLeaves.lean`; `exists_chartFams` is proved from them here. (The index type of
the families may depend on the member, `ι k` finite, instead of a uniform `Fin n`: the number of pieces is not uniform
in `k`, only the constants are.)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- **The chart families of the family `Is`** (from the lemmas of `AtlasFamilyLeaves.lean`). Uniform constants
and, for every member, finitely many chart families covering all centres with the cover and kernel clauses, such that
EVERY subordinate atlas has transitions (A5) and models (A1′)–(A8). -/
theorem exists_chartFams (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ)
    (hB : BulkTail hI Sf) :
    ∃ (c₀ C₀ A₀ A₁ : ℝ) (_ : 0 < c₀) (_ : c₀ < 1) (d : ℕ) (ι : ℕ → Type) (_ : ∀ k, Fintype (ι k))
      (fam : ∀ k, ι k → ChartFam (Sf.datum hI k) c₀ C₀ α₀ d),
      (∀ k (x : (Sf.datum hI k).M), ∃ l, ∃ q ∈ (fam k l).Kp, (fam k l).Ψ (q, 0) = x ∧
        CoverClause3 hI Sf k c₀ A₀ x (fun v ↦ (fam k l).Ψ (q, v)) ∧
        KernelClause hI Sf k c₀ A₁ x (fun v ↦ (fam k l).Ψ (q, v))) ∧
      ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ → (∀ k, Subordinate (fam k) (G.atlas k)) →
        AtlasTransitions G ∧ ∃ K : ℝ → ℝ, Nonempty (ModelAmendments (Sf.datum hI) α₀ Yc.ah κ kbStd K G) := by
  obtain ⟨cB, hcB, hBg⟩ := bulk_good hI hF Sf Yc hY hB
  obtain ⟨cB', hcB', hBc⟩ := bulk_cover_clause hI hF Sf hB
  obtain ⟨cB'', hcB'', hBk⟩ := bulk_kernel_clause hI hF Sf hB
  obtain ⟨cE, hcE, hEg⟩ := coreEnd_good hI hF Sf Yc hY
  obtain ⟨cE', hcE', hEc⟩ := coreEnd_cover_clause hI Sf Yc hY
  obtain ⟨cE'', hcE'', hEk⟩ := coreEnd_kernel_clause hI hF Sf Yc hY hB
  obtain ⟨cC, hcC, hCg⟩ := coreCpt_good hI hF Sf Yc hY
  obtain ⟨cC', hcC', hCc⟩ := coreCpt_cover_clause hI Sf Yc hY
  obtain ⟨cC'', hcC'', hCk⟩ := coreCpt_kernel_clause hI Sf Yc hY
  obtain ⟨cT, hcT, hT⟩ := famAtlas_transitions hI hF Sf Yc hY hB
  obtain ⟨cM, hcM, hM⟩ := famAtlas_models hI hF Sf Yc hY hB κ hκ
  obtain ⟨cPB, hcPB, hPB⟩ := bulk_pieces_cover hI Sf
  obtain ⟨cPE, hcPE, hPE⟩ := coreEnd_pieces_cover hI Sf
  obtain ⟨cPC, hcPC, Cy, hCy⟩ := coreCpt_pieces_cover hI Sf Yc hY
  set c₀ : ℝ := min cB (min cB' (min cB'' (min cE (min cE' (min cE'' (min cC (min cC' (min cC''
    (min cT (min cM (min cPB (min cPE (min cPC (1 / 64)))))))))))))) with hc₀def
  have hpos : 0 < c₀ := by simp only [hc₀def, lt_min_iff]; norm_num; exact ⟨hcB, hcB', hcB'', hcE, hcE', hcE'',
    hcC, hcC', hcC'', hcT, hcM, hcPB, hcPE, hcPC⟩
  have hle : ∀ c ∈ ({cB, cB', cB'', cE, cE', cE'', cC, cC', cC'', cT, cM, cPB, cPE, cPC, 1 / 64} : Set ℝ),
      c₀ ≤ c := by
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hc₀def, min_le_iff]
  have hI' : ∀ {c}, c ∈ ({cB, cB', cB'', cE, cE', cE'', cC, cC', cC'', cT, cM, cPB, cPE, cPC, 1 / 64} : Set ℝ) →
      c₀ ∈ Set.Ioc 0 c := fun hc ↦ ⟨hpos, hle _ hc⟩
  have h64 : c₀ ∈ Set.Ioc (0 : ℝ) (1 / 64) := hI' (by simp)
  obtain ⟨C₀B, hC₀B, hgB⟩ := hBg c₀ (hI' (by simp))
  obtain ⟨C₀E, hC₀E, hgE⟩ := hEg c₀ (hI' (by simp))
  obtain ⟨C₀C, hC₀C, hgC⟩ := hCg c₀ (hI' (by simp)) Cy
  obtain ⟨A₀B, hA₀B, hcvB⟩ := hBc c₀ (hI' (by simp))
  obtain ⟨A₀E, hA₀E, hcvE⟩ := hEc c₀ (hI' (by simp))
  obtain ⟨A₀C, hA₀C, hcvC⟩ := hCc c₀ (hI' (by simp)) Cy
  obtain ⟨A₁B, hkB⟩ := hBk c₀ (hI' (by simp))
  obtain ⟨A₁E, hkE⟩ := hEk c₀ (hI' (by simp))
  have hkC := hCk c₀ (hI' (by simp)) Cy
  have hTc := hT c₀ (hI' (by simp)) Cy
  have hMc := hM c₀ (hI' (by simp)) Cy
  set C₀ : ℝ := max C₀B (max C₀E C₀C) with hC₀def
  set A₀ : ℝ := max A₀B (max A₀E A₀C) with hA₀def
  set A₁ : ℝ := max A₁B (max A₁E 0) with hA₁def
  choose mB Bs hBok hBcov using hPB c₀ (hI' (by simp))
  choose mE Es hEok hEcov using hPE c₀ (hI' (by simp))
  choose mC Cs hCok hCcov using hCy c₀ (hI' (by simp))
  -- the three kinds of families
  let famB : ∀ k, Fin (mB k) → ChartFam (Sf.datum hI k) c₀ C₀ α₀ 8 := fun k j ↦
    { Ψ := fun qv ↦ bulkPsi _ c₀ (Bs k j) qv.1 qv.2
      Kp := bulkKp _ c₀ (Bs k j)
      compact := bulkKp_compact _ c₀ _ (hBok k j)
      smooth := bulkPsi_smooth _ c₀ _ (hBok k j)
      good := fun q hq ↦ GoodScaleChart.mono (by linarith) (le_max_left _ _) (hgB k _ (hBok k j) q hq) }
  let famE : ∀ k, Fin (mE k) → ChartFam (Sf.datum hI k) c₀ C₀ α₀ 8 := fun k j ↦
    { Ψ := fun qv ↦ coreEndPsi _ c₀ (Es k j) qv.1 qv.2
      Kp := coreEndKp _ c₀ (Es k j)
      compact := coreEndKp_compact _ c₀ _ (hEok k j)
      smooth := coreEndPsi_smooth _ c₀ _ (hEok k j)
      good := fun q hq ↦ GoodScaleChart.mono (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
        (hgE k _ (hEok k j) q hq) }
  let famC : ∀ k, Fin (mC k) → ChartFam (Sf.datum hI k) c₀ C₀ α₀ 8 := fun k j ↦
    { Ψ := fun qv ↦ coreCptPsi _ c₀ (Cs k j) qv.1 qv.2
      Kp := coreCptKp _ c₀ (Cs k j)
      compact := coreCptKp_compact _ c₀ Cy _ (hCok k j)
      smooth := coreCptPsi_smooth _ c₀ Cy _ (hCok k j)
      good := fun q hq ↦ GoodScaleChart.mono (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
        (hgC k _ (hCok k j) q hq) }
  let fam : ∀ k, (Fin (mB k) ⊕ Fin (mE k) ⊕ Fin (mC k)) → ChartFam (Sf.datum hI k) c₀ C₀ α₀ 8 := fun k ↦
    Sum.elim (famB k) (Sum.elim (famE k) (famC k))
  have hA0 : 0 < A₀B := hA₀B
  refine ⟨c₀, C₀, A₀, A₁, hpos, by linarith [h64.2], 8, fun k ↦ Fin (mB k) ⊕ Fin (mE k) ⊕ Fin (mC k),
    fun k ↦ inferInstance, fam, ?_, ?_⟩
  · intro k x
    by_cases h1 : 3 * Scales.rc (Is (k + Sf.N₀)).P / 2 ≤ (Sf.datum hI k).r x
    · obtain ⟨j, q, hq, hx⟩ := hBcov k x h1
      refine ⟨Sum.inl j, q, hq, hx, ?_, ?_⟩
      · rw [← hx]
        exact CoverClause3.mono hI Sf k _ _ hA₀B (le_max_left _ _) (hcvB k _ (hBok k j) q hq)
      · rw [← hx]
        exact KernelClause.mono hI Sf k _ _ (le_max_left _ _) (hkB k _ (hBok k j) q hq)
    · push Not at h1
      by_cases h2 : 3 * (Is (k + Sf.N₀)).P.R / 2 ≤ (Sf.datum hI k).r x
      · obtain ⟨j, q, hq, hx, hR⟩ := hEcov k x h2 h1.le
        refine ⟨Sum.inr (Sum.inl j), q, hq, hx, ?_, ?_⟩
        · rw [← hx]
          exact CoverClause3.mono hI Sf k _ _ hA₀E ((le_max_left _ _).trans (le_max_right _ _))
            (hcvE k _ (hEok k j) q hq)
        · rw [← hx]
          exact KernelClause.mono hI Sf k _ _ ((le_max_left _ _).trans (le_max_right _ _))
            (hkE k _ (hEok k j) q hq hR)
      · push Not at h2
        obtain ⟨j, q, hq, hx⟩ := hCcov k x h2.le
        refine ⟨Sum.inr (Sum.inr j), q, hq, hx, ?_, ?_⟩
        · rw [← hx]
          exact CoverClause3.mono hI Sf k _ _ hA₀C ((le_max_right _ _).trans (le_max_right _ _))
            (hcvC k _ (hCok k j) q hq)
        · rw [← hx]
          refine KernelClause.mono hI Sf k _ _ ((le_max_right _ _).trans (le_max_right _ _))
            (hkC k _ (hCok k j) q hq ?_)
          show (Sf.datum hI k).r (coreCptPsi _ c₀ (Cs k j) q 0) ≤ _
          rw [show coreCptPsi _ c₀ (Cs k j) q 0 = x from hx]
          exact h2.le
  · intro G hG hS
    have hfam : ∀ k x, IsFamChart hI Sf k c₀ Cy ((G.atlas k).chart x) := by
      intro k x
      obtain ⟨l, q, hq, hl⟩ := hS k x
      rcases l with j | j | j
      · exact Or.inl ⟨Bs k j, hBok k j, q, hq, hl⟩
      · exact Or.inr (Or.inl ⟨Es k j, hEok k j, q, hq, hl⟩)
      · exact Or.inr (Or.inr ⟨Cs k j, hCok k j, q, hq, hl⟩)
    exact ⟨hTc G hG hfam, hMc G hG hfam⟩

/-- **The atlas lemma with `CoverAtlas3`** (from `exists_chartFams` and `atlas_of_chartFams`; replaces
`AtlasModelsSplit.fam_atlas_models2'` / `AtlasParts.fam_atlas_models2` at the top). -/
theorem exists_famAtlas_models3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ)
    (hB : BulkTail hI Sf) :
    ∃ (G : HGeometry (Sf.datum hI) α₀) (kb : Fin 7 → Alt 3) (K : ℝ → ℝ),
      AtlasTransitions G ∧ (∀ i, ParamAtlas (G.atlas i)) ∧ CoverAtlas3 hI Sf G ∧ KernelAtlas hI Sf G ∧
        Nonempty (ModelAmendments (Sf.datum hI) α₀ Yc.ah κ kb K G) := by
  obtain ⟨c₀, C₀, A₀, A₁, hc0, hc1, d, ι, hι, fam, hcov, hcomp⟩ := exists_chartFams hI hF Yc hY Sf κ hκ hB
  have hA : ∀ k, ∃ A : ScaleAtlas (Sf.datum hI k) c₀ C₀ α₀, ParamAtlas A ∧ Subordinate (fam k) A ∧
      ∀ x, CoverClause3 hI Sf k c₀ A₀ x (A.chart x) ∧ KernelClause hI Sf k c₀ A₁ x (A.chart x) :=
    fun k ↦ atlas_of_chartFams (fam k)
      (fun x Ψx ↦ CoverClause3 hI Sf k c₀ A₀ x Ψx ∧ KernelClause hI Sf k c₀ A₁ x Ψx)
      (fun x ↦ by
        obtain ⟨l, q, hq, h0, h1, h2⟩ := hcov k x
        exact ⟨l, q, hq, h0, h1, h2⟩)
  choose A hP hS hQ using hA
  let G : HGeometry (Sf.datum hI) α₀ := ⟨c₀, C₀, hc0, hc1, A⟩
  obtain ⟨hT, K, hM⟩ := hcomp G rfl hS
  exact ⟨G, kbStd, K, hT, hP, ⟨A₀, fun k x ↦ (hQ k x).1⟩, ⟨A₁, fun k x ↦ (hQ k x).2⟩, hM⟩

end Approx
end EinsteinSmallDiameter
