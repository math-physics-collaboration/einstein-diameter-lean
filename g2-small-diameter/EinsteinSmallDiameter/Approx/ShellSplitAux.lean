import EinsteinSmallDiameter.Approx.ShellParts
import EinsteinSmallDiameter.Approx.CoreCorrectionParts
import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC6
import EinsteinSmallDiameter.Existence.SpacesWeighted
/-!
# Helpers of `ShellSplit.lean`: calculus of `CoreChartSmall` (monotonicity, congruence on the region,
negation, addition of smooth forms) and `C^∞` chart readings of smooth forms.
-/

open scoped ContDiff Manifold ENNReal NNReal
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil AHEndModel

section SSAux
variable {I : ConstructionInput}

theorem ss_contDiff_chartReading {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]
    {k : ℕ} (Φ : E7 → M) (hΦ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ)
    (u : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k) (hu : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ u) :
    ContDiff ℝ ∞ (chartReading Φ u) := by
  have hpull : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ u) :=
    hu.mpullback hΦ
  have hmp : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ u = chartReading Φ u := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have h := hpull.contDiffWithinAt_inChartAt_self z
  rw [hmp] at h
  have : TauCeti.RoughForm.inChartAt (I := 𝓘(ℝ, E7)) (M := E7) (F := ℝ) (k := k)
      (chartReading Φ u) z = chartReading Φ u := by
    funext w; exact model_inChartAt_k (chartReading Φ u) z w
  rw [this] at h
  simp at h
  exact contDiffWithinAt_univ.1 h


/-- Monotonicity of `CoreChartSmall` in the region and in the bound. -/
theorem ccs_mono {K K' : ℝ → ℝ} {lo hi lo' hi' : ℝ} {k : ℕ}
    {om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k} {j : ℕ} {e e' : ℝ}
    (h : CoreChartSmall I K lo hi om j e) (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    (hK : ∀ A, K A * e ≤ K' A * e') : CoreChartSmall I K' lo' hi' om j e' := by
  intro Φ s A hs hΦ hr hA1 hA2 hP
  refine (h Φ s A hs hΦ (fun p hp ↦ ?_) hA1 hA2 hP).trans (ENNReal.ofReal_le_ofReal (hK A))
  obtain ⟨a, b, c⟩ := hr p hp
  exact ⟨hlo.trans a, b.trans hhi, c⟩

/-- Pointwise equal forms on the region have the same smallness. -/
theorem ccs_congr {K : ℝ → ℝ} {lo hi : ℝ} {k : ℕ}
    {om om' : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k} {j : ℕ} {e : ℝ}
    (h : CoreChartSmall I K lo hi om j e)
    (hom : ∀ q : CoreCover I.P I.AH, lo ≤ I.P.gs * I.AH.r q.1.2 → om' q = om q) :
    CoreChartSmall I K lo hi om' j e := by
  intro Φ s A hs hΦ hr hA1 hA2 hP
  rw [holderENormOn_congr_open j 0 (g := fun p ↦ s⁻¹ ^ k • chartReading Φ om p) Metric.isOpen_ball
    (fun p hp ↦ by
      show s⁻¹ ^ k • chartReading Φ om' p = s⁻¹ ^ k • chartReading Φ om p
      congr 1
      unfold chartReading
      rw [hom _ (hr p hp).1])]
  exact h Φ s A hs hΦ hr hA1 hA2 hP

/-- Negation. -/
theorem ccs_neg {K : ℝ → ℝ} {lo hi : ℝ} {k : ℕ}
    {om om' : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k} {j : ℕ} {e : ℝ}
    (h : CoreChartSmall I K lo hi om j e) (hom : ∀ q, om' q = -om q) :
    CoreChartSmall I K lo hi om' j e := by
  intro Φ s A hs hΦ hr hA1 hA2 hP
  have hfun : (fun p ↦ s⁻¹ ^ k • chartReading Φ om' p) = -(fun p ↦ s⁻¹ ^ k • chartReading Φ om p) := by
    funext p
    simp only [Pi.neg_apply]
    have : chartReading Φ om' p = -chartReading Φ om p := by
      unfold chartReading; rw [hom]; ext w; rfl
    rw [this, smul_neg]
  have h0 := h Φ s A hs hΦ hr hA1 hA2 hP
  set f : E7 → Alt k := fun p ↦ s⁻¹ ^ k • chartReading Φ om p with hf
  rw [hfun, ← neg_one_smul ℝ f]
  rw [holderENormOn_smul_of j 0 (Metric.ball 0 1) (-1) f (fun i _ x _ ↦ by
    rw [show (-1 : ℝ) • f = -f from neg_one_smul ℝ f, iteratedFDeriv_neg_apply, neg_one_smul])]
  simpa using h0


/-- Additivity of `CoreChartSmall` for smooth forms. -/
theorem ccs_add {K₁ K₂ K₃ : ℝ → ℝ} {lo hi : ℝ} {k : ℕ}
    {om₁ om₂ om₃ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k} {j : ℕ} {e₁ e₂ e₃ : ℝ}
    (h₁ : CoreChartSmall I K₁ lo hi om₁ j e₁) (h₂ : CoreChartSmall I K₂ lo hi om₂ j e₂)
    (s₁ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om₁) (s₂ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om₂)
    (hom : ∀ q, om₃ q = om₁ q + om₂ q)
    (hK : ∀ A, max (K₁ A * e₁) 0 + max (K₂ A * e₂) 0 ≤ K₃ A * e₃) :
    CoreChartSmall I K₃ lo hi om₃ j e₃ := by
  intro Φ s A hs hΦ hr hA1 hA2 hP
  have a1 := h₁ Φ s A hs hΦ hr hA1 hA2 hP
  have a2 := h₂ Φ s A hs hΦ hr hA1 hA2 hP
  set f₁ : E7 → Alt k := fun p ↦ s⁻¹ ^ k • chartReading Φ om₁ p with hf₁
  set f₂ : E7 → Alt k := fun p ↦ s⁻¹ ^ k • chartReading Φ om₂ p with hf₂
  have hfun : (fun p ↦ s⁻¹ ^ k • chartReading Φ om₃ p) = f₁ + f₂ := by
    funext p
    simp only [hf₁, hf₂, Pi.add_apply]
    rw [← smul_add]
    congr 1
    unfold chartReading
    rw [hom]; ext w; rfl
  have c1 : ContDiff ℝ j f₁ := ((ss_contDiff_chartReading Φ hΦ om₁ s₁).const_smul _).of_le (by exact_mod_cast le_top)
  have c2 : ContDiff ℝ j f₂ := ((ss_contDiff_chartReading Φ hΦ om₂ s₂).const_smul _).of_le (by exact_mod_cast le_top)
  rw [hfun]
  refine (holderENormOn_add_le_of j 0 _ f₁ f₂ (fun i hi x _ ↦ iteratedFDeriv_add_of_contDiff c1 c2 i hi x trivial)).trans ?_
  refine (add_le_add a1 a2).trans ?_
  calc ENNReal.ofReal (K₁ A * e₁) + ENNReal.ofReal (K₂ A * e₂)
      ≤ ENNReal.ofReal (max (K₁ A * e₁) 0) + ENNReal.ofReal (max (K₂ A * e₂) 0) :=
        add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = ENNReal.ofReal (max (K₁ A * e₁) 0 + max (K₂ A * e₂) 0) :=
        (ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)).symm
    _ ≤ ENNReal.ofReal (K₃ A * e₃) := ENNReal.ofReal_le_ofReal (hK A)

end SSAux
end Approx
end EinsteinSmallDiameter
