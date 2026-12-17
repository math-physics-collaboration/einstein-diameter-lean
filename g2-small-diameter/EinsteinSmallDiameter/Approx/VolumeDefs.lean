import EinsteinSmallDiameter.Approx.KernelPartsAux

/-!
# Volume quantities of the volume lemma

The definitions `volRef`, `rvol`, `VolLowerSpec`, `VolCoreSpec`,
`VolBulkSpec` are defined here, so that the volume files `Volume*.lean` can sit below `ReducedSplit.lean`. Also the strict core
specification `VolCoreSpec'` (the core cover only reaches `r < r₁ = L_T/4`) and `volCore_of_strict` (lemma).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

/-- The reference volume `g_sL_T²L_b⁴` (circle `2πg_s` over a base of volume `≍ L_T²L₂²L₃²`). -/
noncomputable def volRef (D : G2Datum) : ℝ := D.gs * D.LT ^ 2 * D.Lb ^ 4

/-- The Riemannian volume of the datum (not normalised). -/
noncomputable def rvol (D : G2Datum) : Set (TauCeti.WithMetric (Assembly.formMetric D)) → ℝ≥0∞ :=
  TauCeti.riemannianVolume 𝓘(ℝ, E7) (TauCeti.WithMetric (Assembly.formMetric D))

/-- Lower bound of the total volume. -/
def VolLowerSpec (hI : FamilyScales Is) (Sf : SolFamily Is) : Prop :=
  ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ k, k₀ ≤ k →
    ENNReal.ofReal (c * volRef (Sf.datum hI k)) ≤ rvol (Sf.datum hI k) Set.univ

/-- Volume of the core tubes. -/
def VolCoreSpec (hI : FamilyScales Is) (Sf : SolFamily Is) : Prop :=
  ∃ (C : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ t : ℝ, (Sf.datum hI k).gs ≤ t → t ≤ (Sf.datum hI k).LT / 4 →
    rvol (Sf.datum hI k) {z | (Sf.datum hI k).r z.ofWithMetric ≤ t} ≤
      ENNReal.ofReal (C * (Sf.datum hI k).gs * t ^ 3 * (Sf.datum hI k).LT * (Sf.datum hI k).Lb ^ 2)

/-- Volume of the bulk part below a threshold. -/
def VolBulkSpec (hI : FamilyScales Is) (Sf : SolFamily Is) : Prop :=
  ∃ (C : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ t : ℝ, (Sf.datum hI k).LT / 4 ≤ t → t ≤ (Sf.datum hI k).Lb →
    rvol (Sf.datum hI k) {z | (Sf.datum hI k).LT / 4 ≤ (Sf.datum hI k).r z.ofWithMetric ∧
        (Sf.datum hI k).r z.ofWithMetric ≤ t} ≤
      ENNReal.ofReal (C * (t / (Sf.datum hI k).Lb) ^ 2 * volRef (Sf.datum hI k))

/-- Volume of the open core tubes `{r < t}`, `g_s ≤ t ≤ L_T/4` (what the core cover sees: `coreMap_onto` needs
`r < r₁ = L_T/4`). -/
def VolCoreSpec' (hI : FamilyScales Is) (Sf : SolFamily Is) : Prop :=
  ∃ (C : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ t : ℝ, (Sf.datum hI k).gs ≤ t → t ≤ (Sf.datum hI k).LT / 4 →
    rvol (Sf.datum hI k) {z | (Sf.datum hI k).r z.ofWithMetric < t} ≤
      ENNReal.ofReal (C * (Sf.datum hI k).gs * t ^ 3 * (Sf.datum hI k).LT * (Sf.datum hI k).Lb ^ 2)

/-- The closed tubes from the open ones and the bulk bound at `t = L_T/4`.
Proof plan: take `C = 8C' + 4C_b` (`C', C_b ≥ 0` w.l.o.g.: replace by `max · 0`), `k₀ = max`. For `t < L_T/4`:
`{r ≤ t} ⊆ {r < min(2t, L_T/4)}` and `min(2t, L_T/4) ≥ t ≥ g_s`, bound `C'g_s(2t)³L_TL_b² = 8C'g_st³L_TL_b²`
(`measure_mono`, `ENNReal.ofReal_le_ofReal`). For `t = L_T/4`: `{r ≤ t} ⊆ {r < t} ∪ {L_T/4 ≤ r ≤ L_T/4}`
(`measure_union_le`), the second by `VolBulkSpec` at `t = L_T/4 ≤ L_b` (`G2Datum.LT_lt`):
`C_b(L_T/(4L_b))²g_sL_T²L_b⁴ = 4C_b·g_s(L_T/4)³L_TL_b²` (`ring`; `L_b > 0`). Positivity of `g_s, L_T, L_b` from the
datum (`gs_pos`, `gs_lt`, `LT_lt`). -/
theorem volCore_of_strict (hI : FamilyScales Is) (Sf : SolFamily Is) (h' : VolCoreSpec' hI Sf)
    (hb : VolBulkSpec hI Sf) : VolCoreSpec hI Sf := by
  obtain ⟨C₁, k₁, h1⟩ := h'
  obtain ⟨C₂, k₂, h2⟩ := hb
  refine ⟨8 * max C₁ 0 + 4 * max C₂ 0, max k₁ k₂, fun k hk t hgt htT => ?_⟩
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans hk
  set D := Sf.datum hI k with hD
  have hgs := D.gs_pos
  have hLb : 0 < D.Lb := hgs.trans (D.gs_lt.trans D.LT_lt)
  have hLT : 0 < D.LT := hgs.trans D.gs_lt
  have ht0 : 0 < t := hgs.trans_le hgt
  have hc1 : C₁ ≤ max C₁ 0 := le_max_left _ _
  have hc2 : C₂ ≤ max C₂ 0 := le_max_left _ _
  have hc1' : 0 ≤ max C₁ 0 := le_max_right _ _
  have hc2' : 0 ≤ max C₂ 0 := le_max_right _ _
  have hX : 0 < D.gs * D.LT * D.Lb ^ 2 := by positivity
  rcases lt_or_eq_of_le htT with hlt | heq
  · -- t < L_T/4
    set s := min (2 * t) (D.LT / 4) with hs
    have hs1 : t < s := lt_min (by linarith) hlt
    have hs2 : s ≤ D.LT / 4 := min_le_right _ _
    have hs3 : s ≤ 2 * t := min_le_left _ _
    refine (measure_mono ?_).trans ((h1 k hk1 s (hgt.trans hs1.le) hs2).trans ?_)
    · intro z hz
      have : D.r z.ofWithMetric ≤ t := hz
      exact lt_of_le_of_lt this hs1
    · apply ENNReal.ofReal_le_ofReal
      have h3 : s ^ 3 ≤ (2 * t) ^ 3 := pow_le_pow_left₀ (ht0.le.trans hs1.le) hs3 3
      have h4 : C₁ * s ^ 3 ≤ max C₁ 0 * (8 * t ^ 3) := by
        calc C₁ * s ^ 3 ≤ max C₁ 0 * s ^ 3 := mul_le_mul_of_nonneg_right hc1 (by positivity)
          _ ≤ max C₁ 0 * (8 * t ^ 3) := mul_le_mul_of_nonneg_left (by nlinarith [h3]) hc1'
      have h5 : 0 ≤ max C₂ 0 * t ^ 3 * (D.gs * D.LT * D.Lb ^ 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h4 hX.le]
  · -- t = L_T/4
    have hL : D.LT = 4 * t := by linarith
    have hbd := h2 k hk2 t (by linarith) (by linarith [D.LT_lt])
    have hsub : {z : TauCeti.WithMetric (Assembly.formMetric D) | D.r z.ofWithMetric ≤ t} ⊆
        {z | D.r z.ofWithMetric < t} ∪ {z | D.LT / 4 ≤ D.r z.ofWithMetric ∧ D.r z.ofWithMetric ≤ t} := by
      intro z hz
      have : D.r z.ofWithMetric ≤ t := hz
      rcases lt_or_ge (D.r z.ofWithMetric) t with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by linarith, this⟩
    have hA := h1 k hk1 t hgt htT
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hA hbd).trans ?_))
    have hvr : volRef D = D.gs * D.LT ^ 2 * D.Lb ^ 4 := rfl
    have e1 : C₁ * D.gs * t ^ 3 * D.LT * D.Lb ^ 2 ≤ max C₁ 0 * (D.gs * t ^ 3 * D.LT * D.Lb ^ 2) := by
      have : 0 ≤ D.gs * t ^ 3 * D.LT * D.Lb ^ 2 := by positivity
      nlinarith
    have e2 : C₂ * (t / D.Lb) ^ 2 * volRef D ≤ max C₂ 0 * (4 * (D.gs * t ^ 3 * D.LT * D.Lb ^ 2)) := by
      have : C₂ * (t / D.Lb) ^ 2 * volRef D = C₂ * (4 * (D.gs * t ^ 3 * D.LT * D.Lb ^ 2)) := by
        rw [hvr, hL]; field_simp
      rw [this]
      have : 0 ≤ 4 * (D.gs * t ^ 3 * D.LT * D.Lb ^ 2) := by positivity
      nlinarith
    calc _ ≤ ENNReal.ofReal (max C₁ 0 * (D.gs * t ^ 3 * D.LT * D.Lb ^ 2)) +
          ENNReal.ofReal (max C₂ 0 * (4 * (D.gs * t ^ 3 * D.LT * D.Lb ^ 2))) :=
          add_le_add (ENNReal.ofReal_le_ofReal e1) (ENNReal.ofReal_le_ofReal e2)
      _ = ENNReal.ofReal (max C₁ 0 * (D.gs * t ^ 3 * D.LT * D.Lb ^ 2) +
          max C₂ 0 * (4 * (D.gs * t ^ 3 * D.LT * D.Lb ^ 2))) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have : 0 ≤ D.gs * t ^ 3 * D.LT * D.Lb ^ 2 := by positivity
          nlinarith [mul_nonneg hc1' this]

end Approx
end EinsteinSmallDiameter
