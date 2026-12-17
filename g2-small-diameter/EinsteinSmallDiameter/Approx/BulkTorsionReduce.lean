import EinsteinSmallDiameter.Approx.BulkTorsion
import EinsteinSmallDiameter.Approx.TStdSmoothAux

/-!
# `bulk_torsion_pointwise'` and `torsion_chart_bulkType'` from the sub-lemmas of `BulkTorsion.lean`

* `bulk_torsion_pointwise'` (statement of `ShellParts.bulk_torsion_pointwise`) from `bt_cofr_iso`, `bt_phiAdd_std`,
  `bt_identity`, `bt_hF_smooth`, `bt_cF_bound`, `bt_tStd_bound`, `bt_aStd_bound`, `bt_stdForm_formNorm_le`;
* `torsion_chart_bulkType'` (statement of `AtlasParts.torsion_chart_bulkType`) from `bt_far` (itself proved from
  `bt_transfer`, `bt_identity`, `bt_tStd_bound`, `bt_tStd_smooth'`, `bt_chart_norm`), `bt_tube`, `bt_early`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

variable {Is : ℕ → ConstructionInput}

/-- Positivity and the norm of a form read in the coframe. -/
theorem bt_phiAdd_pos_norm (I : ConstructionInput) (p : BulkCover I.D)
    (hpos : IsPositive (stdForm (cvec I.P (bulkProj I.D p)))) :
    IsPositive (atPoint (phiAdd I) p) ∧ ∀ t : Alt 4,
      formNorm (atPoint (phiAdd I) p) (pullAlt (cofr I p) t) =
        formNorm (stdForm (cvec I.P (bulkProj I.D p))) t := by
  obtain ⟨B, hB⟩ := bt_cofr_iso I p
  obtain ⟨A, hA⟩ := hpos
  have hφ : atPoint (phiAdd I) p =
      pullAlt ((B.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [bt_phiAdd_std, hA, ← hB, ← pullAlt_comp]; rfl
  refine ⟨⟨B.trans A, hφ⟩, fun t ↦ ?_⟩
  rw [hφ, formNorm_eq, hA, formNorm_eq, ← hB, ← pullAlt_comp]
  congr 2
  ext v; simp

/-- A common consequence used by both reductions: for large `N`, the potentials are close to `1` on `r ≥ L_T/64`. -/
theorem bt_cvec_near (hI : FamilyScales Is) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ y : H,
      (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ‖cvec (Is N).P y - 1‖ < δ ∧ 0 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y := by
  obtain ⟨Ce, Ne, he⟩ := bt_cF_bound hI
  obtain ⟨Ne', hεs⟩ := bt_eps_small hI (δ / (|Ce| + 1)) (by positivity)
  refine ⟨max Ne Ne', fun N hN y hy ↦ ?_⟩
  have hNe : Ne ≤ N := (le_max_left _ _).trans hN
  have hNe' : Ne' ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, -, hεδ⟩ := hεs N hNe'
  have hLT := (Is N).P.LT_pos
  have hr : 0 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y := lt_of_lt_of_le (by positivity) hy
  refine ⟨?_, hr⟩
  rw [pi_norm_lt_iff hδ]
  intro F
  have h1 := he N hNe y hy F [] (by simp)
  simp only [efdIter, List.length_nil, pow_zero, mul_one] at h1
  have hlog : 0 ≤ Real.log (1 / Scales.ε (Is N).P) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε0]; linarith [(hεs N hNe').2.1]
  have hprod : 0 ≤ Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) := mul_nonneg hε0.le hlog
  have h2 : |cF (Is N).P (famOf F) y - 1| ≤ |Ce| * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) :=
    h1.trans (by rw [Real.norm_eq_abs] at *; exact mul_le_mul_of_nonneg_right (le_abs_self _) hprod)
  have h3 : |Ce| * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) < δ := by
    have h4 : |Ce| * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) ≤ |Ce| * (δ / (|Ce| + 1)) :=
      mul_le_mul_of_nonneg_left hεδ (abs_nonneg _)
    have h5 : |Ce| * (δ / (|Ce| + 1)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg Ce]
    exact h4.trans_lt h5
  simpa [cvec, Real.norm_eq_abs] using h2.trans_lt h3

/-- **`bulk_torsion_pointwise` from the sub-lemmas** (same statement as the lemma in `ShellParts.lean`). -/
theorem bulk_torsion_pointwise' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ p : BulkCover (Is N).D,
      Scales.rc (Is N).P ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
      IsPositive (atPoint (phiAdd (Is N)) p) ∧
      formNorm (atPoint (phiAdd (Is N)) p) (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N)) p) ≤
        |Scales.τ₀ (Is N).P| * (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) := by
  obtain ⟨Ct, Nt, hCt, ht⟩ := bt_tStd_bound hI hF
  obtain ⟨δ₁, K₁, hδ₁, -, -, hK₁⟩ := bt_aStd_bound
  obtain ⟨δ₂, K₂, hδ₂, hK₂0, hK₂⟩ := bt_stdForm_formNorm_le
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨Nc, hNc⟩ := bt_cvec_near hI hδ
  obtain ⟨Ne', hεs⟩ := bt_eps_small hI 1 one_pos
  refine ⟨K₂ * Ct, max (max Nt Nc) Ne', fun N hN p hp ↦ ?_⟩
  have hNt : Nt ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNc' : Nc ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hLT := (Is N).P.LT_pos
  set y := bulkProj (Is N).D p with hy
  have hy64 : (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y := by
    refine le_trans ?_ hp
    unfold Scales.rc; linarith
  obtain ⟨hnear, hrpos⟩ := hNc N hNc' y hy64
  have hb1 : cvec (Is N).P y ∈ Metric.ball (1 : Fin 4 → ℝ) δ₁ := by
    rw [mem_ball_iff_norm]; exact lt_of_lt_of_le hnear (min_le_left _ _)
  have hb2 : cvec (Is N).P y ∈ Metric.ball (1 : Fin 4 → ℝ) δ₂ := by
    rw [mem_ball_iff_norm]; exact lt_of_lt_of_le hnear (min_le_right _ _)
  have hposc : IsPositive (stdForm (cvec (Is N).P y)) := (hK₁ _ hb1).1
  obtain ⟨hpos', hnorm⟩ := bt_phiAdd_pos_norm (Is N) p hposc
  refine ⟨hpos', ?_⟩
  have hid : IsFrameForm (Is N) (tStd (Is N)) p :=
    bt_identity (Is N) p (fun F ↦ bt_hF_smooth hI N F y hrpos) hposc
  unfold IsFrameForm at hid
  rw [hid, hnorm]
  have h1 := hK₂ _ hb2 (tStd (Is N) y)
  have h2 := ht N hNt y hy64 [] (by simp)
  simp only [efdIter, List.length_nil, pow_zero, mul_one] at h2
  have hτ : 0 ≤ |Scales.τ₀ (Is N).P| := abs_nonneg _
  calc formNorm (stdForm (cvec (Is N).P y)) (tStd (Is N) y) ≤ K₂ * ‖tStd (Is N) y‖ := h1
    _ ≤ K₂ * (|Scales.τ₀ (Is N).P| * (Ct * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)))) :=
        mul_le_mul_of_nonneg_left h2 hK₂0
    _ = |Scales.τ₀ (Is N).P| * (K₂ * Ct * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) := by ring

/-- The member index `N = k + N₀` is large for `k ≥ k₀`. -/
theorem bt_index_large (N₀ : ℝ) (Nf : ℕ) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → N₀ ≤ ((k + Nf : ℕ) : ℝ) := by
  refine ⟨⌈N₀⌉₊, fun k hk ↦ ?_⟩
  have h1 := Nat.le_ceil N₀
  have h2 : (⌈N₀⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  linarith [(Nat.cast_nonneg Nf : (0 : ℝ) ≤ Nf)]

/-- **The far charts** (`r > 2r_c` on the chart ball), from `bt_transfer`, `bt_identity`, `bt_tStd_bound`,
`bt_chart_norm`. -/
theorem bt_far (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (G : HGeometry (Sf.datum hI) α₀) (A₀ : ℝ) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k → ∀ (x : (Sf.datum hI k).M)
      (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D), ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, 2 * Scales.rc (Is (k + Sf.N₀)).P <
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p))) →
      holderENormOn 3 0 (Metric.ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) ≤
          ENNReal.ofReal A₀ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) v‖ ^ 2) →
      torsionChart (Sf.datum hI k) (G.atlas k) x ≤ torsionRHS (Sf.datum hI k) C := by
  obtain ⟨Ct, Nt, hCt, ht⟩ := bt_tStd_bound hI hF
  obtain ⟨δ₁, K₁, hδ₁, -, -, hK₁⟩ := bt_aStd_bound
  obtain ⟨Nc, hNc⟩ := bt_cvec_near hI hδ₁
  obtain ⟨K, k₁, hKc⟩ := bt_chart_norm hI hF Sf G A₀
  obtain ⟨k₂, hk₂⟩ := bt_index_large (max Nt Nc) Sf.N₀
  refine ⟨K * Ct, max k₁ k₂, fun k hk x Φ hΦ hch hfar h3 hm ↦ ?_⟩
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 := hk₂ k ((le_max_right _ _).trans hk)
  have hNt : Nt ≤ ((k + Sf.N₀ : ℕ) : ℝ) := (le_max_left _ _).trans hk2
  have hNc' : Nc ≤ ((k + Sf.N₀ : ℕ) : ℝ) := (le_max_right _ _).trans hk2
  have hLT := (Is (k + Sf.N₀)).P.LT_pos
  have hy64 : ∀ p ∈ Metric.ball (0 : E7) G.c₀, (Is (k + Sf.N₀)).P.LT / 64 ≤
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (Φ p)) := by
    intro p hp
    refine le_trans ?_ (hfar p hp).le
    unfold Scales.rc; linarith
  set B : ℝ := |Scales.τ₀ (Is (k + Sf.N₀)).P| * (Ct * (Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P))) with hB
  have hεlog : 0 ≤ Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) := by
    have hg0 : 0 < (Is (k + Sf.N₀)).P.gs := (Sf.datum hI k).gs_pos
    have hglt : (Is (k + Sf.N₀)).P.gs < (Is (k + Sf.N₀)).P.LT := (Sf.datum hI k).gs_lt
    have hε0 : 0 < Scales.ε (Is (k + Sf.N₀)).P := div_pos hg0 hLT
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    unfold Scales.ε
    rw [one_div_div, le_div_iff₀ hg0]; linarith
  have hB0 : 0 ≤ B := by positivity
  have hnorm := hKc k hk1 x Φ hΦ hch (fun p hp ↦ hy64 p hp) h3 hm (tStd (Is (k + Sf.N₀))) B hB0
    (bt_tStd_smooth' hI hF (k + Sf.N₀))
    (fun p hp l hl ↦ ht (k + Sf.N₀) hNt _ (hy64 p hp) l hl)
    (fun p hp ↦ by
      obtain ⟨hnear, hrpos⟩ := hNc (k + Sf.N₀) hNc' _ (hy64 p hp)
      have hb1 : cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D (Φ p)) ∈ Metric.ball (1 : Fin 4 → ℝ) δ₁ := by
        rw [mem_ball_iff_norm]; exact hnear
      exact bt_identity (Is (k + Sf.N₀)) (Φ p) (fun F ↦ bt_hF_smooth hI (k + Sf.N₀) F _ hrpos) (hK₁ _ hb1).1)
  rw [bt_transfer hI Sf G k x Φ hΦ hch hfar]
  refine hnorm.trans (le_of_eq ?_)
  unfold torsionRHS
  congr 1
  have hd : (Sf.datum hI k).gs = (Is (k + Sf.N₀)).P.gs ∧ (Sf.datum hI k).LT = (Is (k + Sf.N₀)).P.LT ∧
      (Sf.datum hI k).τ₀ = Scales.τ₀ (Is (k + Sf.N₀)).P := ⟨rfl, rfl, rfl⟩
  rw [hd.1, hd.2.1, hd.2.2, hB]
  unfold Scales.ε
  rw [one_div_div]
  ring

/-- The positive normalising factor of the torsion assumption for the member `k`. -/
noncomputable def torsionP (D : G2Datum) : ℝ := D.gs / D.LT * Real.log (D.LT / D.gs) * |D.τ₀|

theorem torsionP_pos (D : G2Datum) : 0 < torsionP D := by
  unfold torsionP
  have h1 : 0 < D.gs / D.LT := div_pos D.gs_pos (D.gs_pos.trans D.gs_lt)
  have h2 : 0 < Real.log (D.LT / D.gs) := by
    apply Real.log_pos
    rw [one_lt_div D.gs_pos]; exact D.gs_lt
  have h3 : 0 < |D.τ₀| := abs_pos.mpr D.τ₀_ne
  positivity

theorem torsionRHS_eq (D : G2Datum) (C : ℝ) : torsionRHS D C = ENNReal.ofReal (C * torsionP D) := by
  unfold torsionRHS torsionP; congr 1; ring

end BulkTorsion
end Approx
end EinsteinSmallDiameter
