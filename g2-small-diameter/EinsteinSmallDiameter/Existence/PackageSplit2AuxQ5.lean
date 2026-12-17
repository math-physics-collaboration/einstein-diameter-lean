import EinsteinSmallDiameter.Existence.PackageSplit2AuxQ4
import EinsteinSmallDiameter.Existence.PackageSplit1AuxC1

/-!
# Helpers of `PackageSplit2.lean`: the `∂_w Q` part of `D_pQ`

`hq_rem_diff_fam`: `hq_rem_diff` for a finite family with common constants.
`hq_T3_bound`: `‖∑_i (cf_i ∘ Dw) ⊗ (rem_i(w,u) - rem_i(w,u'))‖_{C^{0,α}} ≤ K (‖u‖+‖u'‖) ‖u - u'‖`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

section Q5
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem hq_rem_diff_fam {ι : Type*} [Fintype ι] {G : ι → V → W} {P K : Set V} (hP : IsOpen P)
    (hG : ∀ i, ContDiffOn ℝ 3 (G i) P) (hK : IsCompact K) (hKP : K ⊆ P) (α : ℝ≥0) :
    ∃ r : ℝ, 0 < r ∧ ∃ M0 L : ℝ, 0 ≤ M0 ∧ 0 ≤ L ∧ ∀ (i : ι) (s : Set E7) (w u u' : E7 → V)
      (Nw Nu Nu' : ℝ≥0∞), (∀ x ∈ s, w x ∈ K) → (∀ x ∈ s, ‖u x‖ ≤ r) → (∀ x ∈ s, ‖u' x‖ ≤ r) →
      holderENormOn 0 α s w ≤ Nw → holderENormOn 0 α s u ≤ Nu → holderENormOn 0 α s u' ≤ Nu' →
      holderENormOn 0 α s (fun x => (G i (w x + u x) - G i (w x) - fderiv ℝ (G i) (w x) (u x)) -
          (G i (w x + u' x) - G i (w x) - fderiv ℝ (G i) (w x) (u' x))) ≤
        2 * ((ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * Nw + Nu + Nu')) * (Nu + Nu')) *
          holderENormOn 0 α s (fun x => u x - u' x) := by
  choose r hr M0 L hM0 hL hrem using fun i => hq_rem_diff hP (hG i) hK hKP α
  set S : ℝ := ∑ i, (r i)⁻¹ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (inv_pos.2 (hr i)).le
  have hr' : 0 < (1 + S)⁻¹ := inv_pos.2 (by linarith)
  have hrle : ∀ i, (1 + S)⁻¹ ≤ r i := by
    intro i
    have h1 : (r i)⁻¹ ≤ S := Finset.single_le_sum (f := fun i => (r i)⁻¹) (fun j _ => (inv_pos.2 (hr j)).le)
      (Finset.mem_univ i)
    have h2 : (r i)⁻¹ ≤ 1 + S := by linarith
    calc (1 + S)⁻¹ ≤ ((r i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 (hr i)) h2
      _ = r i := inv_inv _
  refine ⟨(1 + S)⁻¹, hr', ∑ i, M0 i, ∑ i, L i, Finset.sum_nonneg fun i _ => hM0 i,
    Finset.sum_nonneg fun i _ => hL i, ?_⟩
  intro i s w u u' Nw Nu Nu' hwK hu hu' hNw hNu hNu'
  have h := hrem i s w u u' Nw Nu Nu' hwK (fun x hx => (hu x hx).trans (hrle i))
    (fun x hx => (hu' x hx).trans (hrle i)) hNw hNu hNu'
  refine h.trans ?_
  have h1 : ENNReal.ofReal (M0 i) ≤ ENNReal.ofReal (∑ i, M0 i) :=
    ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := M0) (fun j _ => hM0 j) (Finset.mem_univ i))
  have h2 : ENNReal.ofReal (L i) ≤ ENNReal.ofReal (∑ i, L i) :=
    ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := L) (fun j _ => hL j) (Finset.mem_univ i))
  gcongr

theorem hq_T3_bound {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (e e' : E7 → Alt 3),
      AdmissibleBg c₀ C₀ α bg → (∀ x ∈ ball (0 : E7) c₀, ‖e x‖ ≤ r) → (∀ x ∈ ball (0 : E7) c₀, ‖e' x‖ ≤ r) →
      holderENormOn 0 α (ball 0 c₀) e ≤ 1 → holderENormOn 0 α (ball 0 c₀) e' ≤ 1 →
      holderENormOn 0 α (ball 0 c₀) (fun p => ∑ i, ((hqCf i).comp
          (fderiv ℝ (fun q => atPoint (k := 3) bg q) p)).smulRight
          (hqRem i (atPoint (k := 3) bg p) (e p) - hqRem i (atPoint (k := 3) bg p) (e' p))) ≤
        ENNReal.ofReal K * (holderENormOn 0 α (ball 0 c₀) e + holderENormOn 0 α (ball 0 c₀) e') *
          holderENormOn 0 α (ball 0 c₀) (fun p => e p - e' p) := by
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hK := isCompact_admissible C₀
  obtain ⟨r, hr, M0, L, hM0, hL, hrem⟩ := hq_rem_diff_fam (G := hqG) hP
    (fun i => (hq_contDiffOn_G i).of_le (by simp)) hK (fun w hw => hw.1) α
  set Ma : ℝ := max C₀ 0 + 2 * max C₀ 0 with hMa
  have hMa0 : 0 ≤ Ma := by have := le_max_right C₀ 0; positivity
  set cf : Fin (Module.finrank ℝ (Alt 3)) → ℝ := fun i => ‖hqCf i‖ with hcf
  have hcf0 : ∀ i, 0 ≤ cf i := fun i => norm_nonneg (hqCf i)
  set co : ℝ := M0 + L * (2 * Ma + 2) with hco
  have hco0 : 0 ≤ co := by positivity
  refine ⟨r, hr, ∑ i, cf i * Ma * (2 * co), Finset.sum_nonneg fun i _ => by positivity, ?_⟩
  intro bg e e' hbg hs hs' hN hN'
  have hgK : ∀ x ∈ ball (0 : E7) c₀, atPoint (k := 3) bg x ∈ {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} :=
    fun x hx => ⟨hbg.pos x hx, hbg.metric x hx⟩
  have hDw := hq_adm_dh0 hc₀ hα1 hbg
  have hcoef : ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * ENNReal.ofReal Ma +
      holderENormOn 0 α (ball 0 c₀) e + holderENormOn 0 α (ball 0 c₀) e') ≤ ENNReal.ofReal co := by
    calc _ = ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * ENNReal.ofReal Ma +
          (holderENormOn 0 α (ball 0 c₀) e + holderENormOn 0 α (ball 0 c₀) e')) := by ring
      _ ≤ ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * ENNReal.ofReal Ma + (1 + 1)) := by gcongr
      _ = ENNReal.ofReal co := by
          rw [show (1 + 1 : ℝ≥0∞) = ENNReal.ofReal 2 by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.ofReal_add zero_le_one zero_le_one]; simp,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_mul hL,
            ← ENNReal.ofReal_add hM0 (by positivity)]
  have hterm : ∀ i, holderENormOn 0 α (ball (0 : E7) c₀) (fun p => ((hqCf i).comp
      (fderiv ℝ (fun q => atPoint (k := 3) bg q) p)).smulRight
      (hqRem i (atPoint (k := 3) bg p) (e p) - hqRem i (atPoint (k := 3) bg p) (e' p))) ≤
      ENNReal.ofReal (cf i * Ma * (2 * co)) * (holderENormOn 0 α (ball 0 c₀) e +
        holderENormOn 0 α (ball 0 c₀) e') * holderENormOn 0 α (ball 0 c₀) (fun p => e p - e' p) := by
    intro i
    have h1 := hq_h0_smulRight α (ball (0 : E7) c₀)
      (fun p => (hqCf i).comp (fderiv ℝ (fun q => atPoint (k := 3) bg q) p))
      (fun p => hqRem i (atPoint (k := 3) bg p) (e p) - hqRem i (atPoint (k := 3) bg p) (e' p))
    have h2 := gh_h0_clm α (ball (0 : E7) c₀) (fun D : E7 →L[ℝ] Alt 3 => (hqCf i).comp D)
      (fun a b => ContinuousLinearMap.comp_sub _ a b) (C := cf i) (hcf0 i)
      (fun D => by
        have := ContinuousLinearMap.opNorm_comp_le (hqCf i) D
        simpa [hcf, mul_comm] using this) (fderiv ℝ (fun q => atPoint (k := 3) bg q))
    have h3 := hrem i (ball (0 : E7) c₀) (fun p => atPoint (k := 3) bg p) e e' (ENNReal.ofReal Ma)
      (holderENormOn 0 α (ball 0 c₀) e) (holderENormOn 0 α (ball 0 c₀) e') hgK hs hs'
      (hq_adm_h0 hc₀ hα1 hbg) le_rfl le_rfl
    have h3' : holderENormOn 0 α (ball (0 : E7) c₀) (fun p => hqRem i (atPoint (k := 3) bg p) (e p) -
        hqRem i (atPoint (k := 3) bg p) (e' p)) ≤
        2 * (ENNReal.ofReal co * (holderENormOn 0 α (ball 0 c₀) e + holderENormOn 0 α (ball 0 c₀) e')) *
          holderENormOn 0 α (ball 0 c₀) (fun p => e p - e' p) := by
      refine le_trans (le_of_eq rfl) (h3.trans ?_)
      gcongr
    refine h1.trans ?_
    calc _ ≤ (ENNReal.ofReal (cf i) * ENNReal.ofReal Ma) * (2 * (ENNReal.ofReal co *
          (holderENormOn 0 α (ball 0 c₀) e + holderENormOn 0 α (ball 0 c₀) e')) *
          holderENormOn 0 α (ball 0 c₀) (fun p => e p - e' p)) := by
          refine mul_le_mul' (h2.trans (mul_le_mul' le_rfl hDw)) h3'
      _ = ENNReal.ofReal (cf i * Ma * (2 * co)) * (holderENormOn 0 α (ball 0 c₀) e +
          holderENormOn 0 α (ball 0 c₀) e') * holderENormOn 0 α (ball 0 c₀) (fun p => e p - e' p) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (hcf0 i) hMa0), ENNReal.ofReal_mul (hcf0 i),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), show ENNReal.ofReal 2 = 2 by simp]
          ring
  refine (hd_h0_sum α _ _ _).trans ?_
  calc _ ≤ ∑ i, ENNReal.ofReal (cf i * Ma * (2 * co)) * (holderENormOn 0 α (ball 0 c₀) e +
        holderENormOn 0 α (ball 0 c₀) e') * holderENormOn 0 α (ball 0 c₀) (fun p => e p - e' p) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
        (fun i _ => by positivity)]

end Q5

end Existence
end EinsteinSmallDiameter
