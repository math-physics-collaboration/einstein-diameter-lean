import EinsteinSmallDiameter.Existence.PackageSplit1AuxC8

/-!
# Helpers of `PackageSplit2.lean` / `PackageSplit1.lean`: chart estimates for operator families

* `hd_chartOp`: for `T : Alt 3 → (Alt k →L Alt 1)` of class `C¹` on the positive forms and an admissible
  background `bg`: `‖p ↦ T(bg p)(m p)‖_{C^{0,α}(B)} ≤ K ‖m‖_{C^{0,α}(B)}`.
* `hd_h0_sum`: sub-additivity of `‖·‖_{C^{0,α}}` for finite sums.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem hd_chartOp {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1) {k : ℕ}
    (T : Alt 3 → (Alt k →L[ℝ] Alt 1)) (hT : ContDiffOn ℝ 1 T {w : Alt 3 | IsPositive w}) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (m : E7 → Alt k),
      AdmissibleBg c₀ C₀ α bg →
      holderENormOn 0 α (ball 0 c₀) (fun p => T (atPoint (k := 3) bg p) (m p)) ≤
        ENNReal.ofReal K * holderENormOn 0 α (ball 0 c₀) m := by
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hK := isCompact_admissible C₀
  obtain ⟨M0, M1, hM0, hM1, hcomp⟩ := gh_h0_comp (G := T) hP hT hK (fun w hw => hw.1) hα1
  set c : ℝ := max C₀ 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcc : max c 0 = c := max_eq_left hc0
  set Mg : ℝ := M0 + 2 * M1 * c with hMg
  have hMg0 : 0 ≤ Mg := by positivity
  refine ⟨Mg, hMg0, ?_⟩
  intro bg m hbg
  set g : E7 → Alt 3 := fun p => atPoint (k := 3) bg p with hg
  have hit := csnl_adm_iter hbg
  have hgd : DifferentiableOn ℝ g (ball 0 c₀) := hbg.smooth.differentiableOn (by simp)
  have hgK : ∀ x ∈ ball (0 : E7) c₀, g x ∈ {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} :=
    fun x hx => ⟨hbg.pos x hx, hbg.metric x hx⟩
  have hgder : ∀ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ g x‖ ≤ c := by
    intro x hx
    have := hit 1 (by simp) x hx
    rwa [norm_iteratedFDeriv_one] at this
  have hA := hcomp hc₀ g hgd hgK hgder
  rw [hcc] at hA
  have hb := holderENormOn_zero_bilinear α (ball (0 : E7) c₀) (ContinuousLinearMap.id ℝ (Alt k →L[ℝ] Alt 1))
    (T ∘ g) m
  have hid := gh_enorm_id_le (Alt k →L[ℝ] Alt 1)
  refine hb.trans ?_
  calc _ ≤ 1 * ENNReal.ofReal Mg * holderENormOn 0 α (ball (0 : E7) c₀) m :=
        mul_le_mul' (mul_le_mul' hid hA) le_rfl
    _ = _ := by rw [one_mul]

theorem hd_h0_sum {ι : Type*} (α : ℝ≥0) (s : Set E7) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Finset ι) (f : ι → E7 → F) :
    holderENormOn 0 α s (fun p => ∑ j ∈ S, f j p) ≤ ∑ j ∈ S, holderENormOn 0 α s (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [holderENormOn_zero_eq]
    have h2 : eHolderNorm α (s.domRestrict fun p : E7 => (0 : F)) ≤ 0 :=
      eHolderNorm_le_of_edist_le (fun x y => by simp)
    rw [nonpos_iff_eq_zero] at h2
    simp [h2]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    have h := holderENormOn_add_le_of 0 α s (f a) (fun p => ∑ j ∈ S, f j p)
      (fun i hi x _ => by
        obtain rfl : i = 0 := Nat.le_zero.1 hi
        exact iteratedFDeriv_zero_add (f a) (fun p => ∑ j ∈ S, f j p) 0 le_rfl x (mem_univ x))
    refine le_trans ?_ (add_le_add le_rfl ih)
    exact h

end Existence
end EinsteinSmallDiameter
