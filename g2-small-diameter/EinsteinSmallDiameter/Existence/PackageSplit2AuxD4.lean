import EinsteinSmallDiameter.Existence.PackageSplit2AuxD3
import EinsteinSmallDiameter.Existence.PackageSplit2AuxD1
import EinsteinSmallDiameter.Existence.HolderDiff

/-!
# Helpers of `PackageSplit2.lean`: the chart estimate for `diracDiff`

`hd_chartDD`: for an admissible background `bg` and `e, m` with `‖e‖_{C^{0,α}(B)} ≤ r₂`:
`‖p ↦ ddP (bg p) (e p) (m p)‖_{C^{0,α}(B)} ≤ K ‖e‖_{C^{0,α}(B)} ‖m‖_{C^{0,α}(B)}`.
Uses the difference estimate `HolderDiff.hd_diff` for `Θ` (only `C^{0,α}` regularity of `e`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem hd_chartDD {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (e : E7 → Alt 3)
      (m : E7 → Alt 4), AdmissibleBg c₀ C₀ α bg → holderENormOn 0 α (ball 0 c₀) e ≤ ENNReal.ofReal r₂ →
      (∀ p ∈ ball (0 : E7) c₀, IsPositive (atPoint (k := 3) bg p + e p)) ∧
      holderENormOn 0 α (ball 0 c₀) (fun p => ddP (atPoint (k := 3) bg p) (e p) (m p)) ≤
        ENNReal.ofReal K * holderENormOn 0 α (ball 0 c₀) e * holderENormOn 0 α (ball 0 c₀) m := by
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hK := isCompact_admissible C₀
  obtain ⟨r₁, hr₁, M0, L, hM0, hL, hdiff⟩ := HolderDiff.hd_diff (G := Theta) hP
    (contDiffOn_Theta.of_le (by simp)) hK (fun w hw => hw.1) α
  obtain ⟨Kb, hKb0, hKb⟩ := hd_chartBil (C₀ := C₀) hc₀ hα1
  set c : ℝ := max C₀ 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  set Ma : ℝ := c + 2 * c with hMa
  have hMa0 : 0 ≤ Ma := by positivity
  obtain ⟨r₃, hr₃, hnear⟩ := HolderDiff.hd_near hP hK (fun w hw => hw.1)
  set r₂ : ℝ := min (min r₁ r₃) 1 with hr₂
  have hr₂0 : 0 < r₂ := lt_min (lt_min hr₁ hr₃) one_pos
  set Mψ : ℝ := M0 + L * (2 * Ma + 1) with hMψ
  have hMψ0 : 0 ≤ Mψ := by positivity
  refine ⟨r₂, hr₂0, Kb * Mψ, mul_nonneg hKb0 hMψ0, ?_⟩
  intro bg e m hbg he
  set g : E7 → Alt 3 := fun p => atPoint (k := 3) bg p with hg
  have hit := csnl_adm_iter hbg
  have hgd : DifferentiableOn ℝ g (ball 0 c₀) := hbg.smooth.differentiableOn (by simp)
  have hgK : ∀ x ∈ ball (0 : E7) c₀, g x ∈ {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} :=
    fun x hx => ⟨hbg.pos x hx, hbg.metric x hx⟩
  have hg0 : ∀ x ∈ ball (0 : E7) c₀, ‖g x‖ ≤ c := by
    intro x hx
    have := hit 0 (by simp) x hx
    rwa [norm_iteratedFDeriv_zero] at this
  have hg1 : ∀ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ g x‖ ≤ c := by
    intro x hx
    have := hit 1 (by simp) x hx
    rwa [norm_iteratedFDeriv_one] at this
  have hHa : holderENormOn 0 α (ball 0 c₀) g ≤ ENNReal.ofReal Ma := by
    refine (HolderComp.hc_h0_of_bounds hα1 hc₀ hgd hc0 hc0 hg0 hg1).trans (le_of_eq ?_)
    rfl
  have hHe : holderENormOn 0 α (ball 0 c₀) e ≤ ENNReal.ofReal r₂ := he
  -- sup bound of e
  have hesup : ∀ x ∈ ball (0 : E7) c₀, ‖e x‖ ≤ r₁ := by
    intro x hx
    have h1 : ‖e x‖ₑ ≤ holderENormOn 0 α (ball 0 c₀) e := by
      rw [holderENormOn_zero_eq]
      exact le_trans (le_iSup₂ (f := fun x (_ : x ∈ ball (0 : E7) c₀) => ‖e x‖ₑ) x hx) le_self_add
    rw [← ofReal_norm] at h1
    have := (h1.trans hHe)
    have h2 := (ENNReal.ofReal_le_ofReal_iff hr₂0.le).1 this
    exact h2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hesup3 : ∀ x ∈ ball (0 : E7) c₀, ‖e x‖ ≤ r₃ := by
    intro x hx
    have h1 : ‖e x‖ₑ ≤ holderENormOn 0 α (ball 0 c₀) e := by
      rw [holderENormOn_zero_eq]
      exact le_trans (le_iSup₂ (f := fun x (_ : x ∈ ball (0 : E7) c₀) => ‖e x‖ₑ) x hx) le_self_add
    rw [← ofReal_norm] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff hr₂0.le).1 (h1.trans hHe)
    exact h2.trans ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨fun p hp => hnear _ (hgK p hp) _ (by rw [show atPoint (k := 3) bg p + e p - g p = e p from add_sub_cancel_left _ _]; exact hesup3 p hp), ?_⟩
  have hHb : holderENormOn 0 α (ball 0 c₀) (fun p => g p + e p) ≤ ENNReal.ofReal (Ma + 1) := by
    have h := holderENormOn_add_le_of 0 α (ball (0 : E7) c₀) g e
      (fun i hi x _ => by
        obtain rfl : i = 0 := Nat.le_zero.1 hi
        exact iteratedFDeriv_zero_add g e 0 le_rfl x (mem_univ x))
    refine h.trans ?_
    rw [ENNReal.ofReal_add hMa0 zero_le_one]
    refine add_le_add hHa (hHe.trans ?_)
    exact ENNReal.ofReal_le_ofReal (min_le_right (min r₁ r₃) 1)
  have hd := hdiff (ball (0 : E7) c₀) g (fun p => g p + e p) hgK (fun x hx => by simpa using hesup x hx)
  have hneg : holderENormOn 0 α (ball (0 : E7) c₀) (fun x => g x - (g x + e x)) ≤
      ENNReal.ofReal 1 * holderENormOn 0 α (ball (0 : E7) c₀) e := by
    have := gh_h0_clm α (ball (0 : E7) c₀) (fun y : Alt 3 => -y) (fun a b => by simp [sub_eq_add_neg, add_comm])
      zero_le_one (fun y => by simp) e
    refine le_trans (le_of_eq ?_) this
    refine gh_h0_congr α _ (fun x _ => by simp)
  have hΨ : holderENormOn 0 α (ball (0 : E7) c₀) (fun p => Theta (g p) - Theta (g p + e p)) ≤
      ENNReal.ofReal Mψ * holderENormOn 0 α (ball (0 : E7) c₀) e := by
    refine hd.trans ?_
    have hcoef : ENNReal.ofReal M0 + ENNReal.ofReal L * (holderENormOn 0 α (ball (0 : E7) c₀) g +
        holderENormOn 0 α (ball (0 : E7) c₀) (fun p => g p + e p)) ≤ ENNReal.ofReal Mψ := by
      calc _ ≤ ENNReal.ofReal M0 + ENNReal.ofReal L * (ENNReal.ofReal Ma + ENNReal.ofReal (Ma + 1)) := by
            gcongr
        _ = ENNReal.ofReal Mψ := by
            rw [← ENNReal.ofReal_add hMa0 (by linarith), ← ENNReal.ofReal_mul hL,
              ← ENNReal.ofReal_add hM0 (by positivity)]
            congr 1; ring
    refine (mul_le_mul' hcoef hneg).trans ?_
    rw [ENNReal.ofReal_one, one_mul]
  have hB := hKb bg (fun p => Theta (g p) - Theta (g p + e p)) m hbg
  have hcong : (fun p => ddP (atPoint (k := 3) bg p) (e p) (m p)) =
      fun p => hdB (atPoint (k := 3) bg p) (Theta (g p) - Theta (g p + e p)) (m p) := rfl
  rw [hcong]
  refine hB.trans ?_
  calc ENNReal.ofReal Kb * holderENormOn 0 α (ball (0 : E7) c₀) (fun p => Theta (g p) - Theta (g p + e p)) *
        holderENormOn 0 α (ball (0 : E7) c₀) m
      ≤ ENNReal.ofReal Kb * (ENNReal.ofReal Mψ * holderENormOn 0 α (ball (0 : E7) c₀) e) *
        holderENormOn 0 α (ball (0 : E7) c₀) m := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hKb0]; ring

end Existence
end EinsteinSmallDiameter
