import EinsteinSmallDiameter.Existence.PackageSplit1AuxN1

/-!
# Helpers of `PackageSplit1.lean`: chart estimate for `noetherForm`

`hd_n1Op w = sdoRatB35 w w` as an operator `Alt 5 →L Alt 1` smooth in `w` (through a basis of `Alt 5`);
`hd_chartNoether`: for an admissible `bg`, `τ ≠ 0`, `T, f : B → Λ⁴`, `df : B → Λ⁵`:
`‖τ⁻¹ 𝔅₄₄(bg, T + τΘ(bg)) f - τ⁻¹ 𝔅₃₅(bg, bg) df‖_{C^{0,α}} ≤ K(|τ|⁻¹‖df‖ + ‖f‖ + |τ|⁻¹‖T‖‖f‖)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `b ↦ 𝔅₃₅(w, w) b` through a basis of `Alt 5`. -/
noncomputable def hd_n1Op (w : Alt 3) : Alt 5 →L[ℝ] Alt 1 :=
  ∑ j, (StrongDual.smulRightL ℝ (Alt 5) (Alt 1)
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 5)).coord j)))
    (sdoRatB35 w w (Module.finBasis ℝ (Alt 5) j))

theorem hd_n1Op_apply (w : Alt 3) (b : Alt 5) : hd_n1Op w b = sdoRatB35 w w b := by
  have h1 : hd_n1Op w b = ∑ j, ((Module.finBasis ℝ (Alt 5)).coord j b) •
      sdoRatB35 w w (Module.finBasis ℝ (Alt 5) j) := by
    simp [hd_n1Op]
  rw [h1]
  conv_rhs => rw [← (Module.finBasis ℝ (Alt 5)).sum_repr b]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem hd_contDiffOn_n1_fixed (b : Alt 5) :
    ContDiffOn ℝ ∞ (fun w : Alt 3 => sdoRatB35 w w b) {w : Alt 3 | IsPositive w} := by
  have hfun : ∀ i : Fin 7, ContDiffOn ℝ ∞ (fun w : Alt 3 => sdoF35 w w b (E7.e i))
      {w : Alt 3 | IsPositive w} := by
    intro i
    have h2 : ContDiff ℝ ∞ (fun w : Alt 3 => ((w, b) : Alt 3 × Alt 5)) :=
      contDiff_id.prodMk contDiff_const
    have h1 : ContDiff ℝ ∞ (fun w : Alt 3 => ((w, w, b) : Alt 3 × Alt 3 × Alt 5)) :=
      contDiff_id.prodMk h2
    have hmap : Set.MapsTo (fun w : Alt 3 => ((w, w, b) : Alt 3 × Alt 3 × Alt 5)) {w : Alt 3 | IsPositive w}
        {p : Alt 3 × Alt 3 × Alt 5 | IsPositive p.1} := fun w hw => hw
    have h3 := ContDiffOn.comp (sdoF35_smooth i) h1.contDiffOn hmap
    exact h3
  have hsum : ContDiffOn ℝ ∞ (fun w : Alt 3 => ∑ i : Fin 7, sdoF35 w w b (E7.e i) •
      ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i)) {w : Alt 3 | IsPositive w} := by
    refine ContDiffOn.sum (fun i _ => ?_)
    have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ
      (0 : Fin 1) (E7.coord i))).contDiff.comp_contDiffOn (hfun i)
    exact h1.congr (fun w _ => rfl)
  exact hsum.congr (fun w _ => rfl)

theorem hd_contDiffOn_n1Op : ContDiffOn ℝ ∞ hd_n1Op {w : Alt 3 | IsPositive w} := by
  have hsum : ContDiffOn ℝ ∞ (fun w : Alt 3 => ∑ j, (StrongDual.smulRightL ℝ (Alt 5) (Alt 1)
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 5)).coord j)))
      (sdoRatB35 w w (Module.finBasis ℝ (Alt 5) j))) {w : Alt 3 | IsPositive w} := by
    refine ContDiffOn.sum (fun j _ => ?_)
    exact (ContinuousLinearMap.contDiff _).comp_contDiffOn (hd_contDiffOn_n1_fixed _)
  exact hsum

theorem hd_chartNoether {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (τ : ℝ), τ ≠ 0 → ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (T f : E7 → Alt 4)
      (df : E7 → Alt 5), AdmissibleBg c₀ C₀ α bg →
      holderENormOn 0 α (ball 0 c₀) (fun p => τ⁻¹ • sdoRatB44 (atPoint (k := 3) bg p)
          (T p + τ • Theta (atPoint (k := 3) bg p)) (f p) +
        (-τ⁻¹) • sdoRatB35 (atPoint (k := 3) bg p) (atPoint (k := 3) bg p) (df p)) ≤
        ENNReal.ofReal K * (ENNReal.ofReal |τ|⁻¹ * holderENormOn 0 α (ball 0 c₀) df +
          holderENormOn 0 α (ball 0 c₀) f +
          ENNReal.ofReal |τ|⁻¹ * holderENormOn 0 α (ball 0 c₀) T * holderENormOn 0 α (ball 0 c₀) f) := by
  obtain ⟨K1, hK10, hK1⟩ := hd_chartBil (c₀ := c₀) (C₀ := C₀) (α := α) hc₀ hα1
  obtain ⟨K2, hK20, hK2⟩ := hd_chartOp (c₀ := c₀) (C₀ := C₀) (α := α) hc₀ hα1 ghDir
    (gh_contDiffOn_Dir.of_le (by simp))
  obtain ⟨K3, hK30, hK3⟩ := hd_chartOp (c₀ := c₀) (C₀ := C₀) (α := α) hc₀ hα1 hd_n1Op
    (hd_contDiffOn_n1Op.of_le (by simp))
  refine ⟨K1 + K2 + K3, by positivity, ?_⟩
  intro τ hτ bg T f df hbg
  set s := ball (0 : E7) c₀ with hs
  have hτa : 0 < |τ| := abs_pos.2 hτ
  have hτn : ‖τ⁻¹‖ₑ = ENNReal.ofReal |τ|⁻¹ := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_inv]
  have hτn' : ‖-τ⁻¹‖ₑ = ENNReal.ofReal |τ|⁻¹ := by
    rw [← ofReal_norm, norm_neg, Real.norm_eq_abs, abs_inv]
  have hττ : ENNReal.ofReal |τ|⁻¹ * ENNReal.ofReal |τ| = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hτa.le), inv_mul_cancel₀ hτa.ne', ENNReal.ofReal_one]
  -- the two pieces
  set P1 : E7 → Alt 1 := fun p => sdoRatB44 (atPoint (k := 3) bg p)
    (T p + τ • Theta (atPoint (k := 3) bg p)) (f p) with hP1
  set P2 : E7 → Alt 1 := fun p => sdoRatB35 (atPoint (k := 3) bg p) (atPoint (k := 3) bg p) (df p) with hP2
  have hP1e : P1 = fun p => hdB (atPoint (k := 3) bg p) (T p) (f p) +
      τ • ghDir (atPoint (k := 3) bg p) (f p) := by
    funext p
    simp only [hP1]
    rw [hd_rat44_eq, hd_hdB_add_psi, hd_hdB_smul_psi, gh_Dir_eq, ghDirW_apply]
    rfl
  have hP1b : holderENormOn 0 α s P1 ≤ ENNReal.ofReal K1 * holderENormOn 0 α s T * holderENormOn 0 α s f +
      ENNReal.ofReal |τ| * (ENNReal.ofReal K2 * holderENormOn 0 α s f) := by
    rw [hP1e]
    have hA := hK1 bg T f hbg
    have hB := hK2 bg f hbg
    have hadd := holderENormOn_add_le_of 0 α s (fun p => hdB (atPoint (k := 3) bg p) (T p) (f p))
      (fun p => τ • ghDir (atPoint (k := 3) bg p) (f p))
      (fun i hi x _ => by
        obtain rfl : i = 0 := Nat.le_zero.1 hi
        exact iteratedFDeriv_zero_add _ _ 0 le_rfl x (mem_univ x))
    have hsm : holderENormOn 0 α s (fun p => τ • ghDir (atPoint (k := 3) bg p) (f p)) =
        ‖τ‖ₑ * holderENormOn 0 α s (fun p => ghDir (atPoint (k := 3) bg p) (f p)) :=
      holderENormOn_smul_of 0 α s τ (fun p => ghDir (atPoint (k := 3) bg p) (f p))
        (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
    have hτn2 : ‖τ‖ₑ = ENNReal.ofReal |τ| := by rw [← ofReal_norm, Real.norm_eq_abs]
    refine (le_of_eq (by rfl)).trans (hadd.trans ?_)
    refine add_le_add hA ?_
    show holderENormOn 0 α s (fun p => τ • ghDir (atPoint (k := 3) bg p) (f p)) ≤ _
    rw [hsm, hτn2]
    exact mul_le_mul' le_rfl hB
  have hP2b : holderENormOn 0 α s P2 ≤ ENNReal.ofReal K3 * holderENormOn 0 α s df := by
    have hB := hK3 bg df hbg
    have hcongr : holderENormOn 0 α s P2 = holderENormOn 0 α s (fun p => hd_n1Op (atPoint (k := 3) bg p) (df p)) :=
      gh_h0_congr α s (fun p _ => (hd_n1Op_apply _ _).symm)
    rw [hcongr]; exact hB
  have hfun : (fun p => τ⁻¹ • sdoRatB44 (atPoint (k := 3) bg p)
          (T p + τ • Theta (atPoint (k := 3) bg p)) (f p) +
        (-τ⁻¹) • sdoRatB35 (atPoint (k := 3) bg p) (atPoint (k := 3) bg p) (df p)) =
      (τ⁻¹ • P1) + ((-τ⁻¹) • P2) := rfl
  rw [hfun]
  have hadd2 := holderENormOn_add_le_of 0 α s (τ⁻¹ • P1) ((-τ⁻¹) • P2)
    (fun i hi x _ => by
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      exact iteratedFDeriv_zero_add _ _ 0 le_rfl x (mem_univ x))
  have e1 := holderENormOn_smul_of 0 α s τ⁻¹ P1
    (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
  have e2 := holderENormOn_smul_of 0 α s (-τ⁻¹) P2
    (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
  rw [e1, hτn] at hadd2
  rw [e2, hτn'] at hadd2
  refine hadd2.trans ?_
  set Hd := holderENormOn 0 α s df
  set Hf := holderENormOn 0 α s f
  set HT := holderENormOn 0 α s T
  have hτK : ENNReal.ofReal |τ|⁻¹ * (ENNReal.ofReal |τ| * (ENNReal.ofReal K2 * Hf)) =
      ENNReal.ofReal K2 * Hf := by
    rw [← mul_assoc, hττ, one_mul]
  calc ENNReal.ofReal |τ|⁻¹ * holderENormOn 0 α s P1 + ENNReal.ofReal |τ|⁻¹ * holderENormOn 0 α s P2
      ≤ ENNReal.ofReal |τ|⁻¹ * (ENNReal.ofReal K1 * HT * Hf +
          ENNReal.ofReal |τ| * (ENNReal.ofReal K2 * Hf)) +
        ENNReal.ofReal |τ|⁻¹ * (ENNReal.ofReal K3 * Hd) := by gcongr
    _ = ENNReal.ofReal K1 * (ENNReal.ofReal |τ|⁻¹ * HT * Hf) + ENNReal.ofReal K2 * Hf +
        ENNReal.ofReal K3 * (ENNReal.ofReal |τ|⁻¹ * Hd) := by
        rw [mul_add, hτK]; ring
    _ ≤ ENNReal.ofReal (K1 + K2 + K3) * (ENNReal.ofReal |τ|⁻¹ * Hd + Hf + ENNReal.ofReal |τ|⁻¹ * HT * Hf) := by
        rw [ENNReal.ofReal_add (by positivity) hK30, ENNReal.ofReal_add hK10 hK20]
        set a := ENNReal.ofReal |τ|⁻¹ * Hd
        set c := ENNReal.ofReal |τ|⁻¹ * HT * Hf
        set S3 := ENNReal.ofReal K1 + ENNReal.ofReal K2 + ENNReal.ofReal K3 with hS3
        have h1 : ENNReal.ofReal K1 ≤ S3 := le_trans le_self_add le_self_add
        have h2 : ENNReal.ofReal K2 ≤ S3 := le_trans le_add_self le_self_add
        have h3 : ENNReal.ofReal K3 ≤ S3 := le_add_self
        calc ENNReal.ofReal K1 * c + ENNReal.ofReal K2 * Hf + ENNReal.ofReal K3 * a
            ≤ S3 * c + S3 * Hf + S3 * a := by gcongr
          _ = S3 * (a + Hf + c) := by ring

end Existence
end EinsteinSmallDiameter
