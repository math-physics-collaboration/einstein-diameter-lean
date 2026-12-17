import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB
import EinsteinSmallDiameter.Approx.CoreCorrectionAuxC
import EinsteinSmallDiameter.Existence.CorePhiNAlgebra

/-!
# Core-cover computations for `phi1Of_d`: Leibniz rule for `1 ∧ 2` forms, `d` of the `λ`, `Y`-pull-backs,
and the pointwise exterior algebra.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence

variable (P : Params) (AH : AtiyahHitchinData)

theorem ccC_wedge_pt {k l : ℕ} (φ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ k)
    (ψ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ l) (q : CoreCover P AH) (v : Fin (k + l) → E7) :
    (TauCeti.RoughForm.wedge φ ψ q) v = (ContinuousAlternatingMap.wedge (atPoint φ q) (atPoint ψ q)) v := by
  rw [TauCeti.RoughForm.wedge_def, TauCeti.RoughForm.wedgeWith_apply']
  rfl

theorem ccC_d_wedge12 {α : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 1}
    {β : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 2}
    (hα : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ α) (hβ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ β) (q : CoreCover P AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α β : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3)) q =
      ContinuousAlternatingMap.wedge (k := 2) (l := 2) (atPoint (k := 2) (TauCeti.mextDeriv α) q) (atPoint β q)
      - ContinuousAlternatingMap.wedge (k := 1) (l := 3) (atPoint α q) (atPoint (k := 3) (TauCeti.mextDeriv β) q) := by
  ext v
  have := TauCeti.SmoothForm.mextDeriv_wedge_apply (I := 𝓘(ℝ, E7))
    (⟨α, TauCeti.IsSmoothForm.mem_smoothBundleForms hα⟩ : TauCeti.SmoothForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 1)
    (⟨β, TauCeti.IsSmoothForm.mem_smoothBundleForms hβ⟩ : TauCeti.SmoothForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 2) q v
  simp only at this
  rw [ContinuousAlternatingMap.sub_apply]
  have h2 : atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α β : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3)) q v =
    TauCeti.mextDeriv (TauCeti.RoughForm.wedge α β : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) q v := rfl
  rw [h2, this, pow_one, neg_one_smul, ← sub_eq_add_neg]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine (ccC_wedge_pt P AH _ _ q _).trans ?_
    congr 1
  · refine (ccC_wedge_pt P AH _ _ q _).trans ?_
    congr 1

theorem ccC_d_wedge11 {α β : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 1}
    (hα : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ α) (hβ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ β) (q : CoreCover P AH) :
    atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α β : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 2)) q =
      ContinuousAlternatingMap.wedge (k := 2) (l := 1) (atPoint (k := 2) (TauCeti.mextDeriv α) q) (atPoint β q)
      - ContinuousAlternatingMap.wedge (k := 1) (l := 2) (atPoint α q) (atPoint (k := 2) (TauCeti.mextDeriv β) q) := by
  ext v
  have := TauCeti.SmoothForm.mextDeriv_wedge_apply (I := 𝓘(ℝ, E7))
    (⟨α, TauCeti.IsSmoothForm.mem_smoothBundleForms hα⟩ : TauCeti.SmoothForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 1)
    (⟨β, TauCeti.IsSmoothForm.mem_smoothBundleForms hβ⟩ : TauCeti.SmoothForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 1) q v
  simp only at this
  rw [ContinuousAlternatingMap.sub_apply]
  have h2 : atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α β : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 2)) q v =
    TauCeti.mextDeriv (TauCeti.RoughForm.wedge α β : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 2) q v := rfl
  rw [h2, this, pow_one, neg_one_smul, ← sub_eq_add_neg]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine (ccC_wedge_pt P AH _ _ q _).trans ?_
    congr 1
  · refine (ccC_wedge_pt P AH _ _ q _).trans ?_
    congr 1

theorem ccC_d_wedge12_closed {α : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 1}
    {β : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 2}
    (hα : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ α) (hβ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ β)
    (hdβ : TauCeti.mextDeriv β = 0) (q : CoreCover P AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α β : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3)) q =
      ContinuousAlternatingMap.wedge (k := 2) (l := 2) (atPoint (k := 2) (TauCeti.mextDeriv α) q) (atPoint β q) := by
  rw [ccC_d_wedge12 P AH hα hβ q, hdβ]
  have : atPoint (k := 3) (0 : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) q = 0 := rfl
  rw [this, ContinuousAlternatingMap.wedge_zero_right, sub_zero]

/-- additivity of `d` at a point -/
theorem ccC_d_add {k : ℕ} {a b : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ k}
    (ha : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ a) (hb : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ b) (q : CoreCover P AH) :
    atPoint (k := k + 1) (TauCeti.mextDeriv (fun y => a y + b y)) q =
      atPoint (k := k + 1) (TauCeti.mextDeriv a) q + atPoint (k := k + 1) (TauCeti.mextDeriv b) q := by
  have hd1 := ((ha.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffWithinAt_inChartAt_self q).differentiableWithinAt (by simp)
  have hd2 := ((hb.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffWithinAt_inChartAt_self q).differentiableWithinAt (by simp)
  exact TauCeti.mextDeriv_add (φ := a) (η := b) (x := q) hd1 hd2

/-- `d` of a scalar multiple at a point -/
theorem ccC_d_smul {k : ℕ} (c : ℝ) (a : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ k) (q : CoreCover P AH) :
    atPoint (k := k + 1) (TauCeti.mextDeriv (c • a)) q = c • atPoint (k := k + 1) (TauCeti.mextDeriv a) q := by
  rw [TauCeti.mextDeriv_smul]; rfl

section Alg
variable (a b : Alt 1)

theorem ccC_Z1 : ContinuousAlternatingMap.wedge (k := 1) (l := 2) b (ContinuousAlternatingMap.wedge (k := 1) (l := 1) a b) = 0 := by
  ext v
  rw [Existence.wedge12_apply]
  have h0 : (0 : Alt 3) v = 0 := rfl
  rw [h0]
  simp only [ContinuousAlternatingMap.wedge_apply_one_one]
  ring

theorem ccC_Z2 : ContinuousAlternatingMap.wedge (k := 2) (l := 1) (ContinuousAlternatingMap.wedge (k := 1) (l := 1) a b) a = 0 := by
  ext v
  rw [ContinuousAlternatingMap.wedge_comm, Existence.wedge12_apply]
  have h0 : (0 : Alt 3) v = 0 := rfl
  rw [h0]
  simp only [ContinuousAlternatingMap.wedge_apply_one_one, smul_eq_mul]
  ring

theorem ccC_Z3 : ContinuousAlternatingMap.wedge (k := 2) (l := 2) (ContinuousAlternatingMap.wedge (k := 1) (l := 1) a b)
    (ContinuousAlternatingMap.wedge (k := 1) (l := 1) a b) = 0 := by
  ext v
  refine (ContinuousAlternatingMap.wedge_assoc a b (ContinuousAlternatingMap.wedge (k := 1) (l := 1) a b) v).trans ?_
  rw [ccC_Z1]
  simp

theorem ccC_comm22 (x y : Alt 2) :
    ContinuousAlternatingMap.wedge (k := 2) (l := 2) x y = ContinuousAlternatingMap.wedge (k := 2) (l := 2) y x := by
  ext v
  rw [ContinuousAlternatingMap.wedge_comm]
  norm_num

end Alg


/-- `d λ¹ = 0` on the core cover. -/
theorem ccC_dL1 : TauCeti.mextDeriv (LamC P AH 1) = 0 :=
  TauCeti.IsSmoothForm.mextDeriv_mpullback_eq_zero ((lamN_smooth P 1).of_le (by simp)) (cc_dlamN1 P)
    ((cc_contMDiff_pi1 P AH).of_le (by simp))

theorem ccC_dL2 : TauCeti.mextDeriv (LamC P AH 2) = 0 :=
  TauCeti.IsSmoothForm.mextDeriv_mpullback_eq_zero ((lamN_smooth P 2).of_le (by simp)) (cc_dlamN2 P)
    ((cc_contMDiff_pi1 P AH).of_le (by simp))

theorem ccC_dL0 : TauCeti.mextDeriv (LamC P AH 0) =
    (-2 * Scales.mt P) • (TauCeti.RoughForm.wedge (LamC P AH 1) (LamC P AH 2) :
      TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 2) := by
  have h := TauCeti.mpullback_mextDeriv (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E3))
    ((cc_contMDiff_pi1 P AH).of_le (by simp))
    ((TauCeti.isSmoothBundleForm_def 1 (lamN P 0)).mpr ((lamN_smooth P 0).of_le (by simp)).contMDiff)
  unfold LamC
  rw [← h, cc_dlamN0, TauCeti.mpullback_smul, TauCeti.mpullback_wedge]

theorem ccC_dYFC {k : ℕ} {om : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ k}
    (hom : TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ om) :
    TauCeti.mextDeriv (YFC P AH om) = YFC P AH (TauCeti.mextDeriv om) := by
  unfold YFC
  exact (TauCeti.mpullback_mextDeriv (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E4))
    ((cc_contMDiff_pi2 P AH).of_le (by simp))
    ((TauCeti.isSmoothBundleForm_def 1 om).mpr (hom.of_le (by simp)).contMDiff)).symm

theorem ccC_dW (i : Fin 3) : TauCeti.mextDeriv (YFC P AH (AH.W i).val) = 0 := by
  unfold YFC
  refine TauCeti.IsSmoothForm.mextDeriv_mpullback_eq_zero ((AH.W i).isSmoothForm.of_le (by simp)) ?_
    ((cc_contMDiff_pi2 P AH).of_le (by simp))
  have := AH.W_closed i
  simpa using congrArg Subtype.val this

/-- `Wc i` as a rough form. -/
noncomputable def WcR (i : Fin 3) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 2 :=
  P.gs ^ 2 • YFC P AH (AH.W i).val

theorem ccC_phiProd_eq :
    phiProd P AH = (TauCeti.RoughForm.wedge (LamC P AH 0) (TauCeti.RoughForm.wedge (LamC P AH 1) (LamC P AH 2)) :
        TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) +
      (((TauCeti.RoughForm.wedge (LamC P AH 0) (WcR P AH 0) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) +
        TauCeti.RoughForm.wedge (LamC P AH 1) (WcR P AH 1)) + TauCeti.RoughForm.wedge (LamC P AH 2) (WcR P AH 2)) := by
  funext q
  simp only [phiProd, Pi.add_apply, Fin.sum_univ_three]
  rfl


theorem ccC_d_add' {k : ℕ} {a b : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ k}
    (ha : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ a) (hb : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ b) (q : CoreCover P AH) :
    atPoint (k := k + 1) (TauCeti.mextDeriv (a + b)) q =
      atPoint (k := k + 1) (TauCeti.mextDeriv a) q + atPoint (k := k + 1) (TauCeti.mextDeriv b) q :=
  ccC_d_add P AH ha hb q

theorem ccC_d_add4 {a b : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3}
    (ha : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ a) (hb : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ b) (q : CoreCover P AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (a + b)) q =
      atPoint (k := 4) (TauCeti.mextDeriv a) q + atPoint (k := 4) (TauCeti.mextDeriv b) q :=
  ccC_d_add P AH ha hb q

theorem ccC_d_smul4 (c : ℝ) (a : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) (q : CoreCover P AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (c • a)) q = c • atPoint (k := 4) (TauCeti.mextDeriv a) q :=
  ccC_d_smul P AH c a q

theorem ccC_dL_pt0 (q : CoreCover P AH) :
    atPoint (k := 2) (TauCeti.mextDeriv (LamC P AH 0)) q =
      (-2 * Scales.mt P) • ContinuousAlternatingMap.wedge (k := 1) (l := 1)
        (atPoint (LamC P AH 1) q) (atPoint (LamC P AH 2) q) := by
  rw [ccC_dL0]; rfl

theorem ccC_dL_pt1 (q : CoreCover P AH) : atPoint (k := 2) (TauCeti.mextDeriv (LamC P AH 1)) q = 0 := by
  rw [ccC_dL1]; rfl

theorem ccC_dL_pt2 (q : CoreCover P AH) : atPoint (k := 2) (TauCeti.mextDeriv (LamC P AH 2)) q = 0 := by
  rw [ccC_dL2]; rfl

theorem ccC_dWc (i : Fin 3) : TauCeti.mextDeriv (WcR P AH i) = 0 := by
  unfold WcR
  rw [TauCeti.mextDeriv_smul, ccC_dW, smul_zero]

section Main

variable {P AH}

theorem ccC_closed_L12 : TauCeti.mextDeriv (TauCeti.RoughForm.wedge (LamC P AH 1) (LamC P AH 2) :
    TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 2) = 0 := by
  funext x
  refine (ccC_d_wedge11 P AH (cc_lamC_smooth P AH 1) (cc_lamC_smooth P AH 2) x).trans ?_
  rw [ccC_dL_pt1, ccC_dL_pt2]
  simp
  rfl

theorem ccC_closed_L20 : TauCeti.mextDeriv (TauCeti.RoughForm.wedge (LamC P AH 2) (LamC P AH 0) :
    TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 2) = 0 := by
  funext x
  refine (ccC_d_wedge11 P AH (cc_lamC_smooth P AH 2) (cc_lamC_smooth P AH 0) x).trans ?_
  rw [ccC_dL_pt0, ccC_dL_pt2, ContinuousAlternatingMap.wedge_smul_right]
  have := ccC_Z1 (atPoint (LamC P AH 1) x) (atPoint (LamC P AH 2) x)
  simp only [ContinuousAlternatingMap.wedge_zero_left, zero_sub]
  rw [this]
  simp
  rfl

theorem ccC_closed_L01 : TauCeti.mextDeriv (TauCeti.RoughForm.wedge (LamC P AH 0) (LamC P AH 1) :
    TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 2) = 0 := by
  funext x
  refine (ccC_d_wedge11 P AH (cc_lamC_smooth P AH 0) (cc_lamC_smooth P AH 1) x).trans ?_
  rw [ccC_dL_pt0, ccC_dL_pt1, ContinuousAlternatingMap.wedge_smul_left]
  have := ccC_Z2 (atPoint (LamC P AH 1) x) (atPoint (LamC P AH 2) x)
  simp only [ContinuousAlternatingMap.wedge_zero_right, sub_zero]
  rw [this]
  simp
  rfl

end Main



section Pieces
variable {P AH}

theorem ccC_hA0 (q : CoreCover P AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge (LamC P AH 0)
      (TauCeti.RoughForm.wedge (LamC P AH 1) (LamC P AH 2)) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3)) q = 0 := by
  rw [ccC_d_wedge12_closed P AH (cc_lamC_smooth P AH 0) ((cc_lamC_smooth P AH 1).wedge (cc_lamC_smooth P AH 2))
    ccC_closed_L12 q, ccC_dL_pt0, ContinuousAlternatingMap.wedge_smul_left]
  exact (congrArg ((-2 * Scales.mt P) • ·) (ccC_Z3 (atPoint (LamC P AH 1) q) (atPoint (LamC P AH 2) q))).trans
    (smul_zero _)

theorem ccC_sWc (i : Fin 3) : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (WcR P AH i) :=
  (cc_yfc_smooth P AH (AH.W i).isSmoothForm).smul _

theorem ccC_hB0 (q : CoreCover P AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge (LamC P AH 0) (WcR P AH 0) :
      TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3)) q =
      (-2 * Scales.mt P) • ContinuousAlternatingMap.wedge (k := 2) (l := 2)
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (atPoint (LamC P AH 1) q) (atPoint (LamC P AH 2) q))
        (P.gs ^ 2 • atPoint (YFC P AH (AH.W 0).val) q) := by
  rw [ccC_d_wedge12_closed P AH (cc_lamC_smooth P AH 0) (ccC_sWc 0) (ccC_dWc P AH 0) q, ccC_dL_pt0,
    ContinuousAlternatingMap.wedge_smul_left]
  rfl

theorem ccC_hB1 (q : CoreCover P AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge (LamC P AH 1) (WcR P AH 1) :
      TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3)) q = 0 := by
  rw [ccC_d_wedge12_closed P AH (cc_lamC_smooth P AH 1) (ccC_sWc 1) (ccC_dWc P AH 1) q, ccC_dL_pt1,
    ContinuousAlternatingMap.wedge_zero_left]

theorem ccC_hB2 (q : CoreCover P AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge (LamC P AH 2) (WcR P AH 2) :
      TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3)) q = 0 := by
  rw [ccC_d_wedge12_closed P AH (cc_lamC_smooth P AH 2) (ccC_sWc 2) (ccC_dWc P AH 2) q, ccC_dL_pt2,
    ContinuousAlternatingMap.wedge_zero_left]

theorem ccC_hC1 {m : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 1}
    (sm : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ m) (dm : TauCeti.mextDeriv m = YFC P AH (AH.W 1).val) (q : CoreCover P AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge m
      (TauCeti.RoughForm.wedge (LamC P AH 2) (LamC P AH 0)) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3)) q =
      ContinuousAlternatingMap.wedge (k := 2) (l := 2)
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (atPoint (LamC P AH 2) q) (atPoint (LamC P AH 0) q))
        (atPoint (YFC P AH (AH.W 1).val) q) := by
  rw [ccC_d_wedge12_closed P AH sm ((cc_lamC_smooth P AH 2).wedge (cc_lamC_smooth P AH 0)) ccC_closed_L20 q, dm]
  exact ccC_comm22 _ _

theorem ccC_hC2 {m : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 1}
    (sm : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ m) (dm : TauCeti.mextDeriv m = YFC P AH (AH.W 2).val) (q : CoreCover P AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge m
      (TauCeti.RoughForm.wedge (LamC P AH 0) (LamC P AH 1)) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3)) q =
      ContinuousAlternatingMap.wedge (k := 2) (l := 2)
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (atPoint (LamC P AH 0) q) (atPoint (LamC P AH 1) q))
        (atPoint (YFC P AH (AH.W 2).val) q) := by
  rw [ccC_d_wedge12_closed P AH sm ((cc_lamC_smooth P AH 0).wedge (cc_lamC_smooth P AH 1)) ccC_closed_L01 q, dm]
  exact ccC_comm22 _ _

theorem ccC_hD {D : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3}
    (dD : TauCeti.mextDeriv D = (-1 : ℝ) • (TauCeti.RoughForm.wedge (YFC P AH (AH.W 0).val)
      (YFC P AH (AH.W 0).val) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 4)) (q : CoreCover P AH) :
    atPoint (k := 4) (TauCeti.mextDeriv D) q =
      (-1 : ℝ) • ContinuousAlternatingMap.wedge (k := 2) (l := 2) (atPoint (YFC P AH (AH.W 0).val) q)
        (atPoint (YFC P AH (AH.W 0).val) q) := by
  rw [dD]; rfl

theorem ccC_hpsi (q : CoreCover P AH) : atPoint (k := 4) (psiProd P AH) q =
      (1 / 2 : ℝ) • ContinuousAlternatingMap.wedge (k := 2) (l := 2) (P.gs ^ 2 • atPoint (YFC P AH (AH.W 0).val) q)
        (P.gs ^ 2 • atPoint (YFC P AH (AH.W 0).val) q) +
      ContinuousAlternatingMap.wedge (k := 2) (l := 2)
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (atPoint (LamC P AH 1) q) (atPoint (LamC P AH 2) q))
        (P.gs ^ 2 • atPoint (YFC P AH (AH.W 0).val) q) +
      ContinuousAlternatingMap.wedge (k := 2) (l := 2)
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (atPoint (LamC P AH 2) q) (atPoint (LamC P AH 0) q))
        (P.gs ^ 2 • atPoint (YFC P AH (AH.W 1).val) q) +
      ContinuousAlternatingMap.wedge (k := 2) (l := 2)
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (atPoint (LamC P AH 0) q) (atPoint (LamC P AH 1) q))
        (P.gs ^ 2 • atPoint (YFC P AH (AH.W 2).val) q) := rfl

end Pieces

end Approx
end EinsteinSmallDiameter
