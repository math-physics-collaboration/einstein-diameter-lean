import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import EinsteinSmallDiameter.Approx.RminLip7
import EinsteinSmallDiameter.Approx.BulkTorsionFrame
import TauCeti.Geometry.Manifold.IntegralCurve.BoundedSpeed

open scoped ContDiff Manifold
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem abx_cofr_hLift (I : ConstructionInput) (w : E6) (p : BulkCover I.D) :
    cofr I p (hLift I w p) = E7.ofFun (Fin.cons 0 (fun a : Fin 6 => w a)) := by
  obtain ⟨B, hB⟩ := bt_cofr_iso_aux I p
  have hinv : (cofr I p).IsInvertible := ⟨B, hB⟩
  exact ((hinv.inverse_apply_eq (x := hLift I w p)
    (y := E7.ofFun (Fin.cons 0 (fun a : Fin 6 => w a)))).1 rfl).symm

theorem abx_eLin_projD_hLift (I : ConstructionInput) (w : E6) (p : BulkCover I.D) (a : Fin 6) :
    eLin I.P (bulkProj I.D p) a (projD I p (hLift I w p)) = w a := by
  rw [← covAlt_succ, ← coord_cofr, abx_cofr_hLift]
  simp

theorem abx_projD_hLift (I : ConstructionInput) (w : E6) (p : BulkCover I.D) :
    projD I p (hLift I w p) = ∑ a : Fin 6, w a • frameVec I.P (bulkProj I.D p) a := by
  have h : ∀ i, eLin I.P (bulkProj I.D p) i
      (projD I p (hLift I w p) - ∑ a : Fin 6, w a • frameVec I.P (bulkProj I.D p) a) = 0 := by
    intro i
    rw [map_sub, map_sum, abx_eLin_projD_hLift]
    simp [eLin_frameVec]
  exact sub_eq_zero.1 (bt_eLin_inj I.P _ _ h)

theorem abx_coord_mfderiv (I : ConstructionInput) (p : BulkCover I.D) (v : E7) (i : Fin 6) :
    mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => toE6 (bulkProj I.D q) i) p v = projD I p v i := by
  set f : H → ℝ := fun y => toE6 y i with hf
  have hfe : f ∘ toE6.symm = fun z : E6 => z i := by funext z; simp [hf]
  have hfs : ContDiffAt ℝ ∞ (f ∘ toE6.symm) (toE6 (bulkProj I.D p)) := by
    rw [hfe]; exact (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).contDiff.contDiffAt
  obtain ⟨hmd, hmf⟩ := bt_mdiff_flat f _ hfs
  have hπ : MDifferentiableAt 𝓘₇ 𝓘(ℝ, E6) (bulkProj I.D) p :=
    (bt_bulkProj_smooth I.D).mdifferentiableAt (by simp)
  have hcomp := congrArg (fun L => L v)
    (mfderiv_comp (I := 𝓘₇) (I' := 𝓘(ℝ, E6)) (I'' := 𝓘(ℝ, ℝ)) p hmd hπ)
  refine hcomp.trans ((hmf _).trans ?_)
  show dH f (bulkProj I.D p) (projD I p v) = _
  simp only [dH, hfe]
  exact (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).fderiv ▸ rfl


theorem abx_coord_deriv (I : ConstructionInput) (w : E6) {γ : ℝ → BulkCover I.D} {J : Set ℝ}
    (hJ : IsOpen J) (hγ : IsMIntegralCurveOn (I := 𝓘₇) γ (fun q => (hLift I w q : TangentSpace 𝓘₇ q)) J)
    {t : ℝ} (ht : t ∈ J) (i : Fin 6) :
    HasDerivAt (fun s => toE6 (bulkProj I.D (γ s)) i)
      ((∑ a : Fin 6, w a • frameVec I.P (bulkProj I.D (γ t)) a) i) t := by
  have hg : MDifferentiableAt 𝓘₇ 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => toE6 (bulkProj I.D q) i) (γ t) := by
    have h1 : ContMDiff 𝓘₇ 𝓘(ℝ, E6) ∞ (fun q : BulkCover I.D => toE6 (bulkProj I.D q)) :=
      contMDiff_toE6.comp (bt_bulkProj_smooth I.D)
    have h2 : ContMDiff 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) ∞ (fun z : E6 => z i) :=
      (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).contDiff.contMDiff
    exact (h2.comp h1 (γ t)).mdifferentiableAt (by simp)
  have hγ' := (hγ t ht).hasMFDerivAt (hJ.mem_nhds ht)
  have h := TauCeti.Manifold.hasDerivAt_comp_curve hg hγ'
  have e : mvfderiv 𝓘₇ (fun q : BulkCover I.D => toE6 (bulkProj I.D q) i) (γ t) (hLift I w (γ t)) =
      (∑ a : Fin 6, w a • frameVec I.P (bulkProj I.D (γ t)) a) i := by
    rw [← abx_projD_hLift]
    exact abx_coord_mfderiv I (γ t) _ i
  rw [e] at h
  exact h


theorem abx_u_hasDerivAt (I : ConstructionInput) (w : E6) {γ : ℝ → BulkCover I.D} {J : Set ℝ}
    (hJ : IsOpen J) (hγ : IsMIntegralCurveOn (I := 𝓘₇) γ (fun q => (hLift I w q : TangentSpace 𝓘₇ q)) J)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => toE6 (bulkProj I.D (γ s)))
      (∑ a : Fin 6, w a • frameVec I.P (bulkProj I.D (γ t)) a) t := by
  have h1 : HasDerivAt (fun s => fun i : Fin 6 => toE6 (bulkProj I.D (γ s)) i)
      (fun i => (∑ a : Fin 6, w a • frameVec I.P (bulkProj I.D (γ t)) a) i) t :=
    hasDerivAt_pi.2 fun i => abx_coord_deriv I w hJ hγ ht i
  exact (EuclideanSpace.equiv (Fin 6) ℝ).symm.hasFDerivAt.comp_hasDerivAt t h1

theorem abx_frame_bound (P : Params) (y : H) (a : Fin 6) :
    ‖frameVec P y a‖ ≤ (P.LT⁻¹ + P.L2⁻¹ + P.L3⁻¹) * (1 + 2 * ‖toE6 y‖) := by
  have hT : 0 < P.LT⁻¹ := inv_pos.2 P.LT_pos
  have h2 : 0 < P.L2⁻¹ := inv_pos.2 P.L2_pos
  have h3 : 0 < P.L3⁻¹ := inv_pos.2 P.L3_pos
  have b : ∀ i : Fin 6, |toE6 y i| ≤ ‖toE6 y‖ := fun i => by simpa using PiLp.norm_apply_le (toE6 y) i
  have n0 := norm_nonneg (toE6 y)
  have y2 : |y.y2| ≤ ‖toE6 y‖ := by simpa using b 1
  have y3 : |y.y3| ≤ ‖toE6 y‖ := by simpa using b 2
  have y4 : |y.y4| ≤ ‖toE6 y‖ := by simpa using b 3
  have key1 : ∀ (c : ℝ) (i : Fin 6), ‖c • (EuclideanSpace.single i (1 : ℝ) : E6)‖ = |c| := by
    intro c i; rw [norm_smul]; simp
  have key2 : ∀ (c t : ℝ) (i j : Fin 6),
      ‖c • ((EuclideanSpace.single i (1 : ℝ) : E6) + t • EuclideanSpace.single j 1)‖ ≤ |c| * (1 + |t|) := by
    intro c t i j
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    refine (norm_add_le _ _).trans ?_
    simp [norm_smul]
  have key3 : ∀ (c t s : ℝ) (i j k : Fin 6),
      ‖c • ((EuclideanSpace.single i (1 : ℝ) : E6) + t • EuclideanSpace.single j 1 + s • EuclideanSpace.single k 1)‖
        ≤ |c| * (1 + |t| + |s|) := by
    intro c t s i j k
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) ?_ <;> simp [norm_smul]
  have a1 := abs_of_pos hT
  have a2 := abs_of_pos h2
  have a3 := abs_of_pos h3
  fin_cases a
  · have := key1 P.LT⁻¹ 0
    show ‖P.LT⁻¹ • (EuclideanSpace.single 0 (1:ℝ) : E6)‖ ≤ _
    rw [this, a1]; nlinarith
  · have := key1 P.L2⁻¹ 1
    show ‖P.L2⁻¹ • (EuclideanSpace.single 1 (1:ℝ) : E6)‖ ≤ _
    rw [this, a2]; nlinarith
  · have := key2 P.L3⁻¹ y.y2 2 0
    show ‖P.L3⁻¹ • ((EuclideanSpace.single 2 (1:ℝ) : E6) + y.y2 • EuclideanSpace.single 0 1)‖ ≤ _
    rw [a3] at this
    nlinarith [mul_le_mul_of_nonneg_left y2 h3.le]
  · have := key2 P.L2⁻¹ y.y3 3 5
    show ‖P.L2⁻¹ • ((EuclideanSpace.single 3 (1:ℝ) : E6) + y.y3 • EuclideanSpace.single 5 1)‖ ≤ _
    rw [a2] at this
    nlinarith [mul_le_mul_of_nonneg_left y3 h2.le]
  · have := key3 P.L3⁻¹ y.y4 y.y2 4 0 5
    show ‖P.L3⁻¹ • ((EuclideanSpace.single 4 (1:ℝ) : E6) + y.y4 • EuclideanSpace.single 0 1 +
      y.y2 • EuclideanSpace.single 5 1)‖ ≤ _
    rw [a3] at this
    nlinarith [mul_le_mul_of_nonneg_left y2 h3.le, mul_le_mul_of_nonneg_left y4 h3.le]
  · have := key1 P.LT⁻¹ 5
    show ‖P.LT⁻¹ • (EuclideanSpace.single 5 (1:ℝ) : E6)‖ ≤ _
    rw [this, a1]; nlinarith
end Approx
end EinsteinSmallDiameter
