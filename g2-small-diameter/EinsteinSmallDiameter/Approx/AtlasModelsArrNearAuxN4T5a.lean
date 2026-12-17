import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4Defs

/-!
# `arrN_GE`, term (e), helpers

* `n4e_framed`: `nxFramed φ_ext⁰ = a∧Ĵ₀ + Σ_F (1 − w_F) V̂_F` (copy of `ExtJet.framed_phiExt` with `c_F := 1`).
* `n4e_invnorm`: `‖D^m (η ↦ ‖η.2‖⁻¹)(η)‖ ≤ C ‖η.2‖^{-1-m}` (`m ≤ 3`), by rescaling to the unit sphere.
* `n4e_JB_rescale`: a jet bound at scale `L` is one at any smaller scale `s`.
-/

open scoped ContDiff Manifold
open Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN4

open Construction Existence Nil AHEndModel Models EndDefs ExtJet GaugeExtX

theorem n4e_framed (P : Params) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)) (n₀ : E3) (η : NX) :
    nxFramed P n₀ (phiExt0NX P Fm Ah) η =
      ContinuousAlternatingMap.wedge (k := 1) (l := 2)
        (nxFramed P n₀ (fun p => ofS (Ah p) - thetaLinNX P p) η)
        (-(ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 0 η)) (ofS (chartCoframe P Fm n₀ 5 η))) -
          ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 1 η)) (ofS (chartCoframe P Fm n₀ 3 η)) +
          ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 2 η)) (ofS (chartCoframe P Fm n₀ 4 η))) +
      ((1 - wA P Fm Fam.F0 (nxPt P n₀ η).2) •
          ContinuousAlternatingMap.wedge (k := 1) (l := 2) (ofS (chartCoframe P Fm n₀ 0 η))
            (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 1 η)) (ofS (chartCoframe P Fm n₀ 2 η))) +
        (1 - wA P Fm Fam.F3 (nxPt P n₀ η).2) •
          ContinuousAlternatingMap.wedge (k := 1) (l := 2) (ofS (chartCoframe P Fm n₀ 0 η))
            (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 3 η)) (ofS (chartCoframe P Fm n₀ 4 η))) +
        (1 - wA P Fm Fam.F1 (nxPt P n₀ η).2) •
          ContinuousAlternatingMap.wedge (k := 1) (l := 2) (ofS (chartCoframe P Fm n₀ 2 η))
            (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 3 η)) (ofS (chartCoframe P Fm n₀ 5 η))) +
        (1 - wA P Fm Fam.F2 (nxPt P n₀ η).2) •
          ContinuousAlternatingMap.wedge (k := 1) (l := 2) (ofS (chartCoframe P Fm n₀ 1 η))
            (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 4 η)) (ofS (chartCoframe P Fm n₀ 5 η)))) := by
  have hJ := framed_pullJ0 P Fm n₀ η
  have h0 := framed_pull3 P Fm n₀ 0 1 2 η
  have h3 := framed_pull3 P Fm n₀ 0 3 4 η
  have h1 := framed_pull3 P Fm n₀ 2 3 5 η
  have h2 := framed_pull3 P Fm n₀ 1 4 5 η
  rw [← hJ, ← h0, ← h3, ← h1, ← h2]
  have hw := ContinuousAlternatingMap.wedge_compContinuousLinearMap (nxFrameL P n₀)
    (ofS (Ah (nxPt P n₀ η)) - thetaLinNX P (nxPt P n₀ η)) (nxPullB P Fm (baseJ0 P) (nxPt P n₀ η))
  have e0 : nxPullB P Fm (baseV P Fam.F0) = nxPullB P Fm (baseE3 P 0 1 2) := rfl
  have e3 : nxPullB P Fm (baseV P Fam.F3) = nxPullB P Fm (baseE3 P 0 3 4) := rfl
  have e1 : nxPullB P Fm (baseV P Fam.F1) = nxPullB P Fm (baseE3 P 2 3 5) := rfl
  have e2 : nxPullB P Fm (baseV P Fam.F2) = nxPullB P Fm (baseE3 P 1 4 5) := rfl
  unfold phiExt0NX
  simp only [e0, e3, e1, e2]
  unfold nxFramed
  rw [hw]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply]

/-- Jets of `‖·‖⁻¹` on the unit sphere of `E3`. -/
theorem n4e_sphere_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ sphere (0 : E3) 1, ∀ i ≤ 3,
    ‖iteratedFDeriv ℝ i (fun y : E3 ↦ ‖y‖⁻¹) y‖ ≤ C := by
  have hP : IsOpen {y : E3 | y ≠ 0} := isOpen_ne
  have hsm : ContDiffOn ℝ 3 (fun y : E3 ↦ ‖y‖⁻¹) {y : E3 | y ≠ 0} := fun y hy ↦ by
    have hne : y ≠ 0 := hy
    have hn : ContDiffAt ℝ 3 (fun y : E3 ↦ ‖y‖) y := contDiffAt_norm ℝ hne
    exact (hn.inv (norm_ne_zero_iff.2 hne)).contDiffWithinAt
  have hK : sphere (0 : E3) 1 ⊆ {y : E3 | y ≠ 0} := fun y hy ↦ by
    intro h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hy; norm_num at hy
  exact ShellReduceAux.exists_jet_bound hP hsm (isCompact_sphere 0 1) hK

theorem n4e_invnorm : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : NX, η.2 ≠ 0 → ∀ m ≤ 3,
    ‖iteratedFDeriv ℝ m (fun η : NX ↦ ‖η.2‖⁻¹) η‖ ≤ C * ‖η.2‖⁻¹ ^ (m + 1) := by
  obtain ⟨C, hC0, hC⟩ := n4e_sphere_bound
  refine ⟨C, hC0, fun η hη m hm ↦ ?_⟩
  set t := ‖η.2‖ with ht
  have ht0 : 0 < t := norm_pos_iff.2 hη
  set L : NX →L[ℝ] E3 := t⁻¹ • ContinuousLinearMap.snd ℝ E3 E3 with hL
  have hLx : ∀ x : NX, L x = t⁻¹ • x.2 := fun x ↦ rfl
  have hfun : (fun x : NX ↦ ‖x.2‖⁻¹) = fun x ↦ t⁻¹ • ((fun y : E3 ↦ ‖y‖⁻¹) ∘ L) x := by
    funext x
    simp only [Function.comp, hLx, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht0, smul_eq_mul]
    rcases eq_or_ne ‖x.2‖ 0 with h | h
    · rw [h]; simp
    · field_simp
  have hLη : L η ∈ sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, hLx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ht0.ne']
  have hLne : L η ≠ 0 := by
    intro h; rw [mem_sphere_zero_iff_norm, h, norm_zero] at hLη; norm_num at hLη
  have hgat : ContDiffAt ℝ m (fun y : E3 ↦ ‖y‖⁻¹) (L η) :=
    ((contDiffAt_norm ℝ hLne).inv (norm_ne_zero_iff.2 hLne))
  have hcomp : ContDiffAt ℝ m ((fun y : E3 ↦ ‖y‖⁻¹) ∘ L) η := hgat.comp η L.contDiff.contDiffAt
  rw [hfun, iteratedFDeriv_const_smul_apply' hcomp]
  -- composition with `L` on the right, locally
  have hU : IsOpen (L ⁻¹' {y : E3 | y ≠ 0}) := isOpen_ne.preimage L.continuous
  have hηU : η ∈ L ⁻¹' {y : E3 | y ≠ 0} := hLne
  have hsm : ContDiffOn ℝ m (fun y : E3 ↦ ‖y‖⁻¹) {y : E3 | y ≠ 0} := fun y hy ↦ by
    have hne : y ≠ 0 := hy
    exact ((contDiffAt_norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).contDiffWithinAt
  have hw := L.iteratedFDerivWithin_comp_right hsm isOpen_ne.uniqueDiffOn hU.uniqueDiffOn hηU (i := m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen m hU hηU, iteratedFDerivWithin_of_isOpen m isOpen_ne hLne] at hw
  rw [hw, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht0]
  have hLn : ‖L‖ ≤ t⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 ht0.le) fun x ↦ ?_
    rw [hLx, norm_smul, norm_inv, norm_norm]
    gcongr
    exact norm_snd_le x
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ m (fun y : E3 ↦ ‖y‖⁻¹) (L η)) (fun _ : Fin m ↦ L)
  have hprod : ∏ _i : Fin m, ‖L‖ ≤ t⁻¹ ^ m := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hLn m
  have h2 := hC (L η) hLη m hm
  calc t⁻¹ * ‖(iteratedFDeriv ℝ m (fun y : E3 ↦ ‖y‖⁻¹) (L η)).compContinuousLinearMap fun _ ↦ L‖
      ≤ t⁻¹ * (C * t⁻¹ ^ m) := by
        gcongr
        exact h1.trans (mul_le_mul h2 hprod (by positivity) hC0)
    _ = C * t⁻¹ ^ (m + 1) := by ring

theorem n4e_JB_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {U : Set NX} {ξ : NX}
    {L s B : ℝ} {f : NX → E} (h : JB k U ξ L B f) (hs : 0 < s) (hsL : s ≤ L) (hB : 0 ≤ B) : JB k U ξ s B f := by
  refine ⟨h.1, fun m hm ↦ (h.2 m hm).trans ?_⟩
  gcongr
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hs.le hsL m)

theorem n4e_xtOf_norm (x : E3) : ‖xtOf (fun i ↦ x i)‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [xtOf, Fin.sum_univ_three]
  ring

end ArrNearN4
end Approx
end EinsteinSmallDiameter
