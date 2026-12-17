import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsion
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLoc
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCut
import EinsteinSmallDiameter.Approx.Phi1RefReading
import EinsteinSmallDiameter.Approx.PointRefCharts
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTubeAux0

/-!
# Aux1 of `ShellBoundsLeavesTube`: the bulk reference charts (`sblu_bulk_ref`)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The reference chart of a centre `q` in the band, as an admissible chart of the core cover. -/
theorem sbluA_coreAdmB (I : ConstructionInput) (hr1 : I.P.r1 = I.P.LT / 4) {A₀ : ℝ}
    (hRef : ∀ (q : E3 × I.AH.Y) (s : ℝ), ShellPt I q s →
      RefPhi (phiProdX I.P I.AH) (refChart' I.P I.AH q s) s A₀)
    (q : CoreCover I.P I.AH) (s' : ℝ) (hs' : 0 < s') (hR1 : 2 * I.AH.R₁ < I.AH.r q.1.2)
    (hlo : Scales.rc I.P ≤ I.P.gs * I.AH.r q.1.2) (hhi : I.P.gs * I.AH.r q.1.2 ≤ 13 * Scales.rc I.P / 8)
    (hs'le : s' ≤ 7 / 8 * (I.P.gs * I.AH.r q.1.2)) :
    ∃ Ψc : E7 → CoreCover I.P I.AH,
      CoreAdmB I (7 * Scales.rc I.P / 8) (2 * Scales.rc I.P) Ψc s' A₀ ∧ Ψc 0 = q ∧
        (mfderiv 𝓘₇ 𝓘₇ Ψc 0).IsInvertible := by
  have hrc : 0 < Scales.rc I.P := sr_rc_pos I
  have hrc' : Scales.rc I.P = I.P.LT / 8 := rfl
  have hgs := I.P.gs_pos
  have hx0 : 0 < I.P.gs * I.AH.r q.1.2 := by linarith
  have hmax : s' ≤ max I.P.gs (I.P.gs * I.AH.r q.1.2) := le_max_of_le_right (by linarith)
  obtain ⟨h0, hsm, hinv⟩ := refChart'_props I.P I.AH q.1 hs' hmax
  have hrad := sbluA_radius I.P I.AH q.1 hs' hR1 (by linarith)
  have hmem : ∀ v ∈ ball (0 : E7) 1, refChart' I.P I.AH q.1 s' v ∈ coreCoverOpens I.P I.AH := by
    intro v hv
    show I.P.gs * I.AH.r (refChart' I.P I.AH q.1 s' v).2 < I.P.r1
    have := mul_le_mul_of_nonneg_left (hrad v hv).2.2 hgs.le
    rw [hr1]; nlinarith
  obtain ⟨Ψc, hΨcsm, hΨcval⟩ := sbluA_codRestrict (coreCoverOpens I.P I.AH) _ hsm hmem q
  have hΨ0 : (Ψc 0 : E3 × I.AH.Y) = q.1 := by
    rw [hΨcval 0 (mem_ball_self one_pos), h0]
  have hρ : ∀ v ∈ ball (0 : E7) 1, 7 / 8 * (I.P.gs * I.AH.r q.1.2) ≤ I.P.gs * I.AH.r (Ψc v).1.2 ∧
      I.P.gs * I.AH.r (Ψc v).1.2 ≤ 9 / 8 * (I.P.gs * I.AH.r q.1.2) := by
    intro v hv
    rw [hΨcval v hv]
    have := hrad v hv
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left this.2.1 hgs.le]
    · nlinarith [mul_le_mul_of_nonneg_left this.2.2 hgs.le]
  obtain ⟨hc1, hc2, hc3⟩ := hRef q.1 s' ⟨hs', by linarith, hmax⟩
  have hread : ∀ p ∈ ball (0 : E7) 1,
      chartReading Ψc (phiProd I.P I.AH) p = chartReading (refChart' I.P I.AH q.1 s') (phiProdX I.P I.AH) p := by
    intro p hp
    have hev : (Subtype.val ∘ Ψc) =ᶠ[nhds p] refChart' I.P I.AH q.1 s' := by
      filter_upwards [isOpen_ball.mem_nhds hp] with x hx
      exact hΨcval x hx
    have hd : MDifferentiableAt 𝓘₇ 𝓘₇ Ψc p := (hΨcsm.contMDiffAt (isOpen_ball.mem_nhds hp)).mdifferentiableAt (by simp)
    have hfun : (phiProd I.P I.AH : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ 3) =
        fun q' : CoreCover I.P I.AH ↦ phiProdX I.P I.AH q'.1 := funext (phiProd_eq_X I.P I.AH)
    rw [hfun]
    exact (sbluA_reading_val (coreCoverOpens I.P I.AH) (phiProdX I.P I.AH) Ψc p hd).symm.trans
      (sbluA_reading_congr hev _)
  refine ⟨Ψc, ⟨hs', hΨcsm, fun p hp ↦ ⟨?_, ?_, ?_⟩, ?_, fun p hp v ↦ ?_, fun p hp ↦ ?_⟩, Subtype.ext hΨ0, ?_⟩
  · have := (hρ p hp).1; linarith
  · have := (hρ p hp).2; linarith
  · exact le_max_of_le_right (by have := (hρ p hp).1; linarith)
  · rw [holderENormOn_congr_open 3 0 (g := fun p ↦ s'⁻¹ ^ 3 • chartReading (refChart' I.P I.AH q.1 s') (phiProdX I.P I.AH) p)
      isOpen_ball (fun p hp ↦ by simp only [hread p hp])]
    exact hc2
  · rw [hread p hp]; exact (hc3 p hp).2 v
  · rw [hread p hp]; exact (hc3 p hp).1
  · -- invertibility of the differential
    have hi := TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘₇) (n := ∞) (U := coreCoverOpens I.P I.AH) (Ψc 0)
    obtain ⟨eV, heV⟩ := hi.isInvertible_mfderiv (by simp)
    obtain ⟨eΨ, heΨ⟩ := hinv
    have hev : (Subtype.val ∘ Ψc) =ᶠ[nhds (0 : E7)] refChart' I.P I.AH q.1 s' := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (one_pos : (0:ℝ) < 1))] with x hx
      exact hΨcval x hx
    have hd : MDifferentiableAt 𝓘₇ 𝓘₇ Ψc 0 :=
      (hΨcsm.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) (0 : E7)
      ((contMDiff_subtypeVal (I := 𝓘₇) (n := ∞) (U := coreCoverOpens I.P I.AH)).mdifferentiableAt (by simp)) hd
    have e1 : mfderiv 𝓘₇ 𝓘₇ (Subtype.val ∘ Ψc) 0 = mfderiv 𝓘₇ 𝓘₇ (refChart' I.P I.AH q.1 s') 0 := hev.mfderiv_eq
    refine ⟨eΨ.trans eV.symm, ?_⟩
    ext v
    apply eV.injective
    have h2 := congrArg (fun L => L v) (hcomp.symm.trans e1)
    have h3 : eΨ v = mfderiv 𝓘₇ 𝓘₇ (refChart' I.P I.AH q.1 s') 0 v := by rw [← heΨ]; rfl
    have h4 : eV (mfderiv 𝓘₇ 𝓘₇ Ψc 0 v) = mfderiv 𝓘₇ 𝓘₇ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) (Ψc 0)
        (mfderiv 𝓘₇ 𝓘₇ Ψc 0 v) := by rw [← heV]; rfl
    have h5 : eV (eV.symm ((eΨ v : E7))) = (eΨ v : E7) := eV.apply_symm_apply _
    exact h5.trans (h3.trans (h2.symm.trans h4.symm))

/-- `sblu_bulk_ref` (the lemma of `ShellBoundsLeavesTube.lean` refers to it). -/
theorem sbluA_bulk_ref {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (A₀ N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ (p : BulkCover (Is N).D) (s : ℝ),
      Scales.rc (Is N).P ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
      rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) ≤ 13 * Scales.rc (Is N).P / 8 →
      0 < s → s ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
      ∃ (F : Fam) (Ψc : E7 → CoreCover (Is N).P (Is N).AH) (ΨB : E7 → BulkCover (Is N).D),
        CoreAdmB (Is N) (7 * Scales.rc (Is N).P / 8) (2 * Scales.rc (Is N).P) Ψc (7 * s / 8) A₀ ∧
        ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ΨB (ball 0 1) ∧ ΨB 0 = p ∧
        (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) ΨB 0).IsInvertible ∧
        ∀ v ∈ ball (0 : E7) 1, bulkMap (Is N) (ΨB v) = coreMap (Is N) F (Ψc v) := by
  obtain ⟨A₀, -, hRefAll⟩ := phiProdX_refPhi hI hY
  set δ : ℝ := 1 / (32 * (|(Is 0).AH.R₁| + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨Nε, hNε⟩ := ss_eps_le hI δ hδpos
  refine ⟨A₀, Nε, fun N hN p s hlo hhi hs hsle ↦ ?_⟩
  obtain ⟨he0, he3, heδ⟩ := hNε N hN
  have hr1 : (Is N).P.r1 = (Is N).P.LT / 4 := hI.r1_eq N
  have hbr : rBulk (Is N).D (Quotient.mk _ p) =
      rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) := rfl
  have hrc : 0 < Scales.rc (Is N).P := sr_rc_pos (Is N)
  have hrc' : Scales.rc (Is N).P = (Is N).P.LT / 8 := rfl
  have hLT := (Is N).P.LT_pos
  obtain ⟨F, q, hq, hν⟩ := (Is N).N.ν_surj (Quotient.mk _ p) (by rw [hbr, hr1]; linarith)
  have hrad : (Is N).P.gs * (Is N).AH.r q.1.2 =
      rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) := by
    rw [← hbr, ← hν]; exact ((Is N).N.ν_radius F q hq).symm
  -- the centre is far out on the end
  have hgs : (Is N).P.gs = Scales.ε (Is N).P * (Is N).P.LT := by
    unfold Scales.ε; field_simp [(Is N).P.LT_pos.ne']
  have hR1eq : (Is N).AH.R₁ = (Is 0).AH.R₁ := congrArg AtiyahHitchinData.R₁ (hY N)
  have hrq : 2 * (Is N).AH.R₁ < (Is N).AH.r q.1.2 := by
    set r := (Is N).AH.r q.1.2 with hr
    have h1 : Scales.rc (Is N).P ≤ (Is N).P.gs * r := by rw [hrad]; exact hlo
    have h2 : 1 / 8 ≤ Scales.ε (Is N).P * r := by
      rw [hgs, hrc'] at h1
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos hLT he0]
    have h3 : Scales.ε (Is N).P * r ≤ δ * r := by
      have : 0 ≤ r := by
        by_contra hneg; push Not at hneg
        nlinarith [mul_neg_of_pos_of_neg he0 hneg]
      exact mul_le_mul_of_nonneg_right heδ this
    have h4 : 1 / 8 ≤ δ * r := h2.trans h3
    rw [hδ] at h4
    have hpos : 0 < 32 * (|(Is 0).AH.R₁| + 1) := by positivity
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos] at h4
    rw [hR1eq]
    nlinarith [le_abs_self (Is 0).AH.R₁, abs_nonneg (Is 0).AH.R₁]
  have hhi' : (Is N).P.gs * (Is N).AH.r q.1.2 ≤ 13 * Scales.rc (Is N).P / 8 := by rw [hrad]; exact hhi
  have hlo' : Scales.rc (Is N).P ≤ (Is N).P.gs * (Is N).AH.r q.1.2 := by rw [hrad]; exact hlo
  obtain ⟨Ψc, hadm, hΨ0, hinv⟩ := sbluA_coreAdmB (Is N) hr1 (fun q s hs ↦ hRefAll N q s hs) q (7 * s / 8)
    (by positivity) hrq hlo' hhi' (by rw [hrad]; linarith)
  have hRrc : (Is N).P.R < Scales.rc (Is N).P / 2 := by
    have := (Is N).P.R_lt_LT; rw [hrc']; linarith
  have hR : ∀ p ∈ ball (0 : E7) 1, (Is N).P.R < (Is N).P.gs * (Is N).AH.r (Ψc p).1.2 := by
    intro v hv
    have := (hadm.2.2.1 v hv).1
    linarith
  obtain ⟨ΨB, hΨBsm, hΨB0, hΨBcomm⟩ := sblt_lift_chart (Is N) F Ψc hadm.2.1 hR p (by rw [hΨ0]; exact hν)
  refine ⟨F, Ψc, ΨB, hadm, hΨBsm, hΨB0, ?_, hΨBcomm⟩
  have h0b : (0 : E7) ∈ ball (0 : E7) 1 := mem_ball_self one_pos
  obtain ⟨eL, heL⟩ := hinv
  have hΨcloc : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ Ψc 0 :=
    TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := ball (0 : E7) 1) hadm.2.1 isOpen_ball h0b
      BoundarylessManifold.isInteriorPoint (by simp) (e := eL) heL
  have h1 : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (coreMap (Is N) F ∘ Ψc) 0 :=
    IsLocalDiffeomorphAt.comp (hf := hΨcloc) (hg := coreMap_localDiffeo (Is N) F _)
  have hev : (bulkMap (Is N) ∘ ΨB) =ᶠ[nhds (0 : E7)] (coreMap (Is N) F ∘ Ψc) := by
    filter_upwards [isOpen_ball.mem_nhds h0b] with v hv
    exact hΨBcomm v hv
  have h2 := sbluA_ild_congr h1 hev
  have hcont : ContinuousAt ΨB 0 := (hΨBsm.contMDiffAt (isOpen_ball.mem_nhds h0b)).continuousAt
  have h3 := IsLocalDiffeomorphAt.of_comp_left h2 (bulkMap_localDiffeo (Is N) (ΨB 0)) hcont
  exact h3.isInvertible_mfderiv (by simp)

end Approx
end EinsteinSmallDiameter
