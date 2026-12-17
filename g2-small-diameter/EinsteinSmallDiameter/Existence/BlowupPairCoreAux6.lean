import EinsteinSmallDiameter.Existence.BlowupCorePassing
import EinsteinSmallDiameter.Existence.BlowupPairSteps
import EinsteinSmallDiameter.Existence.PairChartNatural
import EinsteinSmallDiameter.Existence.BlowupPairCoreAux5

/-!
# Helpers of `BlowupPairCore.lean` (6): rescaling of core kernel pairs to `κ = 1`

`core_pair_rescale'` is the proof of the lemma `core_pair_rescale` (`BlowupPairSteps.lean`, same
statement); it lives here because it needs the core machinery, which imports `BlowupPairSteps`.
`lem_passing_core_pair''` (`BlowupPairCore.lean`) uses it.

Proof: `g(t, y) = (κ t, y)`, `ζV' = κ⁻¹ g^*V♭`, `ζu' = g^*u`, `V' = (ζV')♯` for `phiN`; the kernel
equation follows from `dhatComp_natural` applied twice (chart `g ∘ Φ` with `s = 1`, chart `Φ` with
`s = κ`) and `g^*phiNκ = κ³ phiN` (`bcs5_phiN_pullback`); decay by naturality and scaling of the
pointwise norm (`bfA_formNorm_natural`, `bfA_formNorm_scale`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
open Models Construction
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem cpcA_pcSharp_zero (w : Alt 3) : pcSharp w 0 = 0 := by
  unfold pcSharp; simp

/-- The dilation `g(t, y) = (κ t, y)` has invertible differential everywhere. -/
theorem cpcA_dilate_inv (Y : CoreY) {κ : ℝ} (hκ : 0 < κ) :
    ∀ q, (mfderiv 𝓘₇ 𝓘₇ (fun q : E3 × Y.ah.Y => (κ • q.1, q.2)) q).IsInvertible := by
  set g : E3 × Y.ah.Y → E3 × Y.ah.Y := fun q => (κ • q.1, q.2) with hg
  set g' : E3 × Y.ah.Y → E3 × Y.ah.Y := fun q => (κ⁻¹ • q.1, q.2) with hg'
  have hgs : ContMDiff 𝓘₇ 𝓘₇ ∞ g := bcs5a_dilate_smooth Y κ
  have hgs' : ContMDiff 𝓘₇ 𝓘₇ ∞ g' := bcs5a_dilate_smooth Y κ⁻¹
  have hgg' : ∀ q, g' (g q) = q := by
    intro q; simp [hg, hg', smul_smul, inv_mul_cancel₀ hκ.ne']
  have hg'g : ∀ q, g (g' q) = q := by
    intro q; simp [hg, hg', smul_smul, mul_inv_cancel₀ hκ.ne']
  intro q
  have hd : MDifferentiableAt 𝓘₇ 𝓘₇ g q := hgs.mdifferentiableAt (by simp)
  have hd' : ∀ q', MDifferentiableAt 𝓘₇ 𝓘₇ g' q' := fun q' => hgs'.mdifferentiableAt (by simp)
  have c1 : mfderiv 𝓘₇ 𝓘₇ (g' ∘ g) q = (mfderiv 𝓘₇ 𝓘₇ g' (g q)).comp (mfderiv 𝓘₇ 𝓘₇ g q) :=
    mfderiv_comp q (hd' _) hd
  have e1 : (g' ∘ g) = id := funext hgg'
  rw [e1, mfderiv_id] at c1
  have c2 : mfderiv 𝓘₇ 𝓘₇ (g ∘ g') (g q) =
      (mfderiv 𝓘₇ 𝓘₇ g (g' (g q))).comp (mfderiv 𝓘₇ 𝓘₇ g' (g q)) :=
    mfderiv_comp (g q) (hgs.mdifferentiableAt (by simp)) (hd' _)
  have e2 : (g ∘ g') = id := funext hg'g
  rw [e2, mfderiv_id] at c2
  have e3 : (mfderiv 𝓘₇ 𝓘₇ g (g' (g q)) : E7 →L[ℝ] E7) = (mfderiv 𝓘₇ 𝓘₇ g q : E7 →L[ℝ] E7) := by
    rw [hgg' q]
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := mfderiv 𝓘₇ 𝓘₇ g' (g q)) ?_ c1.symm
  rw [← e3]
  exact c2.symm


set_option maxHeartbeats 1600000 in
theorem core_pair_rescale' (Y : CoreY) {κ δ C : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : δ < 0)
    (V : (p : E3 × Y.ah.Y) → TangentSpace 𝓘₇ p) (u : E3 × Y.ah.Y → ℝ)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞ (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))))
    (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) (hker : IsKernelDhat0 (phiNκ Y κ) V u)
    (hdec : ∀ p, ‖(frame (phiNκ Y κ p) : E7 ≃L[ℝ] E7) (V p)‖ + |u p| ≤
      C * (κ * max (Y.ah.r p.2) 1) ^ δ)
    (hne : ∃ p, V p ≠ 0 ∨ u p ≠ 0) :
    ∃ (V' : (p : E3 × Y.ah.Y) → TangentSpace 𝓘₇ p) (u' : E3 × Y.ah.Y → ℝ) (C' : ℝ),
      ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞
        (fun p => (⟨p, V' p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))) ∧
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u' ∧ IsKernelDhat0 (phiN Y) V' u' ∧
      (∀ p, ‖(frame (phiN Y p) : E7 ≃L[ℝ] E7) (V' p)‖ + |u' p| ≤ C' * (1 + Y.ah.r p.2) ^ δ) ∧
      ∃ p, V' p ≠ 0 ∨ u' p ≠ 0 := by
  set g : E3 × Y.ah.Y → E3 × Y.ah.Y := fun q => (κ • q.1, q.2) with hg
  have hgs : ContMDiff 𝓘₇ 𝓘₇ ∞ g := bcs5a_dilate_smooth Y κ
  have hginv : ∀ q, (mfderiv 𝓘₇ 𝓘₇ g q).IsInvertible := cpcA_dilate_inv Y hκ
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ
  have hpos0 : ∀ q, IsPositive (atPoint (k := 3) (phiNκ Y κ) q) := fun q =>
    bcs3_phiNκ_positive Y hκ.ne' q
  have hsm0 := bcs3_phiNκ_smooth Y κ
  have hVf : TauCeti.IsSmoothForm 𝓘₇ ∞ (flatφ (phiNκ Y κ) V) :=
    cvv_isSmoothForm_flatφ (phiNκ Y κ) hsm0 hpos0 V hV
  have huf : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hu
  have hVf1 : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (phiNκ Y κ) V) := hVf.of_le (by simp)
  have huf1 : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u) := huf.of_le (by simp)
  have hphiN_s : TauCeti.IsSmoothForm 𝓘₇ ∞ (phiN Y) := CoreStep1.phiN_smooth Y
  have hphiN_p : ∀ q, IsPositive (atPoint (k := 3) (phiN Y) q) := fun q => phiN_positive Y q
  set ζV : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1 := flatφ (phiNκ Y κ) V with hζV
  set ζu : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 0 := TauCeti.RoughForm.ofFunction 𝓘₇ u with hζu
  set ζV' : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1 :=
    κ⁻¹ • TauCeti.mpullback 𝓘₇ 𝓘₇ g ζV with hζV'
  set ζu' : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 0 := TauCeti.mpullback 𝓘₇ 𝓘₇ g ζu with hζu'
  have hζV's : TauCeti.IsSmoothForm 𝓘₇ ∞ ζV' := (hVf.mpullback hgs).smul κ⁻¹
  have hζu's : TauCeti.IsSmoothForm 𝓘₇ ∞ ζu' := huf.mpullback hgs
  have hζV'1 : TauCeti.IsSmoothForm 𝓘₇ 1 ζV' := hζV's.of_le (by simp)
  have hζu'1 : TauCeti.IsSmoothForm 𝓘₇ 1 ζu' := hζu's.of_le (by simp)
  set V' : (p : E3 × Y.ah.Y) → TangentSpace 𝓘₇ p :=
    fun p => pcSharp (atPoint (k := 3) (phiN Y) p) (atPoint (k := 1) ζV' p) with hV'
  set u' : E3 × Y.ah.Y → ℝ := fun p => atPoint (k := 0) ζu' p ![] with hu'
  have hflat' : flatφ (phiN Y) V' = ζV' := by
    funext p
    exact (flatφ_eq_pcFlat (phiN Y) V' p).trans
      (pcFlat_pcSharp (atPoint (k := 3) (phiN Y) p) (atPoint (k := 1) ζV' p))
  have hfun' : TauCeti.RoughForm.ofFunction 𝓘₇ u' = ζu' := by
    funext p
    exact cpcA_alt0_ext rfl
  have hV's : ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞
      (fun p => (⟨p, V' p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))) :=
    cpcA_sharp_smooth (phiN Y) hphiN_s hphiN_p ζV' hζV's
  have hu's : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u' :=
    TauCeti.isSmoothForm_ofFunction_iff.1 (by rw [hfun']; exact hζu's)
  have hkerE := (isKernelDhat0_iff_dhatComp (phiNκ Y κ) V u).1 hker
  have hker' : ∀ q, dhatComp (phiN Y) ζV' ζu' q = 0 := by
    intro q
    obtain ⟨Φ, hΦ, h0, hinv⟩ := bcs1_exists_chart q
    obtain ⟨r, hr, hinvb⟩ := bcs1_inv_nhds hΦ hinv
    have hgΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ (g ∘ Φ) := hgs.comp hΦ
    have hmd : ∀ p, mfderiv 𝓘₇ 𝓘₇ (g ∘ Φ) p = (mfderiv 𝓘₇ 𝓘₇ g (Φ p)).comp (mfderiv 𝓘₇ 𝓘₇ Φ p) :=
      fun p => mfderiv_comp p (hgs.mdifferentiableAt (by simp)) (hΦ.mdifferentiableAt (by simp))
    have hinv2 : ∀ p ∈ ball (0 : E7) r, (mfderiv 𝓘₇ 𝓘₇ (g ∘ Φ) p).IsInvertible := by
      intro p hp
      rw [hmd p]
      exact (hginv _).comp (hinvb p hp)
    have hread : ∀ {k : ℕ} (w : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k),
        chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ g w) = chartReading (g ∘ Φ) w := by
      intro k w
      funext p
      unfold chartReading
      rw [hmd p]
      rfl
    have nat1 := dhatComp_natural (phiNκ Y κ) hsm0 hpos0 ζV ζu hVf1 huf1 (c := g ∘ Φ)
      (V := ball 0 r) isOpen_ball hgΦ.contMDiffOn hinv2 (s := 1) one_pos 0 (mem_ball_self hr)
    have nat2 := dhatComp_natural (phiN Y) hphiN_s hphiN_p ζV' ζu' hζV'1 hζu'1 (c := Φ)
      (V := ball 0 r) isOpen_ball hΦ.contMDiffOn hinvb (s := κ) hκ 0 (mem_ball_self hr)
    have E3' : (fun q' => κ ^ 3 • chartReading Φ (phiN Y) q') =
        fun q' => (1 : ℝ) ^ 3 • chartReading (g ∘ Φ) (phiNκ Y κ) q' := by
      funext q'
      rw [← bcs5_phiN_pullback Y hκ, hread]
      show κ ^ 3 • chartReading (g ∘ Φ) ((κ ^ 3)⁻¹ • phiNκ Y κ) q' = _
      rw [chartReading_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hκ.ne'), one_smul, one_pow,
        one_smul]
    have E1' : (fun q' => κ • chartReading Φ ζV' q') =
        fun q' => (1 : ℝ) • chartReading (g ∘ Φ) ζV q' := by
      funext q'
      show κ • chartReading Φ (κ⁻¹ • TauCeti.mpullback 𝓘₇ 𝓘₇ g ζV) q' = _
      rw [chartReading_smul, hread, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
    have E0' : chartReading Φ ζu' = chartReading (g ∘ Φ) ζu := hread ζu
    have hLeq : dhatComp (M := E7) (fun q => κ ^ 3 • chartReading Φ (phiN Y) q)
        (fun q => κ • chartReading Φ ζV' q) (chartReading Φ ζu') 0 =
        dhatComp (M := E7) (fun q => (1 : ℝ) ^ 3 • chartReading (g ∘ Φ) (phiNκ Y κ) q)
        (fun q => (1 : ℝ) • chartReading (g ∘ Φ) ζV q) (chartReading (g ∘ Φ) ζu) 0 := by
      rw [E3', E1', E0']
    have hz := hkerE ((g ∘ Φ) 0)
    rw [hz] at nat1
    have key := nat2.symm.trans (hLeq.trans nat1)
    have k1 := congrArg Prod.fst key
    have k2 := congrArg Prod.snd key
    have k1' : (dhatComp (phiN Y) ζV' ζu' (Φ 0)).1.compContinuousLinearMap
        (mfderiv 𝓘₇ 𝓘₇ Φ 0) = 0 := k1.trans (by ext v; rfl)
    have k2'' : κ⁻¹ • (dhatComp (phiN Y) ζV' ζu' (Φ 0)).2.compContinuousLinearMap
        (mfderiv 𝓘₇ 𝓘₇ Φ 0) = 0 := by
      refine k2.trans ?_
      ext v; simp
      rfl
    have k2' : (dhatComp (phiN Y) ζV' ζu' (Φ 0)).2.compContinuousLinearMap
        (mfderiv 𝓘₇ 𝓘₇ Φ 0) = 0 := by
      rcases smul_eq_zero.1 k2'' with h | h
      · exact absurd h hκi.ne'
      · exact h
    obtain ⟨B, hB⟩ := hinv
    rw [← hB] at k1' k2'
    rw [h0] at k1' k2'
    exact Prod.ext (bcs4_comp_eq_zero _ B k1') (bcs4_comp_eq_zero _ B k2')
  refine ⟨V', u', |C| * κ ^ δ / 2 ^ δ, hV's, hu's, ?_, ?_, ?_⟩
  · rw [isKernelDhat0_iff_dhatComp, hflat', hfun']
    exact hker'
  · intro p
    obtain ⟨e, he⟩ : ∃ e : E7 ≃L[ℝ] E7, (e : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ g p := hginv p
    obtain ⟨P, hP⟩ : ∃ P : Alt 3, P = atPoint (k := 3) (phiNκ Y κ) (g p) := ⟨_, rfl⟩
    have hPpos : IsPositive P := by rw [hP]; exact hpos0 (g p)
    have hphi : atPoint (k := 3) (phiN Y) p = pullAlt (e : E7 →L[ℝ] E7) (κ⁻¹ ^ 3 • P) := by
      show phiN Y p = pullAlt (e : E7 →L[ℝ] E7) (κ⁻¹ ^ 3 • P)
      have := congrFun (bcs5_phiN_pullback Y hκ) p
      rw [← this, he, hP, inv_pow]
      ext v; rfl
    have hV'p : atPoint (k := 1) ζV' p =
        pullAlt (e : E7 →L[ℝ] E7) (κ⁻¹ • atPoint (k := 1) ζV (g p)) := by
      rw [he]; ext v; rfl
    have hu'p : atPoint (k := 0) ζu' p =
        pullAlt (e : E7 →L[ℝ] E7) (atPoint (k := 0) ζu (g p)) := by
      rw [he]; ext v; rfl
    have hwpos : IsPositive (κ⁻¹ ^ 3 • P) := csAux_isPositive_smul hPpos hκi.ne'
    have n1 : formNorm (atPoint (k := 3) (phiN Y) p) (atPoint (k := 1) ζV' p) =
        formNorm P (atPoint (k := 1) ζV (g p)) := by
      rw [hphi, hV'p, bfA_formNorm_natural hwpos e, bfA_formNorm_smul_right,
        bfA_formNorm_scale hPpos hκi, abs_of_pos hκi]
      simp only [inv_inv, pow_one]
      field_simp
    have n0 : formNorm (atPoint (k := 3) (phiN Y) p) (atPoint (k := 0) ζu' p) =
        formNorm P (atPoint (k := 0) ζu (g p)) := by
      rw [hphi, hu'p, bfA_formNorm_natural hwpos e, bfA_formNorm_scale hPpos hκi]
      simp
    have e1 : ‖(frame (atPoint (k := 3) (phiN Y) p) : E7 ≃L[ℝ] E7) (V' p)‖ =
        formNorm (atPoint (k := 3) (phiN Y) p) (atPoint (k := 1) ζV' p) :=
      (cpcA_formNorm_sharp (atPoint (k := 3) (phiN Y) p) (atPoint (k := 1) ζV' p)).symm
    have hz : atPoint (k := 0) ζu' p = atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ u') p := by
      rw [hfun']
    have e2 : formNorm (atPoint (k := 3) (phiN Y) p) (atPoint (k := 0) ζu' p) = |u' p| :=
      (congrArg (formNorm (atPoint (k := 3) (phiN Y) p)) hz).trans
        (bfD_formNorm_ofFunction (atPoint (k := 3) (phiN Y) p) u' p)
    have f1 : formNorm P (atPoint (k := 1) ζV (g p)) =
        ‖(frame P : E7 ≃L[ℝ] E7) (V (g p))‖ := by
      rw [hP]
      exact cpcA_formNorm_pcFlat (atPoint (k := 3) (phiNκ Y κ) (g p)) (V (g p))
    have hzu : atPoint (k := 0) ζu (g p) = atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ u) (g p) :=
      rfl
    have f0 : formNorm P (atPoint (k := 0) ζu (g p)) = |u (g p)| := by
      rw [hP]
      exact bfD_formNorm_ofFunction (atPoint (k := 3) (phiNκ Y κ) (g p)) u (g p)
    have hd : ‖(frame P : E7 ≃L[ℝ] E7) (V (g p))‖ + |u (g p)| ≤ C * (κ * max (Y.ah.r p.2) 1) ^ δ := by
      rw [hP]; exact hdec (g p)
    have hsum : ‖(frame (atPoint (k := 3) (phiN Y) p) : E7 ≃L[ℝ] E7) (V' p)‖ + |u' p| =
        ‖(frame P : E7 ≃L[ℝ] E7) (V (g p))‖ + |u (g p)| := by
      rw [e1, ← e2, n1, n0, f1, f0]
    show ‖(frame (atPoint (k := 3) (phiN Y) p) : E7 ≃L[ℝ] E7) (V' p)‖ + |u' p| ≤ _
    rw [hsum]
    refine hd.trans ?_
    set r := Y.ah.r p.2 with hr
    have hr0 : 0 ≤ r := Y.ah.r_nonneg _
    set m := max r 1 with hm
    have hm1 : (1 + r) / 2 ≤ m := by
      have h1 : r ≤ m := le_max_left _ _
      have h2 : 1 ≤ m := le_max_right _ _
      linarith
    have hm0 : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hmul : (κ * m) ^ δ = κ ^ δ * m ^ δ := Real.mul_rpow hκ.le hm0.le
    have hmδ : m ^ δ ≤ ((1 + r) / 2) ^ δ :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hm1 hδ.le
    have hdiv : ((1 + r) / 2) ^ δ = (1 + r) ^ δ / 2 ^ δ :=
      Real.div_rpow (by positivity) (by norm_num) δ
    have hκδ : 0 ≤ κ ^ δ := Real.rpow_nonneg hκ.le _
    have hmδ0 : 0 ≤ m ^ δ := Real.rpow_nonneg hm0.le _
    rw [hmul]
    calc C * (κ ^ δ * m ^ δ) ≤ |C| * (κ ^ δ * ((1 + r) ^ δ / 2 ^ δ)) :=
          mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_left (hmδ.trans hdiv.le) hκδ)
            (mul_nonneg hκδ hmδ0) (abs_nonneg C)
      _ = |C| * κ ^ δ / 2 ^ δ * (1 + r) ^ δ := by ring
  · obtain ⟨p, hp⟩ := hne
    set g' : E3 × Y.ah.Y → E3 × Y.ah.Y := fun q => (κ⁻¹ • q.1, q.2) with hg'
    have hg'g : g (g' p) = p := by simp [hg, hg', smul_smul, mul_inv_cancel₀ hκ.ne']
    refine ⟨g' p, ?_⟩
    obtain ⟨e, he⟩ : ∃ e : E7 ≃L[ℝ] E7, (e : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ g (g' p) := hginv _
    rcases hp with hp | hp
    · left
      intro h0
      apply hp
      have hzV : atPoint (k := 1) ζV' (g' p) = 0 := by
        have h1 : atPoint (k := 1) ζV' (g' p) =
            pcFlat (atPoint (k := 3) (phiN Y) (g' p)) (V' (g' p)) :=
          (congrFun hflat' (g' p)).symm.trans (flatφ_eq_pcFlat (phiN Y) V' (g' p))
        rw [h1, h0]
        exact cpcA_pcFlat_zero _
      have hzV2 : κ⁻¹ • ((atPoint (k := 1) ζV (g (g' p))).compContinuousLinearMap
          (e : E7 →L[ℝ] E7)) = 0 := by
        rw [he]
        exact hzV
      have hzV3 : atPoint (k := 1) ζV (g (g' p)) = 0 := by
        rcases smul_eq_zero.1 hzV2 with h | h
        · exact absurd h hκi.ne'
        · exact bcs4_comp_eq_zero _ e h
      rw [hg'g] at hzV3
      have h2 : atPoint (k := 1) ζV p = pcFlat (atPoint (k := 3) (phiNκ Y κ) p) (V p) :=
        flatφ_eq_pcFlat (phiNκ Y κ) V p
      have h3 : V p = pcSharp (atPoint (k := 3) (phiNκ Y κ) p) (atPoint (k := 1) ζV p) := by
        rw [h2]; exact (pcSharp_pcFlat _ _).symm
      rw [h3, hzV3]
      exact cpcA_pcSharp_zero _
    · right
      intro h0
      apply hp
      have hzu : atPoint (k := 0) ζu' (g' p) = 0 := cpcA_alt0_ext h0
      have hzu2 : (atPoint (k := 0) ζu (g (g' p))).compContinuousLinearMap
          (e : E7 →L[ℝ] E7) = 0 := by
        rw [he]
        exact hzu
      have hzu3 : atPoint (k := 0) ζu (g (g' p)) = 0 := bcs4_comp_eq_zero _ e hzu2
      rw [hg'g] at hzu3
      have : atPoint (k := 0) ζu p ![] = u p := rfl
      rw [← this, hzu3]
      rfl

end Existence
end EinsteinSmallDiameter
