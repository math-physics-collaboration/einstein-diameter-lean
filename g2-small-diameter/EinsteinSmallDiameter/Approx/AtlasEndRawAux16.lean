import EinsteinSmallDiameter.Approx.AtlasParts
import EinsteinSmallDiameter.Approx.ShellBoundsAux
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux
import EinsteinSmallDiameter.Approx.Phi1RefReadingBase
import EinsteinSmallDiameter.Approx.ShellReduceAux5

/-!
# AtlasEndRawAux16: from the reading of `φ_prod` to the reading of `φ_app` in a chart (generic)

`appRaw_generic`: for a late member (`K(A₀)·err ≤ (2c₀)³`, `err ≤ δ`), a globally smooth chart `Φ : ℝ⁷ → CoreCover` with the
`C³` bound, positivity and metric `≥ A₀⁻¹` of the scaled reading of `φ_prod` on `B(0, 2c₀)`: the scaled reading of
`coreMap^*φ_app` is `C³` on `B(0, 2c₀)`, bounded by `A₀ + 1`, positive, with metric `≥ (2A₀)⁻¹`.
`close3` is applied to `Φ(2c₀ ·)` at scale `2c₀ρ₀`, the metric clause comes from `ApproxSolution.close`
(`exists_formInner_add_two_sided`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.AtlasPartsAux Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The `k`-th member of the family. -/
noncomputable abbrev IK {Is : ℕ → ConstructionInput} (Sf : SolFamily Is) (k : ℕ) : ConstructionInput := Is (k + Sf.N₀)

section Gen
variable {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]

/-- The reading of a smooth form in a smooth chart is `C^∞` on `ℝ⁷`. -/
theorem reading_cd_top (Φ : E7 → N) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {k : ℕ}
    (u : TauCeti.RoughForm 𝓘₇ N ℝ k) (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) :
    ContDiff ℝ ∞ (chartReading Φ u) := by
  have hpull : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u) := hu.mpullback hΦ
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u = chartReading Φ u := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have h := hpull.contDiffWithinAt_inChartAt_self z
  rw [hmp] at h
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading Φ u) z = chartReading Φ u := by
    funext w; exact model_inChartAt_k (chartReading Φ u) z w
  rw [this] at h
  simp at h
  exact contDiffWithinAt_univ.1 h

end Gen

theorem isInv_of_inj (M : E7 →L[ℝ] E7) (h : Function.Injective M) : M.IsInvertible := by
  refine ⟨(LinearEquiv.ofInjectiveEndo M.toLinearMap h).toContinuousLinearEquiv, ?_⟩
  ext v; rfl

theorem pos_of_smul_pos {w : Alt 3} {c : ℝ} (hc : c ≠ 0) (hw : IsPositive (c ^ 3 • w)) : IsPositive w := by
  have := csAux_isPositive_smul hw (inv_ne_zero hc)
  rwa [smul_smul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_smul] at this

/-- Metric transfer: for a positive `w₂` with `½ g_{w₁} ≤ g_{w₂}`, the readings through an injective `M` satisfy the same. -/
theorem read_metric_half {w₁ w₂ : Alt 3} (h1 : IsPositive w₁) (h2 : IsPositive w₂) (M : E7 →L[ℝ] E7)
    (hM : Function.Injective M) {t : ℝ} (ht : 0 < t)
    (hh : ∀ v, (1 / 2) * formInner w₁ v v ≤ formInner w₂ v v) (v : E7) :
    (1 / 2) * ‖frame (t ^ 3 • w₁.compContinuousLinearMap M) v‖ ^ 2 ≤
      ‖frame (t ^ 3 • w₂.compContinuousLinearMap M) v‖ ^ 2 := by
  obtain ⟨B0, hB⟩ := isInv_of_inj M hM
  let B : E7 ≃L[ℝ] E7 := B0
  have hBM : (B : E7 →L[ℝ] E7) = M := hB
  have e1 : ∀ w : Alt 3, w.compContinuousLinearMap M = pullAlt (B : E7 →L[ℝ] E7) w := fun w => by
    rw [hBM]; rfl
  rw [e1, e1, apa_frame_smul (csAux_isPositive_pullAlt h1 B) ht,
    apa_frame_smul (csAux_isPositive_pullAlt h2 B) ht]
  have f1 : ∀ w : Alt 3, IsPositive w → ‖frame (pullAlt (B : E7 →L[ℝ] E7) w) v‖ ^ 2 = formInner w (B v) (B v) := by
    intro w hw
    have := formInner_pullAlt hw B v v
    rw [formInner_apply, real_inner_self_eq_norm_sq] at this
    exact this
  rw [mul_pow, mul_pow, f1 w₁ h1, f1 w₂ h2]
  have := hh (B v)
  nlinarith [sq_nonneg t]



theorem appRaw_generic {Is : ℕ → ConstructionInput} (Sf : SolFamily Is) (k : ℕ)
    {c₀ A₀ ρ0 δ : ℝ} (hc₀ : 0 < c₀) (hc1 : c₀ ≤ 1 / 2) (hA₀ : 0 < A₀) (hρ0 : 0 < ρ0)
    (hg : ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ → IsPositive (w + η) ∧ ∀ v : E7,
        (1 / 2) * formInner w v v ≤ formInner (w + η) v v)
    (hδ : (Sf.S k).err ≤ δ) (hlate : Sf.K A₀ * (Sf.S k).err * (2 * c₀)⁻¹ ^ 3 ≤ 1)
    (F : Fam) (Φ : E7 → CoreCover (IK Sf k).P (IK Sf k).AH)
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (hreg : ∀ p ∈ ball (0 : E7) (2 * c₀),
      (IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2 ≤ 2 * Scales.rc (IK Sf k).P ∧
      2 * c₀ * ρ0 ≤ max (IK Sf k).P.gs ((IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2))
    (hC : ContDiffOn ℝ 3 (fun p => ρ0⁻¹ ^ 3 • chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p)
      (ball 0 (2 * c₀)))
    (hH : holderENormOn 3 0 (ball 0 (2 * c₀))
      (fun p => ρ0⁻¹ ^ 3 • chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p) ≤ ENNReal.ofReal A₀)
    (hM : ∀ p ∈ ball (0 : E7) (2 * c₀), ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
      ‖frame (ρ0⁻¹ ^ 3 • chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p) v‖ ^ 2)
    (hP : ∀ p ∈ ball (0 : E7) (2 * c₀),
      IsPositive (ρ0⁻¹ ^ 3 • chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p))
    (ωF : TauCeti.RoughForm 𝓘₇ (CoreCover (IK Sf k).P (IK Sf k).AH) ℝ 3)
    (hω : ωF = TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) F) (Sf.S k).φ) :
    ContDiffOn ℝ 3 (fun p => ρ0⁻¹ ^ 3 • chartReading Φ ωF p) (ball 0 (2 * c₀)) ∧
    holderENormOn 3 0 (ball 0 (2 * c₀)) (fun p => ρ0⁻¹ ^ 3 • chartReading Φ ωF p) ≤ ENNReal.ofReal (A₀ + 1) ∧
    (∀ p ∈ ball (0 : E7) (2 * c₀), IsPositive (ρ0⁻¹ ^ 3 • chartReading Φ ωF p) ∧
      ∀ v : E7, (2 * A₀)⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ρ0⁻¹ ^ 3 • chartReading Φ ωF p) v‖ ^ 2) ∧
    (∀ p ∈ ball (0 : E7) (2 * c₀), (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible) := by
  subst hω
  set ωF := TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) F) (Sf.S k).φ with hωdef
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (coreMap (IK Sf k) F) := coreMap_smooth _ F
  have hld : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ (coreMap (IK Sf k) F) := coreMap_localDiffeo _ F
  have hωsm : TauCeti.IsSmoothForm 𝓘₇ ∞ ωF := by
    exact (Sf.S k).smooth.mpullback hf0
  have hωpos : ∀ q, IsPositive (atPoint (k := 3) ωF q) := by
    intro q
    obtain ⟨B0, hB⟩ := hld.isInvertible_mfderiv (by simp) q
    let B : E7 ≃L[ℝ] E7 := B0
    have e : atPoint (k := 3) ωF q = pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 3) (Sf.S k).φ (coreMap (IK Sf k) F q)) := by
      ext v
      show (Sf.S k).φ (coreMap (IK Sf k) F q) (fun i => mfderiv 𝓘₇ 𝓘₇ (coreMap (IK Sf k) F) q (v i)) = _
      rw [← hB]; rfl
    rw [e]
    exact csAux_isPositive_pullAlt ((Sf.S k).positive _) B
  have hc2 : 0 < 2 * c₀ := by positivity
  have hρi : ρ0⁻¹ ≠ 0 := inv_ne_zero hρ0.ne'
  -- the chart derivative is injective on the ball
  have hinj : ∀ p ∈ ball (0 : E7) (2 * c₀), Function.Injective (mfderiv 𝓘₇ 𝓘₇ Φ p) := by
    intro p hp
    have h1 := hP p hp
    have h2 : IsPositive (pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (atPoint (k := 3) (phiProd (IK Sf k).P (IK Sf k).AH) (Φ p))) := by
      refine pos_of_smul_pos hρi ?_
      exact h1
    exact ShellReduceAux5.pullAlt_pos_inj h2
  -- the dilated chart
  set s' : ℝ := 2 * c₀ * ρ0 with hs'
  have hs'0 : 0 < s' := by positivity
  set Φ' : E7 → CoreCover (IK Sf k).P (IK Sf k).AH := fun p => Φ ((2 * c₀) • p) with hΦ'
  have hΦ'sm : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ' := hΦ.comp ((contDiff_id.const_smul (2 * c₀)).contMDiff)
  have hm : ∀ p ∈ ball (0 : E7) 1, (2 * c₀) • p ∈ ball (0 : E7) (2 * c₀) := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hc2.le]
    nlinarith
  have hrd : ∀ (om : TauCeti.RoughForm 𝓘₇ (CoreCover (IK Sf k).P (IK Sf k).AH) ℝ 3) (p : E7),
      s'⁻¹ ^ 3 • chartReading Φ' om p = ρ0⁻¹ ^ 3 • chartReading Φ om ((2 * c₀) • p) := by
    intro om p
    rw [hΦ', apa_reading_dil Φ hΦ om (2 * c₀) p, smul_smul]
    congr 1
    rw [hs']; field_simp
  have hreg' : ∀ p ∈ ball (0 : E7) 1,
      (IK Sf k).P.gs * (IK Sf k).AH.r (Φ' p).1.2 ≤ 2 * Scales.rc (IK Sf k).P ∧
      s' ≤ max (IK Sf k).P.gs ((IK Sf k).P.gs * (IK Sf k).AH.r (Φ' p).1.2) := fun p hp => hreg _ (hm p hp)
  set Rp : E7 → Alt 3 := fun p => ρ0⁻¹ ^ 3 • chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p with hRp
  set Rapp : E7 → Alt 3 := fun p => ρ0⁻¹ ^ 3 • chartReading Φ ωF p with hRapp
  have hH4 : holderENormOn 3 0 (ball 0 1)
      (fun p => s'⁻¹ ^ 3 • chartReading Φ' (phiProd (IK Sf k).P (IK Sf k).AH) p) ≤ ENNReal.ofReal A₀ := by
    have e : (fun p => s'⁻¹ ^ 3 • chartReading Φ' (phiProd (IK Sf k).P (IK Sf k).AH) p) =
        fun p => Rp ((2 * c₀) • p) := funext fun p => hrd _ p
    rw [e]
    have h1 := holderENormOn_comp_smul 3 0 (lam := 2 * c₀) (c := 1) hc2 Rp
    rw [mul_one] at h1
    have hmax : ENNReal.ofReal (max 1 ((2 * c₀) ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ)))) = 1 := by
      rw [max_eq_left, ENNReal.ofReal_one]
      exact Real.rpow_le_one hc2.le (by linarith) (by simp)
    calc _ ≤ ENNReal.ofReal (max 1 ((2 * c₀) ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ)))) *
          holderENormOn 3 0 (ball 0 (2 * c₀)) Rp := h1
      _ ≤ 1 * ENNReal.ofReal A₀ := by rw [hmax]; gcongr
      _ = _ := one_mul _
  have hmet' : ∀ p ∈ ball (0 : E7) 1, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
      ‖frame (s'⁻¹ ^ 3 • chartReading Φ' (phiProd (IK Sf k).P (IK Sf k).AH) p) v‖ ^ 2 := by
    intro p hp v
    rw [hrd]; exact hM _ (hm p hp) v
  have hpos' : ∀ p ∈ ball (0 : E7) 1,
      IsPositive (s'⁻¹ ^ 3 • chartReading Φ' (phiProd (IK Sf k).P (IK Sf k).AH) p) := by
    intro p hp
    rw [hrd]; exact hP _ (hm p hp)
  have hcl : holderENormOn 3 0 (ball 0 1) (fun p => s'⁻¹ ^ 3 •
      (chartReading Φ' ωF p - chartReading Φ' (phiProd (IK Sf k).P (IK Sf k).AH) p)) ≤
      ENNReal.ofReal (Sf.K A₀ * (Sf.S k).err) :=
    (Sf.S k).close3 F Φ' s' A₀ hs'0 hΦ'sm hreg' hH4 hmet' hpos'
  set Dfun : E7 → Alt 3 := fun w => Rapp w - Rp w with hDfun
  set lam : ℝ := (2 * c₀)⁻¹ with hlam
  have hlam0 : 0 < lam := inv_pos.2 hc2
  have hlam1 : 1 ≤ lam := by
    rw [hlam, one_le_inv₀ hc2]; linarith
  have hDe : Dfun = fun w => (fun p => s'⁻¹ ^ 3 •
      (chartReading Φ' ωF p - chartReading Φ' (phiProd (IK Sf k).P (IK Sf k).AH) p)) (lam • w) := by
    funext w
    have := hrd ωF (lam • w)
    have h2 := hrd (phiProd (IK Sf k).P (IK Sf k).AH) (lam • w)
    have e : (2 * c₀) • (lam • w) = w := by
      rw [smul_smul, hlam, mul_inv_cancel₀ hc2.ne', one_smul]
    rw [e] at this h2
    simp only [hDfun, hRapp, hRp, smul_sub, this, h2]
  have hD3 : holderENormOn 3 0 (ball 0 (2 * c₀)) Dfun ≤ ENNReal.ofReal 1 := by
    rw [hDe]
    have h1 := holderENormOn_comp_smul 3 0 (lam := lam) (c := 2 * c₀) hlam0
      (fun p => s'⁻¹ ^ 3 • (chartReading Φ' ωF p -
        chartReading Φ' (phiProd (IK Sf k).P (IK Sf k).AH) p))
    have e1 : lam * (2 * c₀) = 1 := by rw [hlam]; exact inv_mul_cancel₀ hc2.ne'
    rw [e1] at h1
    have hmax : max 1 (lam ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ))) = lam ^ 3 := by
      have : lam ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ)) = lam ^ 3 := by
        simp [Real.rpow_natCast]
      rw [this]
      exact max_eq_right (one_le_pow₀ hlam1)
    rw [hmax] at h1
    refine h1.trans ?_
    calc ENNReal.ofReal (lam ^ 3) * holderENormOn 3 0 (ball 0 1) (fun p => s'⁻¹ ^ 3 •
          (chartReading Φ' ωF p - chartReading Φ' (phiProd (IK Sf k).P (IK Sf k).AH) p))
        ≤ ENNReal.ofReal (lam ^ 3) * ENNReal.ofReal (Sf.K A₀ * (Sf.S k).err) := by gcongr
      _ = ENNReal.ofReal (lam ^ 3 * (Sf.K A₀ * (Sf.S k).err)) :=
          (ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ lam ^ 3)).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by
          have : lam ^ 3 * (Sf.K A₀ * (Sf.S k).err) = Sf.K A₀ * (Sf.S k).err * (2 * c₀)⁻¹ ^ 3 := by
            rw [hlam]; ring
          rw [this]; exact hlate)
  have hRapp_cd : ContDiffOn ℝ 3 Rapp (ball 0 (2 * c₀)) :=
    (((reading_cd_top Φ hΦ ωF hωsm).const_smul (ρ0⁻¹ ^ 3)).of_le (by simp)).contDiffOn
  have hDcd : ContDiffOn ℝ 3 Dfun (ball 0 (2 * c₀)) := hRapp_cd.sub hC
  have hhold : holderENormOn 3 0 (ball 0 (2 * c₀)) Rapp ≤ ENNReal.ofReal (A₀ + 1) := by
    have := ShellBoundsAux.sba_holder_triangle 0 (isOpen_ball (x := (0 : E7)) (ε := 2 * c₀)) (f₁ := Rapp) (f₂ := Rp) (D := Dfun)
      hRapp_cd hDcd (fun p _ => by simp [hDfun])
    refine this.trans ?_
    rw [ENNReal.ofReal_add hA₀.le zero_le_one]
    exact add_le_add hH hD3
  refine ⟨hRapp_cd, hhold, fun p hp => ?_, fun p hp => isInv_of_inj _ (hinj p hp)⟩
  have hinv := isInv_of_inj _ (hinj p hp)
  have hposR : IsPositive (Rapp p) :=
    csAux_isPositive_smul (apa_reading_pos Φ ωF p hinv (hωpos (Φ p))) hρi
  refine ⟨hposR, fun v => ?_⟩
  have hq := hreg p hp
  have hw1 := apa_phiProd_pos (IK Sf k).P (IK Sf k).AH (Φ p)
  have hcl0 := (Sf.S k).close F (Φ p) hq.1
  obtain ⟨hpos2, hhalf⟩ := hg _ _ hw1 (hcl0.trans hδ)
  have hw2 : atPoint (k := 3) ωF (Φ p) = atPoint (k := 3) (phiProd (IK Sf k).P (IK Sf k).AH) (Φ p) +
      (atPoint (k := 3) ωF (Φ p) - atPoint (k := 3) (phiProd (IK Sf k).P (IK Sf k).AH) (Φ p)) := by abel
  have hh : ∀ v : E7, (1 / 2) * formInner (phiProd (IK Sf k).P (IK Sf k).AH (Φ p)) v v ≤
      formInner (ωF (Φ p)) v v := by
    intro v
    exact le_of_le_of_eq (hhalf v) (congrArg (fun x => formInner x v v) (add_sub_cancel _ _))
  have key := read_metric_half (w₁ := phiProd (IK Sf k).P (IK Sf k).AH (Φ p)) (w₂ := ωF (Φ p)) hw1 (hωpos (Φ p))
    (mfderiv 𝓘₇ 𝓘₇ Φ p) (hinj p hp) (inv_pos.2 hρ0) hh v
  have h0 : A₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ρ0⁻¹ ^ 3 • (phiProd (IK Sf k).P (IK Sf k).AH (Φ p)).compContinuousLinearMap
      (mfderiv 𝓘₇ 𝓘₇ Φ p)) v‖ ^ 2 := hM p hp v
  show (2 * A₀)⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ρ0⁻¹ ^ 3 • (ωF (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p)) v‖ ^ 2
  have : (2 * A₀)⁻¹ = (1 / 2) * A₀⁻¹ := by field_simp
  rw [this, mul_assoc]
  calc (1 / 2) * (A₀⁻¹ * ‖v‖ ^ 2) ≤ (1 / 2) * ‖frame (ρ0⁻¹ ^ 3 • (phiProd (IK Sf k).P (IK Sf k).AH (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p)) v‖ ^ 2 := by gcongr
    _ ≤ _ := key

end Approx
end EinsteinSmallDiameter
