import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux2
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux9
import EinsteinSmallDiameter.Approx.ChartNormLam
import EinsteinSmallDiameter.Approx.ShellSplitAux2
import EinsteinSmallDiameter.Existence.BlowupEquationAux

/-!
# Torsion readings of the lifted chart and of the core chart agree (helpers of `sblt_torsion_band`)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- If `T_B = L ∘ T_C` and `T_B`, `T_C` are invertible then so is `L`. -/
theorem sbltB_inv_of_comp {L TC TB : E7 →L[ℝ] E7} (hcomp : TB = L.comp TC) (hB : TB.IsInvertible)
    (hC : TC.IsInvertible) : L.IsInvertible := by
  obtain ⟨eB, heB⟩ := hB
  obtain ⟨eC, heC⟩ := hC
  refine ⟨eC.symm.trans eB, ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : L (TC (eC.symm x)) = TB (eC.symm x) := by rw [hcomp]; rfl
  have h2 : TC (eC.symm x) = x := by
    have : (eC : E7 →L[ℝ] E7) (eC.symm x) = x := by simp
    rw [← heC]; exact this
  rw [h2] at h1
  have h3 : TB (eC.symm x) = eB (eC.symm x) := by rw [← heB]; rfl
  show eB (eC.symm x) = L x
  rw [← h3, ← h1]

/-- A positive scaled reading forces a positive form at the point. -/
theorem sbltB_pos_of_reading {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] (Φ : E7 → M)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ 3) {s : ℝ} (hs : 0 < s) {p : E7}
    (hpos : IsPositive (s⁻¹ ^ 3 • chartReading Φ u p)) :
    IsPositive (atPoint u (Φ p)) := by
  have hinv := Existence.be_inv_of_pos (s := s) u hpos
  set T : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ Φ p with hT
  have hinvT : T.IsInvertible := hinv
  obtain ⟨e1, he1⟩ := hinvT
  let B : E7 ≃L[ℝ] E7 := e1.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 s⁻¹ (inv_ne_zero hs.ne')))
  have hB : (B : E7 →L[ℝ] E7) = s⁻¹ • T := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h1 : (e1 : E7 →L[ℝ] E7) x = T x := congrArg (fun L => L x) he1
    show s⁻¹ • (e1 x) = s⁻¹ • T x
    rw [← h1]; rfl
  have hread : s⁻¹ ^ 3 • chartReading Φ u p = pullAlt (B : E7 →L[ℝ] E7) (atPoint u (Φ p)) := by
    rw [hB, cn_pullAlt_scalar]
    rfl
  rw [hread] at hpos
  have := isPositive_pullAlt hpos B.symm
  have e : pullAlt ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (pullAlt (B : E7 →L[ℝ] E7) (atPoint u (Φ p))) =
      atPoint u (Φ p) := by
    rw [← pullAlt_comp]
    have : (B : E7 →L[ℝ] E7).comp ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) = ContinuousLinearMap.id ℝ E7 := by
      ext v; simp
    rw [this, pullAlt_id]
  rwa [e] at this

/-- The torsion readings agree: `T₁(ω_F)` in the core chart is `T₁(φ_add)` in the lifted chart. -/
theorem sbltB_torsion_reading {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) {K : ℝ → ℝ}
    (S : ShellData (Is N) K) (hL : ShellLow S) (F : Fam) (s : ℝ) (hs : 0 < s)
    (Φc : E7 → CoreCover (Is N).P (Is N).AH) (ΦB : E7 → BulkCover (Is N).D)
    (hΦc : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φc (ball 0 1)) (hΦB : ContMDiffOn 𝓘₇ 𝓘₇ ∞ ΦB (ball 0 1))
    (hreg : ∀ p ∈ ball (0 : E7) 1, 3 * Scales.rc (Is N).P / 4 ≤ (Is N).P.gs * (Is N).AH.r (Φc p).1.2)
    (hcomm : ∀ p ∈ ball (0 : E7) 1, bulkMap (Is N) (ΦB p) = coreMap (Is N) F (Φc p))
    (hposB : ∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading ΦB (phiAdd (Is N)) p))
    (hposC : ∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φc (omegaOf S F) p)) :
    ∀ p ∈ ball (0 : E7) 1, chartReading Φc (torsionOf (Scales.τ₀ (Is N).P) (omegaOf S F)) p =
      chartReading ΦB (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N))) p := by
  intro v hv
  have hvo : ball (0 : E7) 1 ∈ 𝓝 v := isOpen_ball.mem_nhds hv
  have hν : ∀ w ∈ ball (0 : E7) 1, (Is N).N.ν F (Φc w) = Quotient.mk _ (ΦB w) := fun w hw =>
    (sblg_coreMap_eq_bulkMap (Is N) (hcomm w hw).symm).2
  obtain ⟨U, hU, hqU, ℓ, hℓ, hℓq, hℓν, hℓφ⟩ :=
    hL.split F (Φc v) (ΦB v) (hreg v hv) (hν v hv)
  have hπ := TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E7)) (n := ∞)
      (G := Pihat) (M := BulkCover (Is N).D) (ΦB v)
  set σ := hπ.localInverse with hσ
  have hcB : ContinuousAt ΦB v := (hΦB.contMDiffAt hvo).continuousAt
  have hcC : ContinuousAt Φc v := (hΦc.contMDiffAt hvo).continuousAt
  have hcℓ : ContinuousAt ℓ (Φc v) := (hℓ.contMDiffAt (hU.mem_nhds hqU)).continuousAt
  have hcℓΦ : ContinuousAt (fun w => ℓ (Φc w)) v := ContinuousAt.comp (g := ℓ) hcℓ hcC
  have e1 : ∀ᶠ w in 𝓝 v, ΦB w ∈ σ.target :=
    hcB.eventually (σ.open_target.mem_nhds hπ.localInverse_mem_target)
  have e2 : ∀ᶠ w in 𝓝 v, ℓ (Φc w) ∈ σ.target :=
    hcℓΦ.eventually (σ.open_target.mem_nhds (by show ℓ (Φc v) ∈ σ.target; rw [hℓq]; exact hπ.localInverse_mem_target))
  have e3 : ∀ᶠ w in 𝓝 v, Φc w ∈ U := hcC.eventually (hU.mem_nhds hqU)
  have heq : ΦB =ᶠ[𝓝 v] ℓ ∘ Φc := by
    filter_upwards [e1, e2, e3, hvo] with w a b c d
    have h1 : σ (Quotient.mk _ (ΦB w)) = ΦB w := hπ.localInverse_left_inv a
    have h2 : σ (Quotient.mk _ (ℓ (Φc w))) = ℓ (Φc w) := hπ.localInverse_left_inv b
    have h3 : (Quotient.mk _ (ΦB w) : Bulk (Is N).D) = Quotient.mk _ (ℓ (Φc w)) := by
      rw [← hν w d, hℓν _ c]
    show ΦB w = ℓ (Φc w)
    rw [← h1, ← h2, h3]
  have hdB : MDifferentiableAt 𝓘₇ 𝓘₇ ΦB v := (hΦB.contMDiffAt hvo).mdifferentiableAt (by simp)
  have hdC : MDifferentiableAt 𝓘₇ 𝓘₇ Φc v := (hΦc.contMDiffAt hvo).mdifferentiableAt (by simp)
  have hdℓ : MDifferentiableAt 𝓘₇ 𝓘₇ ℓ (Φc v) :=
    (hℓ.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
  have hcomp : (mfderiv 𝓘₇ 𝓘₇ ΦB v : E7 →L[ℝ] E7) =
      (mfderiv 𝓘₇ 𝓘₇ ℓ (Φc v) : E7 →L[ℝ] E7).comp (mfderiv 𝓘₇ 𝓘₇ Φc v : E7 →L[ℝ] E7) := by
    rw [heq.mfderiv_eq]
    exact mfderiv_comp v hdℓ hdC
  have hiB : (mfderiv 𝓘₇ 𝓘₇ ΦB v : E7 →L[ℝ] E7).IsInvertible :=
    Existence.be_inv_of_pos (s := s) (phiAdd (Is N)) (hposB v hv)
  have hiC : (mfderiv 𝓘₇ 𝓘₇ Φc v : E7 →L[ℝ] E7).IsInvertible :=
    Existence.be_inv_of_pos (s := s) (omegaOf S F) (hposC v hv)
  have hiℓ : (mfderiv 𝓘₇ 𝓘₇ ℓ (Φc v) : E7 →L[ℝ] E7).IsInvertible := sbltB_inv_of_comp hcomp hiB hiC
  have hposAdd : IsPositive (atPoint (phiAdd (Is N)) (ΦB v)) := sbltB_pos_of_reading ΦB (phiAdd (Is N)) hs (hposB v hv)
  have hposAdd' : IsPositive (atPoint (phiAdd (Is N)) (ℓ (Φc v))) := by rw [hℓq]; exact hposAdd
  have hnat := sbltB_T1_local (Is N) (Scales.τ₀ (Is N).P) (phiAdd_smooth hI N) (omegaOf S F) (Φc v) U hU hqU ℓ hℓ
    hℓφ hposAdd' hiℓ
  have hread : chartReading ΦB (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N))) v =
      chartReading (ℓ ∘ Φc) (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N))) v := by
    unfold chartReading
    rw [heq.mfderiv_eq, heq.self_of_nhds]
    rfl
  have hrc := SBLTAux2.reading_comp_at hdℓ hdC (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N)))
  rw [hread, hrc]
  exact congrArg (fun w : Alt 4 => w.compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φc v)) hnat

end Approx
end EinsteinSmallDiameter
