import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB
import EinsteinSmallDiameter.Approx.CoreTheta
import EinsteinSmallDiameter.Approx.AtlasPartsAux3
import EinsteinSmallDiameter.Approx.ACoreSmoothAux

open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil Existence.AtlasPartsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

namespace AtlasPartsAux6

/-- `λ¹²³` on the core cover (copy of `ShellSplit.lam123`: `ShellSplit` cannot be imported here, it
depends on `AtlasParts` through `BulkTorsion`). -/
noncomputable def apa6Lam123 (P : Params) (AH : AtiyahHitchinData) :
    TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3 :=
  TauCeti.RoughForm.wedge (LamC P AH 0) (TauCeti.RoughForm.wedge (LamC P AH 1) (LamC P AH 2))

theorem apa6_lam123_smooth (P : Params) (AH : AtiyahHitchinData) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (apa6Lam123 P AH) :=
  (cc_lamC_smooth P AH 0).wedge ((cc_lamC_smooth P AH 1).wedge (cc_lamC_smooth P AH 2))

theorem apa6_aCore_smooth_mfd (I : ConstructionInput) (F : Fam)
    (h9 : ContDiff ℝ ∞ (fun n : E3 ↦ cF I.P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩))) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (aCore I F) := by
  have h1 : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun n : E3 ↦ cF I.P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩)) :=
    h9.contMDiff
  have h2 := h1.comp (cc_contMDiff_pi1 I.P I.AH)
  exact h2.sub contMDiff_const

theorem apa6_phiProd_eq_rough (P : Params) (AH : AtiyahHitchinData) :
    phiProd P AH = (TauCeti.RoughForm.wedge (LamC P AH 0) (TauCeti.RoughForm.wedge (LamC P AH 1) (LamC P AH 2)) :
        TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) +
      ∑ i : Fin 3, (P.gs ^ 2) • (TauCeti.RoughForm.wedge (LamC P AH i) (YFC P AH (AH.W i).val) :
        TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) := by
  funext q
  simp only [phiProd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Wc, w12]
  exact ContinuousAlternatingMap.wedge_smul_right _ _ _

theorem apa6_phiProd_smooth (P : Params) (AH : AtiyahHitchinData) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiProd P AH) := by
  rw [apa6_phiProd_eq_rough]
  refine ((cc_lamC_smooth P AH 0).wedge ((cc_lamC_smooth P AH 1).wedge (cc_lamC_smooth P AH 2))).add ?_
  exact TauCeti.IsSmoothForm.sum _ _ (fun i _ ↦
    ((cc_lamC_smooth P AH i).wedge (cc_yfc_smooth P AH (AH.W i).isSmoothForm)).smul _)

/-- **Lemma (the potentials lemma, smoothness of `a_F` at the base plane of `F`).** Identical to
`ShellSplit.aCore_smooth` (which sits downstream of `AtlasParts` and so cannot be used by it): `ShellSplit.aCore_smooth`
should be closed by `apa6_aCore_smooth`, and the proof done here. -/
theorem apa6_aCore_smooth {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) (F : Fam) :
    ContDiff ℝ ∞ (fun n : E3 ↦ cF (Is N).P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩)) :=
  BulkTorsion.cF_base_smooth (Is N).P (hI.L2_eq_L3 N) F

theorem apa6_alt4_zero (om : TauCeti.RoughForm 𝓘(ℝ, E3) E3 ℝ 4) (n : E3) : om n = 0 := by
  ext v
  refine AlternatingMap.map_linearDependent (om n).toAlternatingMap v ?_
  intro h
  have := h.fintype_card_le_finrank
  simp at this

/-- `a_F λ¹²³` is closed on the core cover. -/
theorem apa6_Z_closed (I : ConstructionInput) (F : Fam)
    (h9 : ContDiff ℝ ∞ (fun n : E3 ↦ cF I.P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩))) (q : CoreCover I.P I.AH) :
    TauCeti.mextDeriv (fun q : CoreCover I.P I.AH ↦ aCore I F q • apa6Lam123 I.P I.AH q) q = 0 := by
  set η : TauCeti.RoughForm 𝓘(ℝ, E3) E3 ℝ 3 := fun n =>
    (cF I.P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩) - 1) •
      TauCeti.RoughForm.wedge (lamN I.P 0) (TauCeti.RoughForm.wedge (lamN I.P 1) (lamN I.P 2)) n with hη
  have hp1 := cc_contMDiff_pi1 I.P I.AH
  have hZ : (fun q : CoreCover I.P I.AH ↦ aCore I F q • apa6Lam123 I.P I.AH q) =
      TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E3) (fun q : CoreCover I.P I.AH ↦ q.1.1) η := by
    rw [hη, TauCeti.mpullback_fun_smul]
    unfold apa6Lam123 LamC
    rw [TauCeti.mpullback_wedge, TauCeti.mpullback_wedge]
    rfl
  have hηs : TauCeti.IsSmoothForm 𝓘(ℝ, E3) ∞ η := by
    have h1 : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun n : E3 ↦ cF I.P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩) - 1) :=
      h9.contMDiff.sub contMDiff_const
    exact ((lamN_smooth I.P 0).wedge ((lamN_smooth I.P 1).wedge (lamN_smooth I.P 2))).fun_smul h1
  rw [hZ, ← TauCeti.mpullback_mextDeriv (hp1.of_le (by simp))
    ((TauCeti.isSmoothForm_def 1 η).mp (hηs.of_le (by simp)))]
  ext v
  rw [TauCeti.mpullback_apply]
  have h0 := apa6_alt4_zero (TauCeti.mextDeriv η) q.1.1
  rw [h0]
  simp

/-- **Step 1.** On `{g_s r_Y < r_c}`, `d(φ_app pulled back) = τ₀ ψ_prod`. -/
theorem apa6_inner_d {I : ConstructionInput} {L : L4Inputs I} {K : ℝ → ℝ}
    (S : ApproxSolution I L K) (F : Fam)
    (h9 : ContDiff ℝ ∞ (fun n : E3 ↦ cF I.P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩)))
    (hsm : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (L.coreMap F) S.φ))
    (q : CoreCover I.P I.AH) (hq : I.P.gs * I.AH.r q.1.2 < Scales.rc I.P) :
    atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (L.coreMap F) S.φ)) q =
      Scales.τ₀ I.P • atPoint (k := 4) (psiProd I.P I.AH) q := by
  set om := TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (L.coreMap F) S.φ with hom
  set Z : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3 :=
    fun q => aCore I F q • apa6Lam123 I.P I.AH q with hZ
  have hZs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ Z :=
    (apa6_lam123_smooth I.P I.AH).fun_smul (apa6_aCore_smooth_mfd I F h9)
  have hdec : om = (om + -Z) + Z := by funext y; simp
  have hd : TauCeti.mextDeriv om = TauCeti.mextDeriv (om + -Z) + TauCeti.mextDeriv Z := by
    conv_lhs => rw [hdec]
    exact TauCeti.IsSmoothForm.mextDeriv_add ((hsm.add hZs.neg).of_le (by simp)) (hZs.of_le (by simp))
  have hc : Continuous (fun y : CoreCover I.P I.AH => I.P.gs * I.AH.r y.1.2) :=
    continuous_const.mul (I.AH.r_continuous.comp (continuous_snd.comp continuous_subtype_val))
  have hev : ∀ᶠ y in nhds q, I.P.gs * I.AH.r y.1.2 < Scales.rc I.P :=
    (hc.tendsto q).eventually (gt_mem_nhds hq)
  set Y : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3 :=
    fun q => phiProd I.P I.AH q + Scales.mt I.P • S.φ₁ q with hYdef
  have hY : TauCeti.mextDeriv (om + -Z) q = TauCeti.mextDeriv Y q := by
    refine TauCeti.mextDeriv_congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    have h1 := S.core_eq F y hy.le
    have e : atPoint (k := 3) Z y =
        aCore I F y • w12 (lam I.P I.AH 0 y) (w11 (lam I.P I.AH 1 y) (lam I.P I.AH 2 y)) := rfl
    have h2 : atPoint (k := 3) om y = atPoint (k := 3) Y y +
        aCore I F y • w12 (lam I.P I.AH 0 y) (w11 (lam I.P I.AH 1 y) (lam I.P I.AH 2 y)) := h1
    show atPoint (k := 3) om y + -(atPoint (k := 3) Z y) = atPoint (k := 3) Y y
    rw [e, h2]; abel
  show TauCeti.mextDeriv om q = _
  rw [hd, Pi.add_apply, hY, apa6_Z_closed I F h9 q, add_zero]
  exact S.φ₁_eq q

theorem apa6_inv_dil {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]
    (Φ : E7 → M) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {c : ℝ} (hc : c ≠ 0) (p : E7)
    (h : (mfderiv 𝓘₇ 𝓘₇ Φ (c • p)).IsInvertible) :
    (mfderiv 𝓘₇ 𝓘₇ (fun p => Φ (c • p)) p).IsInvertible := by
  have hd : DifferentiableAt ℝ (fun p : E7 => c • p) p := differentiableAt_id.const_smul c
  have h1 : MDifferentiableAt 𝓘₇ 𝓘₇ (fun p : E7 => c • p) p := hd.mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘₇ 𝓘₇ Φ ((fun p : E7 => c • p) p) := (hΦ.mdifferentiable (by simp)) _
  have h3 := mfderiv_comp p h2 h1
  have e : mfderiv 𝓘₇ 𝓘₇ (fun p : E7 => c • p) p = c • ContinuousLinearMap.id ℝ E7 := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id p).const_smul c).fderiv
  have hc' : (c • ContinuousLinearMap.id ℝ E7).IsInvertible :=
    ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 c hc), by ext v; simp⟩
  have h4 : mfderiv 𝓘₇ 𝓘₇ (fun p => Φ (c • p)) p =
      (mfderiv 𝓘₇ 𝓘₇ Φ (c • p)).comp (c • ContinuousLinearMap.id ℝ E7) := by
    rw [← e]; exact h3
  rw [h4]
  obtain ⟨e1, he1⟩ := h
  obtain ⟨e2, he2⟩ := hc'
  refine ⟨e2.trans e1, ?_⟩
  rw [← he1, ← he2]
  rfl

end AtlasPartsAux6
end Approx
end EinsteinSmallDiameter
