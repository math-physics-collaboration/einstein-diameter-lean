import EinsteinSmallDiameter.Existence.ChartSystemAuxSym
import EinsteinSmallDiameter.Existence.ChartSystemPieces
import EinsteinSmallDiameter.Existence.ChartSystemAuxAdm
import EinsteinSmallDiameter.Existence.DiracSchauder

/-!
# Quasilinear model system (helper of `ChartSystem.lean`): proof of `model_nonlinear_system`

Coefficients `E` (`csnlE`, the second row of `d(DΘ_bg ũ) - d(Θ(bg+ũ))`) and `f` (`csnlF`), the pointwise
algebra `csnl_point`, and the `d∘d = 0` consequence `csnl_row2`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "V35" => EuclideanSpace ℝ (Fin 35)
local notation "W63" => EuclideanSpace ℝ (Fin 63)
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "R7" => EuclideanSpace ℝ (Fin 7)

noncomputable def csnlXi (j : Fin 7) : Alt 4 →L[ℝ] Alt 5 :=
  csymAlt4.comp (StrongDual.smulRightL ℝ E7 (Alt 4) (E7.coord j))

theorem csnlXi_apply (j : Fin 7) (a : Alt 4) :
    csnlXi j a = csymAlt4 ((E7.coord j).smulRight a) := rfl

noncomputable def csnlIota : Alt 5 →L[ℝ] (Alt 4 × Alt 5 × Alt 1) :=
  (ContinuousLinearMap.inr ℝ (Alt 4) (Alt 5 × Alt 1)).comp (ContinuousLinearMap.inl ℝ (Alt 5) (Alt 1))

theorem csnlIota_apply (a : Alt 5) : csnlIota a = (0, a, 0) := rfl

theorem csnl_dsum (S : Alt 3 →L[ℝ] Alt 4) (M : E7 →L[ℝ] Alt 3) :
    csymAlt4 (S.comp M) = ∑ j, csnlXi j (S (M (E7.e j))) := by
  have hDz : S.comp M = ∑ j, (E7.coord j).smulRight (S (M (E7.e j))) := by
    ext1 v
    conv_lhs => rw [ContinuousLinearMap.comp_apply, E7.eq_sum_e v]
    simp [map_sum, map_smul]
  rw [hDz, map_sum]
  rfl

/-- The `E`-coefficient. -/
noncomputable def csnlE (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63)
    (j : Fin 7) (w z : Alt 3) : V35 →L[ℝ] W63 :=
  (cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63).comp (csnlIota.comp ((csnlXi j).comp
    ((csymTh (w + z) - csymTh w).comp (cf.symm : V35 →L[ℝ] Alt 3))))

theorem csnlE_smooth (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63) (j : Fin 7) :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt 3 => csnlE cf cg j q.1 q.2)
      {q | IsPositive q.1 ∧ IsPositive (q.1 + q.2)} := by
  rw [contDiffOn_clm_apply]
  intro v
  set s : Set (Alt 3 × Alt 3) := {q | IsPositive q.1 ∧ IsPositive (q.1 + q.2)} with hs
  have h1 : ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt 3 => csymTh (q.1 + q.2)) s :=
    csym_contDiffOn_Th.comp (contDiffOn_fst.add contDiffOn_snd) (fun q hq => hq.2)
  have h0 : ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt 3 => csymTh q.1) s :=
    csym_contDiffOn_Th.comp contDiffOn_fst (fun q hq => hq.1)
  have h := ((cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63).comp (csnlIota.comp (csnlXi j))).contDiff.comp_contDiffOn
    ((h1.sub h0).clm_apply (contDiffOn_const (c := cf.symm v)))
  exact h

/-- `(w, ζ) ↦ DΘ_w ζ`. -/
noncomputable def csnlH (q : Alt 3 × Alt 3) : Alt 4 := csymTh q.1 q.2

theorem csnlH_smooth : ContDiffOn ℝ ∞ csnlH {q : Alt 3 × Alt 3 | IsPositive q.1} :=
  (csym_contDiffOn_Th.comp contDiffOn_fst (fun q hq => hq)).clm_apply contDiffOn_snd

/-- The zero-order coefficient of the quasilinear system. -/
noncomputable def csnlF (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63) (τ : ℝ) (w : Alt 3)
    (L : E7 →L[ℝ] Alt 3) (z : Alt 3) : W63 :=
  cg (τ • Theta (w + z) - csymAlt3 L,
    csymAlt4 (((fderiv ℝ csnlH (w, z)).comp ((ContinuousLinearMap.inl ℝ (Alt 3) (Alt 3)).comp L)) -
      (csymTh (w + z)).comp L), 0)

theorem csnlF_smooth (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63) (τ : ℝ) :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) × Alt 3 => csnlF cg τ q.1 q.2.1 q.2.2)
      {q | IsPositive q.1 ∧ IsPositive (q.1 + q.2.2)} := by
  set s : Set (Alt 3 × (E7 →L[ℝ] Alt 3) × Alt 3) := {q | IsPositive q.1 ∧ IsPositive (q.1 + q.2.2)} with hs
  have hw : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) × Alt 3 => q.1) s := contDiffOn_fst
  have hL : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) × Alt 3 => q.2.1) s :=
    contDiffOn_fst.comp contDiffOn_snd (fun _ _ => mem_univ _)
  have hz : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) × Alt 3 => q.2.2) s :=
    contDiffOn_snd.comp contDiffOn_snd (fun _ _ => mem_univ _)
  have hwz : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) × Alt 3 => q.1 + q.2.2) s := hw.add hz
  have hTh : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) × Alt 3 => Theta (q.1 + q.2.2)) s :=
    contDiffOn_Theta.comp hwz (fun q hq => hq.2)
  have hT1 : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) × Alt 3 => csymTh (q.1 + q.2.2)) s :=
    csym_contDiffOn_Th.comp hwz (fun q hq => hq.2)
  have hopen : IsOpen {q : Alt 3 × Alt 3 | IsPositive q.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have hDH : ContDiffOn ℝ ∞ (fderiv ℝ csnlH) {q : Alt 3 × Alt 3 | IsPositive q.1} :=
    csnlH_smooth.fderiv_of_isOpen hopen (by simp)
  have hDH1 : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) × Alt 3 => fderiv ℝ csnlH (q.1, q.2.2)) s :=
    hDH.comp (hw.prodMk hz) (fun q hq => hq.1)
  have hIL : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) × Alt 3 =>
      (ContinuousLinearMap.inl ℝ (Alt 3) (Alt 3)).comp q.2.1) s := by
    rw [contDiffOn_clm_apply]
    intro v
    exact (ContinuousLinearMap.inl ℝ (Alt 3) (Alt 3)).contDiff.comp_contDiffOn
      (hL.clm_apply contDiffOn_const)
  have hR1 := hDH1.clm_comp hIL
  have hR2 := hT1.clm_comp hL
  have hA3 : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) × Alt 3 => csymAlt3 q.2.1) s :=
    csym_contDiff_Alt3.comp_contDiffOn hL
  have hA4 := csym_contDiff_Alt4.comp_contDiffOn (hR1.sub hR2)
  exact (cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63).contDiff.comp_contDiffOn
    (ContDiffOn.prodMk ((hTh.const_smul τ).sub hA3) (ContDiffOn.prodMk hA4 contDiffOn_const))

theorem csnl_map_sub (A B : E7 →L[ℝ] Alt 4) : csymAlt4 (A - B) = csymAlt4 A - csymAlt4 B := by
  have h : A - B + B = A := by ext1 v; simp
  rw [eq_sub_iff_add_eq, ← map_add, h]

/-- Pointwise algebra of the quasilinear system. -/
theorem csnl_point (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63) (τ : ℝ)
    (w z : Alt 3) (L M : E7 →L[ℝ] Alt 3) (v3 : Alt 1)
    (hv3 : v3 = 0)
    (hrow1 : csymAlt3 M = τ • Theta (w + z) - csymAlt3 L)
    (hrow2 : csymAlt4 ((csymTh (w + z)).comp (L + M)) = 0) :
    cg (csymAlt3 M, csymAlt4 (((fderiv ℝ csnlH (w, z)).comp ((ContinuousLinearMap.inl ℝ (Alt 3) (Alt 3)).comp L)) +
        (csymTh w).comp M), v3) +
      ∑ j, csnlE cf cg j w z (cf (M (E7.e j))) = csnlF cg τ w L z := by
  subst hv3
  have hsum : ∑ j, csnlE cf cg j w z (cf (M (E7.e j))) =
      cg (csnlIota (csymAlt4 ((csymTh (w + z) - csymTh w).comp M))) := by
    rw [csnl_dsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [csnlE]
  rw [hsum, ← map_add]
  unfold csnlF
  congr 1
  rw [csnlIota_apply]
  have h2 : csymAlt4 ((csymTh (w + z)).comp M) = - csymAlt4 ((csymTh (w + z)).comp L) := by
    rw [ContinuousLinearMap.comp_add, map_add] at hrow2
    exact eq_neg_of_add_eq_zero_right hrow2
  rw [hrow1]
  refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
  simp only [Prod.snd_add, Prod.fst_add]
  have : (csymTh (w + z) - csymTh w).comp M = (csymTh (w + z)).comp M - (csymTh w).comp M := by
    ext1 v; simp
  rw [this]
  rw [csnl_map_sub, map_add, csnl_map_sub, h2]
  abel1

theorem csnlE_norm_le (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63)
    (j : Fin 7) (w z : Alt 3) :
    ‖csnlE cf cg j w z‖ ≤ ‖(cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)‖ * ‖csnlIota‖ * ‖csnlXi j‖ *
      ‖csymTh (w + z) - csymTh w‖ * ‖(cf.symm : V35 →L[ℝ] Alt 3)‖ := by
  unfold csnlE
  calc _ ≤ ‖(cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)‖ * ‖csnlIota.comp ((csnlXi j).comp
        ((csymTh (w + z) - csymTh w).comp (cf.symm : V35 →L[ℝ] Alt 3)))‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)‖ * (‖csnlIota‖ * (‖csnlXi j‖ *
        (‖csymTh (w + z) - csymTh w‖ * ‖(cf.symm : V35 →L[ℝ] Alt 3)‖))) := by
      gcongr
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := by ring

/-- `d ∘ d = 0` consequence: the second-row identity of the quasilinear system. -/
theorem csnl_row2 {U : Set E7} (hU : IsOpen U) (bg ũ : TauCeti.RoughForm 𝓘(ℝ, E7) E7 ℝ 3) (τ : ℝ) (hτ : τ ≠ 0)
    (hbg : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) bg p) U)
    (hũ : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) ũ p) U)
    (hβpos : ∀ p ∈ U, IsPositive (atPoint (k := 3) bg p + atPoint (k := 3) ũ p))
    (heq : ∀ p ∈ U, atPoint (k := 4) (TauCeti.mextDeriv (fun y => bg y + ũ y)) p =
      τ • Theta (atPoint (k := 3) bg p + atPoint (k := 3) ũ p)) :
    ∀ p ∈ U, csymAlt4 ((csymTh (atPoint (k := 3) bg p + atPoint (k := 3) ũ p)).comp
      (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p + fderiv ℝ (fun q : E7 => atPoint (k := 3) ũ q) p)) = 0 := by
  set β : TauCeti.RoughForm 𝓘(ℝ, E7) E7 ℝ 3 := fun y => bg y + ũ y with hβdef
  have hβ : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) β p) U := hbg.add hũ
  have hΘ1 : ContDiffOn ℝ 1 Theta {w : Alt 3 | IsPositive w} := contDiffOn_Theta.of_le (by simp)
  have hdβ : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 4) (TauCeti.mextDeriv β) p) U := by
    have h1 : ContDiffOn ℝ 1 (fun p : E7 => τ • Theta (atPoint (k := 3) bg p + atPoint (k := 3) ũ p)) U :=
      ((hΘ1.comp hβ (fun p hp => hβpos p hp))).const_smul τ
    exact h1.congr heq
  have h0 := mextDeriv_mextDeriv_eq_zero_of_C1 U hU β hβ hdβ
  intro p hp
  have h00 := h0 p hp
  have e2 : atPoint (k := 3 + 2) (TauCeti.mextDeriv (TauCeti.mextDeriv β)) p =
      csymAlt4 (fderiv ℝ (fun y : E7 => atPoint (k := 4) (TauCeti.mextDeriv β) y) p) :=
    (TauCeti.mextDeriv_eq_extDeriv (E := E7) (F := ℝ) (k := 4) (TauCeti.mextDeriv β) p).trans rfl
  have hbgd : DifferentiableAt ℝ (fun q : E7 => atPoint (k := 3) bg q) p :=
    (hbg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)
  have hũd : DifferentiableAt ℝ (fun q : E7 => atPoint (k := 3) ũ q) p :=
    (hũ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)
  have hΘd : DifferentiableAt ℝ Theta (atPoint (k := 3) bg p + atPoint (k := 3) ũ p) :=
    (hΘ1.differentiableOn one_ne_zero _ (hβpos p hp)).differentiableAt
      (isOpen_setOf_isPositive.mem_nhds (hβpos p hp))
  have hev : (fun y : E7 => atPoint (k := 4) (TauCeti.mextDeriv β) y) =ᶠ[nhds p]
      (fun y : E7 => τ • Theta (atPoint (k := 3) bg y + atPoint (k := 3) ũ y)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hp) heq
  have hchain : fderiv ℝ (fun y : E7 => τ • Theta (atPoint (k := 3) bg y + atPoint (k := 3) ũ y)) p =
      τ • (csymTh (atPoint (k := 3) bg p + atPoint (k := 3) ũ p)).comp
        (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p + fderiv ℝ (fun q : E7 => atPoint (k := 3) ũ q) p) := by
    have hadd : fderiv ℝ (fun y : E7 => atPoint (k := 3) bg y + atPoint (k := 3) ũ y) p =
        fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p + fderiv ℝ (fun q : E7 => atPoint (k := 3) ũ q) p :=
      fderiv_add hbgd hũd
    have hh : HasFDerivAt (fun y : E7 => Theta (atPoint (k := 3) bg y + atPoint (k := 3) ũ y))
        ((fderiv ℝ Theta (atPoint (k := 3) bg p + atPoint (k := 3) ũ p)).comp
          (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p + fderiv ℝ (fun q : E7 => atPoint (k := 3) ũ q) p)) p :=
      HasFDerivAt.comp p (g := Theta) (f := fun y : E7 => atPoint (k := 3) bg y + atPoint (k := 3) ũ y)
        hΘd.hasFDerivAt (hbgd.hasFDerivAt.add hũd.hasFDerivAt)
    exact (hh.const_smul τ).fderiv
  rw [e2, hev.fderiv_eq, hchain, map_smul] at h00
  exact (smul_eq_zero.mp h00).resolve_left hτ


/-- **`model_nonlinear_system`** (statement of `ChartSystem.lean`). -/
theorem csnl_model_nonlinear_system {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : 0 < c₀) :
    ∃ cf : Alt 3 ≃L[ℝ] V35, ∀ Cu : ℝ, ∃ CE rE : ℝ, 1 ≤ CE ∧ 0 < rE ∧
    ∀ (bg ũ : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (τ s : ℝ), AdmissibleBg c₀ C₀ α bg → τ ≠ 0 →
    ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) ũ p) (ball 0 c₀) →
    (∀ p ∈ ball (0 : E7) c₀, ‖atPoint (k := 3) ũ p‖ ≤ Cu * s) → 0 ≤ s → s ≤ rE →
    (∀ p ∈ ball (0 : E7) c₀, atPoint (k := 4) (TauCeti.mextDeriv (fun y => bg y + ũ y)) p =
      τ • Theta (atPoint (k := 3) bg p + atPoint (k := 3) ũ p)) →
    (∀ p ∈ ball (0 : E7) c₀, (dTComponents bg ũ p).2.2 = 0) →
    ∃ (Ah : Fin 7 → R7 → (V35 →L[ℝ] W63)) (Kh : Fin 7 → R7 → (W63 →L[ℝ] V35))
      (gh : R7 → Matrix (Fin 7) (Fin 7) ℝ) (Eh : Fin 7 → R7 → V35 → (V35 →L[ℝ] W63))
      (Bh : R7 → V35 → (V35 →L[ℝ] W63)) (fh : R7 → V35 → W63),
      let u : R7 → V35 := fun q => cf (atPoint (k := 3) ũ (show E7 from q))
      (∀ j, ContDiffOn ℝ ∞ (Ah j) (ball 0 c₀)) ∧ (∀ i, ContDiffOn ℝ ∞ (Kh i) (ball 0 c₀)) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ j, ‖Ah j p‖ ≤ CE ∧ ‖Kh j p‖ ≤ CE) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, (Kh i p).comp (Ah j p) + (Kh j p).comp (Ah i p) =
        (2 * gh p i j) • ContinuousLinearMap.id ℝ _) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, gh p i j = gh p j i) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ ξ : Fin 7 → ℝ, CE⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, gh p i j * ξ i * ξ j ∧
        ∑ i, ∑ j, gh p i j * ξ i * ξ j ≤ CE * ∑ i, ξ i ^ 2) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun q : R7 × V35 => Eh j q.1 q.2) (ball 0 c₀ ×ˢ ball 0 (CE * rE))) ∧
      ContDiffOn ℝ ∞ (fun q : R7 × V35 => Bh q.1 q.2) (ball 0 c₀ ×ˢ ball 0 (CE * rE)) ∧
      ContDiffOn ℝ ∞ (fun q : R7 × V35 => fh q.1 q.2) (ball 0 c₀ ×ˢ ball 0 (CE * rE)) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ j w, ‖w‖ < CE * rE → ‖Eh j p w‖ ≤ CE * ‖w‖) ∧
      (∀ p ∈ ball (0 : R7) c₀, ‖u p‖ ≤ CE * s ∧ ‖u p‖ < CE * rE) ∧
      ∀ p ∈ ball (0 : R7) c₀,
        ∑ j, (Ah j p + Eh j p (u p)) (pd u j p) + Bh p (u p) (u p) = fh p (u p) := by
  obtain ⟨cf, cg, symA, symK, symG, symB, hAs, hKs, hGs, hBs, hfac, hsym, hbd, hid⟩ :=
    csas_chart_symbol_system
  refine ⟨cf, fun Cu => ?_⟩
  obtain ⟨Λ₁, hΛ₁, hb⟩ := hbd C₀
  obtain ⟨r, hr, L, hL0, hLip⟩ := theta_fderiv_lipschitz_admissible C₀
  set k1 : ℝ := ‖(cf.symm : V35 →L[ℝ] Alt 3)‖ with hk1
  set kf : ℝ := ‖(cf : Alt 3 →L[ℝ] V35)‖ with hkf
  set kE : ℝ := ‖(cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)‖ * ‖csnlIota‖ * (∑ j, ‖csnlXi j‖) * L * k1 * k1
    with hkE
  have hk1n : 0 ≤ k1 := by rw [hk1]; exact ContinuousLinearMap.opNorm_nonneg _
  have hkfn : 0 ≤ kf := by rw [hkf]; exact ContinuousLinearMap.opNorm_nonneg _
  have hkEn : 0 ≤ kE := by
    have h1 : 0 ≤ ∑ j, ‖csnlXi j‖ := Finset.sum_nonneg fun j _ => ContinuousLinearMap.opNorm_nonneg _
    have h2 : 0 ≤ ‖(cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)‖ := ContinuousLinearMap.opNorm_nonneg _
    have h3 : 0 ≤ ‖csnlIota‖ := ContinuousLinearMap.opNorm_nonneg _
    rw [hkE]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2 h3) h1) hL0) hk1n) hk1n
  have hCu0 : 0 ≤ |Cu| := abs_nonneg _
  set CE : ℝ := 1 + Λ₁ + 2 * kf * |Cu| + kE with hCE
  have hCE1 : 1 ≤ CE := by
    have : 0 ≤ kf * |Cu| := mul_nonneg hkfn hCu0
    linarith
  have hCEpos : 0 < CE := by linarith
  set rE : ℝ := min (r / (CE * (k1 + 1))) (r / (|Cu| + 1)) with hrE
  have hrEpos : 0 < rE := lt_min (by positivity) (by positivity)
  refine ⟨CE, rE, hCE1, hrEpos, ?_⟩
  intro bg ũ τ s hadm hτ hũ hbd' hs hsr heq hgauge
  have hCErE : CE * rE ≤ r / (k1 + 1) := by
    calc CE * rE ≤ CE * (r / (CE * (k1 + 1))) := mul_le_mul_of_nonneg_left (min_le_left _ _) hCEpos.le
      _ = r / (k1 + 1) := by field_simp
  have hzr : ∀ w₀ : V35, ‖w₀‖ < CE * rE → ‖(cf.symm : V35 →L[ℝ] Alt 3) w₀‖ ≤ r := by
    intro w₀ h
    have h1 : ‖(cf.symm : V35 →L[ℝ] Alt 3) w₀‖ ≤ k1 * ‖w₀‖ := (cf.symm : V35 →L[ℝ] Alt 3).le_opNorm w₀
    have h2 : k1 * ‖w₀‖ ≤ k1 * (r / (k1 + 1)) :=
      mul_le_mul_of_nonneg_left (h.le.trans hCErE) hk1n
    have h3 : k1 * (r / (k1 + 1)) ≤ r := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hũr : ∀ p ∈ ball (0 : E7) c₀, ‖atPoint (k := 3) ũ p‖ ≤ r := by
    intro p hp
    have h1 := hbd' p hp
    have h2 : Cu * s ≤ |Cu| * s := mul_le_mul_of_nonneg_right (le_abs_self _) hs
    have h3 : |Cu| * s ≤ |Cu| * (r / (|Cu| + 1)) :=
      mul_le_mul_of_nonneg_left (hsr.trans (min_le_right _ _)) hCu0
    have h4 : |Cu| * (r / (|Cu| + 1)) ≤ r := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hbgpos : ∀ p ∈ ball (0 : E7) c₀, IsPositive (atPoint (k := 3) bg p + atPoint (k := 3) ũ p) :=
    fun p hp => (hLip _ (hadm.pos p hp) (hadm.metric p hp) _ (hũr p hp)).1
  have hDbg : ContDiffOn ℝ ∞ (fderiv ℝ (fun p : E7 => atPoint (k := 3) bg p)) (ball 0 c₀) :=
    hadm.smooth.fderiv_of_isOpen isOpen_ball (by simp)
  have hSbg : ContDiffOn ℝ ∞ (fun q : R7 × V35 => atPoint (k := 3) bg (show E7 from q.1))
      (ball 0 c₀ ×ˢ ball 0 (CE * rE)) := hadm.smooth.comp contDiffOn_fst (fun q hq => hq.1)
  have hSDbg : ContDiffOn ℝ ∞ (fun q : R7 × V35 => fderiv ℝ (fun p : E7 => atPoint (k := 3) bg p) (show E7 from q.1))
      (ball 0 c₀ ×ˢ ball 0 (CE * rE)) := hDbg.comp contDiffOn_fst (fun q hq => hq.1)
  have hScf : ContDiffOn ℝ ∞ (fun q : R7 × V35 => (cf.symm : V35 →L[ℝ] Alt 3) q.2)
      (ball 0 c₀ ×ˢ ball 0 (CE * rE)) :=
    (cf.symm : V35 →L[ℝ] Alt 3).contDiff.comp_contDiffOn contDiffOn_snd
  have hSpos : ∀ q ∈ ball (0 : R7) c₀ ×ˢ ball (0 : V35) (CE * rE),
      IsPositive (atPoint (k := 3) bg (show E7 from q.1)) ∧
      IsPositive (atPoint (k := 3) bg (show E7 from q.1) + (cf.symm : V35 →L[ℝ] Alt 3) q.2) := by
    intro q hq
    have hp : q.1 ∈ ball (0 : E7) c₀ := hq.1
    have hw : ‖q.2‖ < CE * rE := by simpa using hq.2
    exact ⟨hadm.pos _ hp, (hLip _ (hadm.pos _ hp) (hadm.metric _ hp) _ (hzr _ hw)).1⟩
  refine ⟨fun j p => symA (atPoint (k := 3) bg (show E7 from p)) j,
    fun j p => symK (atPoint (k := 3) bg (show E7 from p)) j,
    fun p => symG (atPoint (k := 3) bg (show E7 from p)),
    fun j p w₀ => csnlE cf cg j (atPoint (k := 3) bg (show E7 from p)) ((cf.symm : V35 →L[ℝ] Alt 3) w₀),
    fun p w₀ => symB (atPoint (k := 3) bg (show E7 from p))
      (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) (show E7 from p)),
    fun p w₀ => csnlF cg τ (atPoint (k := 3) bg (show E7 from p))
      (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) (show E7 from p)) ((cf.symm : V35 →L[ℝ] Alt 3) w₀),
    ?_⟩
  intro u
  have hΛCE : Λ₁ ≤ CE := by
    have : 0 ≤ kf * |Cu| := mul_nonneg hkfn hCu0
    linarith
  refine ⟨fun j => (hAs j).comp hadm.smooth (fun p hp => hadm.pos p hp),
    fun j => (hKs j).comp hadm.smooth (fun p hp => hadm.pos p hp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp j
    have := (hb _ (hadm.pos p hp) (hadm.metric p hp)).1 j
    exact ⟨this.1.trans hΛCE, this.2.trans hΛCE⟩
  · intro p hp i j
    exact hfac _ (hadm.pos p hp) i j
  · intro p hp i j
    exact hsym _ (hadm.pos p hp) i j
  · intro p hp ξ
    obtain ⟨h1, h2⟩ := (hb _ (hadm.pos p hp) (hadm.metric p hp)).2 ξ
    have hs0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨le_trans ?_ h1, h2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ hΛ₁ hΛCE) hs0
    · exact mul_le_mul_of_nonneg_right hΛCE hs0
  · intro j
    have hh := (csnlE_smooth cf cg j).comp (hSbg.prodMk hScf) (fun q hq => hSpos q hq)
    exact hh
  · have hh := hBs.comp (hSbg.prodMk hSDbg) (fun q hq => ⟨(hSpos q hq).1, mem_univ _⟩)
    exact hh
  · have hh := (csnlF_smooth cg τ).comp (hSbg.prodMk (hSDbg.prodMk hScf)) (fun q hq => hSpos q hq)
    exact hh
  · intro p hp j w hw
    have hp' : p ∈ ball (0 : E7) c₀ := hp
    have h1 := csnlE_norm_le cf cg j (atPoint (k := 3) bg p) ((cf.symm : V35 →L[ℝ] Alt 3) w)
    have h2 := (hLip _ (hadm.pos p hp') (hadm.metric p hp') _ (hzr w hw)).2
    have h3 : ‖(cf.symm : V35 →L[ℝ] Alt 3) w‖ ≤ k1 * ‖w‖ := (cf.symm : V35 →L[ℝ] Alt 3).le_opNorm w
    have h4 : ‖csnlXi j‖ ≤ ∑ j, ‖csnlXi j‖ :=
      Finset.single_le_sum (f := fun j => ‖csnlXi j‖) (fun j _ => ContinuousLinearMap.opNorm_nonneg _) (Finset.mem_univ j)
    have h5 : ‖csymTh (atPoint (k := 3) bg p + (cf.symm : V35 →L[ℝ] Alt 3) w) - csymTh (atPoint (k := 3) bg p)‖ ≤
        L * (k1 * ‖w‖) := h2.trans (mul_le_mul_of_nonneg_left h3 hL0)
    calc _ ≤ _ := h1
      _ ≤ ‖(cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)‖ * ‖csnlIota‖ * (∑ j, ‖csnlXi j‖) * (L * (k1 * ‖w‖)) * k1 := by
        gcongr
      _ = kE * ‖w‖ := by rw [hkE]; ring
      _ ≤ CE * ‖w‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have : 0 ≤ kf * |Cu| := mul_nonneg hkfn hCu0
        linarith
  · intro p hp
    have hp' : p ∈ ball (0 : E7) c₀ := hp
    have h1 : ‖cf (atPoint (k := 3) ũ p)‖ ≤ kf * ‖atPoint (k := 3) ũ p‖ :=
      (cf : Alt 3 →L[ℝ] V35).le_opNorm _
    have h2 := hbd' p hp'
    have h3 : Cu * s ≤ |Cu| * s := mul_le_mul_of_nonneg_right (le_abs_self _) hs
    have h4 : kf * ‖atPoint (k := 3) ũ p‖ ≤ kf * (|Cu| * s) :=
      mul_le_mul_of_nonneg_left (h2.trans h3) hkfn
    have h5 : |Cu| * s ≤ |Cu| * rE := mul_le_mul_of_nonneg_left hsr hCu0
    have h6 : kf * (|Cu| * s) ≤ kf * (|Cu| * rE) := mul_le_mul_of_nonneg_left h5 hkfn
    have hkk : 0 ≤ kf * |Cu| := mul_nonneg hkfn hCu0
    refine ⟨?_, ?_⟩
    · show ‖cf (atPoint (k := 3) ũ p)‖ ≤ CE * s
      nlinarith [mul_nonneg hkk hs, mul_nonneg hkEn hs, mul_nonneg hΛ₁.le hs]
    · show ‖cf (atPoint (k := 3) ũ p)‖ < CE * rE
      nlinarith [mul_pos hrEpos hCEpos, mul_nonneg hkk hrEpos.le, mul_nonneg hkEn hrEpos.le,
        mul_nonneg hΛ₁.le hrEpos.le]
  · intro p hp
    have hp' : p ∈ ball (0 : E7) c₀ := hp
    have hpos := hadm.pos p hp'
    have hbgd : DifferentiableAt ℝ (fun q : E7 => atPoint (k := 3) bg q) p :=
      (hadm.smooth.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hp')
    have hũd : DifferentiableAt ℝ (fun q : E7 => atPoint (k := 3) ũ q) p :=
      (hũ.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hp')
    set w := atPoint (k := 3) bg p with hw
    set z := atPoint (k := 3) ũ p with hz
    set L' := fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p with hL'
    set M := fderiv ℝ (fun q : E7 => atPoint (k := 3) ũ q) p with hM
    have hidp := hid (ball 0 c₀) bg ũ isOpen_ball (hadm.smooth.of_le (by simp)) hadm.pos hũ p hp'
    have hjet := csym_dT_jet hpos hbgd hũd
    have hg3 := hgauge p hp'
    -- row 1
    have hrow1 : csymAlt3 M = τ • Theta (w + z) - csymAlt3 L' := by
      have e : atPoint (k := 4) (TauCeti.mextDeriv (fun y => bg y + ũ y)) p =
          csymAlt3 (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q + atPoint (k := 3) ũ q) p) :=
        (TauCeti.mextDeriv_eq_extDeriv (E := E7) (F := ℝ) (k := 3) (fun y => bg y + ũ y) p).trans rfl
      have h := heq p hp'
      rw [e] at h
      have hadd : fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q + atPoint (k := 3) ũ q) p = L' + M :=
        fderiv_add hbgd hũd
      rw [hadd, map_add] at h
      exact eq_sub_of_add_eq' h
    have hrow2 := csnl_row2 isOpen_ball bg ũ τ hτ (hadm.smooth.of_le (by simp)) hũ hbgpos heq p hp'
    have hH : DifferentiableAt ℝ csnlH (w, z) :=
      (csnlH_smooth.contDiffAt ((isOpen_setOf_isPositive.preimage continuous_fst).mem_nhds
        (show IsPositive (w, z).1 from hpos))).differentiableAt (by simp)
    have hpair : HasFDerivAt (fun w' : Alt 3 => (w', z)) (ContinuousLinearMap.inl ℝ (Alt 3) (Alt 3)) w := by
      have h : HasFDerivAt (fun w' : Alt 3 => (w', z))
          ((ContinuousLinearMap.id ℝ (Alt 3)).prod (0 : Alt 3 →L[ℝ] Alt 3)) w :=
        (hasFDerivAt_id (𝕜 := ℝ) w).prodMk (hasFDerivAt_const (𝕜 := ℝ) z w)
      have e : ContinuousLinearMap.inl ℝ (Alt 3) (Alt 3) = (ContinuousLinearMap.id ℝ (Alt 3)).prod 0 := by
        ext <;> simp
      rw [e]; exact h
    have hR1 : fderiv ℝ (fun w' => csymTh w' z) w =
        (fderiv ℝ csnlH (w, z)).comp (ContinuousLinearMap.inl ℝ (Alt 3) (Alt 3)) :=
      (HasFDerivAt.comp (g := csnlH) (f := fun w' : Alt 3 => (w', z)) w hH.hasFDerivAt hpair).fderiv
    have hdT : dTComponents bg ũ p = (csymAlt3 M, csymAlt4 (((fderiv ℝ csnlH (w, z)).comp
        ((ContinuousLinearMap.inl ℝ (Alt 3) (Alt 3)).comp L')) + (csymTh w).comp M),
        (dTComponents bg ũ p).2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · rw [hjet]; simp [csymPhi0, csymPhi1] <;> rfl
      · rw [hjet]
        simp only [csymPhi0, csymPhi1, Prod.snd_add, Prod.fst_add, map_add]
        rw [hR1, ContinuousLinearMap.comp_assoc]
    have key := csnl_point cf cg τ w z L' M (dTComponents bg ũ p).2.2 hg3 hrow1 hrow2
    rw [← hdT] at key
    have hpd : ∀ j : Fin 7, pd (fun q : R7 => cf (atPoint (k := 3) ũ (show E7 from q))) j p =
        cf (M (E7.e j)) := by
      intro j
      have h0 : pd (fun q : R7 => cf (atPoint (k := 3) ũ (show E7 from q))) j p =
          cf (fderiv ℝ (fun q : E7 => atPoint (k := 3) ũ q) p (EuclideanSpace.single j 1)) := by
        unfold pd
        have := ContinuousLinearEquiv.comp_fderiv (𝕜 := ℝ) (iso := cf)
          (f := fun q : E7 => atPoint (k := 3) ũ q) (x := p)
        exact congrArg (fun L => L (EuclideanSpace.single j 1)) this
      have hsingle : (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 7)) = E7.e j := by
        refine (E7.ext fun i => ?_).symm
        show (if i = j then (1:ℝ) else 0) = (EuclideanSpace.single j (1:ℝ) : EuclideanSpace ℝ (Fin 7)) i
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [h0, hsingle]
    show ∑ j, (symA w j + csnlE cf cg j w ((cf.symm : V35 →L[ℝ] Alt 3) (cf z)))
        (pd (fun q : R7 => cf (atPoint (k := 3) ũ (show E7 from q))) j p) + symB w L' (cf z) =
      csnlF cg τ w L' ((cf.symm : V35 →L[ℝ] Alt 3) (cf z))
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, hpd,
      ContinuousLinearMap.add_apply, Finset.sum_add_distrib]
    simp only [hpd] at hidp
    rw [hidp] at key
    rw [← key]
    abel

end Existence
end EinsteinSmallDiameter
