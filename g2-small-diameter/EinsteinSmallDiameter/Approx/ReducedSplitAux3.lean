import EinsteinSmallDiameter.Approx.ReducedParts
import EinsteinSmallDiameter.Approx.ReducedSplitAux2
import EinsteinSmallDiameter.Existence.SpacesIntegralsAux
import EinsteinSmallDiameter.Existence.PackageFieldsAux
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxA2

/-!
# `kd_early`, `red_early`: boundedness on the compact manifold of continuous pointwise norms
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Set

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `formNorm` of a continuous `k`-form is bounded on the compact manifold. -/
theorem rs3_formNorm_bdd (D : G2Datum) {k : ℕ} (κ' : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hκ : TauCeti.IsSmoothForm 𝓘₇ 0 κ') :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, formNorm (D.φ z) (atPoint κ' z) ≤ B := by
  have hφ0 : TauCeti.IsSmoothForm 𝓘₇ 0 D.φ := D.smooth.of_le (by simp)
  have hcont : Continuous (fun x : D.M => formNorm (D.φ x) (κ' x)) := by
    have h := sia_continuous_natural (M := D.M) (k₁ := k) (k₂ := k)
      (fun w a _ => formNorm w a) (sia_continuousOn_formNorm (k := k)) ?_ D.φ
      hφ0 D.positive κ' hκ κ' hκ
    · exact h
    · intro w hw B a b
      exact sia_formNorm_natural hw B a
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  have := hC z (mem_univ z)
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-- Boundedness of `|∗_φ(a − τ DΘ_φ b)|_φ` for continuous forms `a`, `b`. -/
theorem rs3_starP_bdd (D : G2Datum) (τ : ℝ) (a : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (ha : TauCeti.IsSmoothForm 𝓘₇ 0 a) (b : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hb : TauCeti.IsSmoothForm 𝓘₇ 0 b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, formNorm (D.φ z)
      (starφ (D.φ z) Models.four_add_three (atPoint (k := 4) a z - τ • fderiv ℝ Theta (D.φ z) (b z))) ≤ B := by
  have hφ0 : TauCeti.IsSmoothForm 𝓘₇ 0 D.φ := D.smooth.of_le (by simp)
  set G : Alt 3 → Alt 4 → Alt 3 → ℝ := fun w a b =>
    formNorm w (starφ w Models.four_add_three (a - τ • fderiv ℝ Theta w b)) with hG
  have hcont : Continuous (fun x : D.M => G (D.φ x) (a x) (b x)) := by
    refine sia_continuous_natural (M := D.M) (k₁ := 4) (k₂ := 3) G ?_ ?_ D.φ
      hφ0 D.positive a ha b hb
    · set S : Set (Alt 3 × Alt 4 × Alt 3) := {p | IsPositive p.1} with hS
      have f1 : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 4 × Alt 3 => (fderiv ℝ Theta p.1 p.2.2 : Alt 4)) S := by
        have h := csn_contDiffOn_fderivTheta.comp
          (f := fun p : Alt 3 × Alt 4 × Alt 3 => (p.1, p.2.2))
          ((contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn (s := S))
          (fun p hp => hp)
        exact h
      have f2 : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 4 × Alt 3 =>
          (p.2.1 - τ • fderiv ℝ Theta p.1 p.2.2 : Alt 4)) S :=
        ((contDiff_fst.comp contDiff_snd).contDiffOn).sub (f1.const_smul τ)
      have f3 : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 4 × Alt 3 =>
          starφ p.1 Models.four_add_three (p.2.1 - τ • fderiv ℝ Theta p.1 p.2.2)) S := by
        have h := (chna_contDiffOn_starφ_pair (k := 4) (l := 3) Models.four_add_three).comp
          (f := fun p : Alt 3 × Alt 4 × Alt 3 => (p.1, (p.2.1 - τ • fderiv ℝ Theta p.1 p.2.2 : Alt 4)))
          ((contDiff_fst.contDiffOn (s := S)).prodMk f2) (fun p hp => ⟨hp, mem_univ _⟩)
        exact h
      have f4 : ContinuousOn (fun p : Alt 3 × Alt 4 × Alt 3 =>
          (p.1, starφ p.1 Models.four_add_three (p.2.1 - τ • fderiv ℝ Theta p.1 p.2.2), (0 : Alt 3))) S :=
        continuous_fst.continuousOn.prodMk (f3.continuousOn.prodMk continuousOn_const)
      show ContinuousOn (fun p : Alt 3 × Alt 4 × Alt 3 => formNorm p.1
        (starφ p.1 Models.four_add_three (p.2.1 - τ • fderiv ℝ Theta p.1 p.2.2))) S
      have key := (sia_continuousOn_formNorm (k := 3)).comp f4 (fun p hp => hp)
      refine key.congr (fun p _ => ?_)
      rfl
    · intro w hw B a b
      have e1 := fderiv_Theta_pullAlt hw B b
      have e2 : pullAlt (B : E7 →L[ℝ] E7) a - τ • pullAlt (B : E7 →L[ℝ] E7) (fderiv ℝ Theta w b) =
          pullAlt (B : E7 →L[ℝ] E7) (a - τ • fderiv ℝ Theta w b) := by
        ext v; simp [pullAlt]
      simp only [hG]
      rw [e1, e2, csn_starφ_pullAlt hw B Models.four_add_three, sia_formNorm_natural hw B]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  have := hC z (mem_univ z)
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))


variable {Is : ℕ → ConstructionInput}

/-- `formNorm` of a combination `c Σ_b f_b u_b`. -/
theorem rs3_fn_lin (w : Alt 3) (c : ℝ) (f : Fin 7 → ℝ) (u : Fin 7 → Alt 3) :
    formNorm w (c • ∑ b, f b • u b) ≤ |c| * ∑ b, |f b| * formNorm w (u b) := by
  set T : Alt 3 →L[ℝ] Alt 3 := ContinuousAlternatingMap.compContinuousLinearMapCLM
    (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) with hT
  have hfn : ∀ x : Alt 3, formNorm w x = ‖T x‖ := fun x => rfl
  rw [hfn, map_smul, map_sum, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs, hfn]

theorem rs3_fn_sub (w : Alt 3) {k : ℕ} (u v : Alt k) :
    formNorm w (u - v) ≤ formNorm w u + formNorm w v := by
  set T : Alt k →L[ℝ] Alt k := ContinuousAlternatingMap.compContinuousLinearMapCLM
    (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) with hT
  have hfn : ∀ x : Alt k, formNorm w x = ‖T x‖ := fun x => rfl
  rw [hfn, hfn, hfn, map_sub]
  exact norm_sub_le _ _

theorem rs3_lower (D : G2Datum) (R : ℝ) (x : D.M) : D.gs / D.Lb ^ 2 ≤ redBound' D R x := by
  have hg := D.gs_pos
  have hρ := D.ρ_pos x
  have hLb : 0 < D.Lb := hρ.trans_le (D.ρ_le_Lb x)
  have h1 : D.gs / D.Lb ^ 2 ≤ D.gs / D.ρ x ^ 2 :=
    div_le_div_of_nonneg_left hg.le (by positivity) (pow_le_pow_left₀ hρ.le (D.ρ_le_Lb x) 2)
  have h2 := redBound_nonneg D R x
  have h3 : 0 ≤ D.gs / D.LT / D.ρ x := by
    have : 0 < D.LT := hg.trans D.gs_lt
    positivity
  unfold redBound'
  linarith

theorem kd_early_aux (hI : FamilyScales Is) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) (k : ℕ) :
    ∃ C : ℝ, ∀ a (x : (Sf.datum hI k).M),
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x) ≤
        C * (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x + |(Sf.datum hI k).τ₀|) := by
  set D := Sf.datum hI k with hD
  have hb : ∀ a, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, formNorm (D.φ z) (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) z) ≤ B :=
    fun a => rs3_formNorm_bdd D _ (TauCeti.isSmoothForm_mextDeriv (hκ k a).1 (by simp))
  choose B hB0 hB using hb
  have hτ : 0 < |D.τ₀| := abs_pos.2 D.τ₀_ne
  refine ⟨(∑ a, B a) / |D.τ₀|, fun a x => ?_⟩
  have h1 : B a ≤ ∑ a, B a := Finset.single_le_sum (f := B) (fun a _ => hB0 a) (Finset.mem_univ a)
  have h2 : 0 ≤ ∑ a, B a := Finset.sum_nonneg fun a _ => hB0 a
  have h3 := redBound'_nonneg D (Is (k + Sf.N₀)).P.R x
  calc _ ≤ B a := hB a x
    _ ≤ (∑ a, B a) / |D.τ₀| * |D.τ₀| := by rw [div_mul_cancel₀ _ hτ.ne']; exact h1
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg h2 hτ.le)

theorem red_early_aux (hI : FamilyScales Is) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ)
    (Mr : Matrix (Fin 7) (Fin 7) ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ a (x : (Sf.datum hI k).M),
      formNorm ((Sf.datum hI k).φ x)
        (starφ ((Sf.datum hI k).φ x) Models.four_add_three (atPoint (k := 4) ((Sf.datum hI k).P (κ k a)) x) -
          (Sf.datum hI k).τ₀ • ∑ b, Mr a b • atPoint (k := 3) (κ k b) x) ≤
        C * (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x +
          |(Sf.datum hI k).τ₀| * (if (Sf.datum hI k).ρ x ≤ (Sf.datum hI k).LT / 4 then 1 else 0)) := by
  set D := Sf.datum hI k with hD
  have hs0 : ∀ a, TauCeti.IsSmoothForm 𝓘₇ 0 (κ k a) := fun a => (hκ k a).1.of_le (by simp)
  have hb1 : ∀ a, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, formNorm (D.φ z)
      (starφ (D.φ z) Models.four_add_three (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) z -
        D.τ₀ • fderiv ℝ Theta (D.φ z) (κ k a z))) ≤ B :=
    fun a => rs3_starP_bdd D D.τ₀ _ (TauCeti.isSmoothForm_mextDeriv (hκ k a).1 (by simp)) _ (hs0 a)
  have hb2 : ∀ b, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, formNorm (D.φ z) (atPoint (k := 3) (κ k b) z) ≤ B :=
    fun b => rs3_formNorm_bdd D _ (hs0 b)
  choose B1 hB10 hB1 using hb1
  choose B2 hB20 hB2 using hb2
  set K : ℝ := ∑ a, (B1 a + |D.τ₀| * ∑ b, |Mr a b| * B2 b) with hK
  have hterm : ∀ a, 0 ≤ B1 a + |D.τ₀| * ∑ b, |Mr a b| * B2 b := fun a =>
    add_nonneg (hB10 a) (mul_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (hB20 b)))
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun a _ => hterm a
  have hc : 0 < D.gs / D.Lb ^ 2 := by
    have := D.gs_pos
    have : 0 < D.Lb := this.trans (D.gs_lt.trans D.LT_lt)
    positivity
  refine ⟨K / (D.gs / D.Lb ^ 2), fun a x => ?_⟩
  have hlow := rs3_lower D (Is (k + Sf.N₀)).P.R x
  have hnn : 0 ≤ |D.τ₀| * (if D.ρ x ≤ D.LT / 4 then (1 : ℝ) else 0) := by
    split_ifs <;> simp
  have hP : atPoint (k := 4) (D.P (κ k a)) x =
      atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x - D.τ₀ • fderiv ℝ Theta (D.φ x) (κ k a x) := rfl
  have hE : formNorm (D.φ x) (starφ (D.φ x) Models.four_add_three (atPoint (k := 4) (D.P (κ k a)) x) -
      D.τ₀ • ∑ b, Mr a b • atPoint (k := 3) (κ k b) x) ≤ K := by
    refine (rs3_fn_sub _ _ _).trans ?_
    have e1 := hB1 a x
    have e2 := rs3_fn_lin (D.φ x) D.τ₀ (fun b => Mr a b) (fun b => atPoint (k := 3) (κ k b) x)
    have e3 : ∑ b, |Mr a b| * formNorm (D.φ x) (atPoint (k := 3) (κ k b) x) ≤ ∑ b, |Mr a b| * B2 b :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hB2 b x) (abs_nonneg _)
    have e4 : B1 a + |D.τ₀| * ∑ b, |Mr a b| * B2 b ≤ K :=
      Finset.single_le_sum (f := fun a => B1 a + |D.τ₀| * ∑ b, |Mr a b| * B2 b)
        (fun a _ => hterm a) (Finset.mem_univ a)
    rw [hP]
    have := mul_le_mul_of_nonneg_left e3 (abs_nonneg D.τ₀)
    linarith
  calc _ ≤ K := hE
    _ = K / (D.gs / D.Lb ^ 2) * (D.gs / D.Lb ^ 2) := by rw [div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hK0 hc.le)

end Approx
end EinsteinSmallDiameter
