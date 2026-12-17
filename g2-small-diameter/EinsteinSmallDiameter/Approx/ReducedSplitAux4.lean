import EinsteinSmallDiameter.Approx.ReducedSplitAux3
import EinsteinSmallDiameter.Existence.BlowupFlatAuxA1

/-!
# Pointwise norm bounds for `∗_φ` and `DΘ_φ`, and the reduction of `red_core`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Set

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `|∗_w β|_w ≤ C_∗ |β|_w` with a universal constant. -/
theorem rs4_star_le {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Alt 3), IsPositive w → ∀ β : Alt k,
      formNorm w (starφ w hkl β) ≤ C * formNorm w β := by
  have : FiniteDimensional ℝ (Alt k) := Module.Finite.equiv (TauCeti.alternatingFormEquiv E7 k)
  let Lc : Alt k →L[ℝ] Alt l := LinearMap.toContinuousLinearMap (G2.o7.formHodgeStar hkl).toLinearMap
  refine ⟨‖Lc‖, ContinuousLinearMap.opNorm_nonneg _, fun w hw β => ?_⟩
  set F : E7 ≃L[ℝ] E7 := frame w with hF
  have h1 : pullAlt (((F.symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7)
      (pullAlt (F : E7 →L[ℝ] E7) (Lc (pullAlt ((F.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) β))) =
      Lc (pullAlt ((F.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) β) := by
    ext v; simp [pullAlt]
  unfold formNorm starφ
  refine (le_of_eq ?_).trans (Lc.le_opNorm _)
  exact congrArg norm h1

/-- `|DΘ_w η|_w ≤ C_Θ |η|_w` with a universal constant (homogeneity and naturality of `Θ`). -/
theorem rs4_dTheta_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Alt 3), IsPositive w → ∀ η : Alt 3,
      formNorm w (fderiv ℝ Theta w η) ≤ C * formNorm w η := by
  refine ⟨‖(fderiv ℝ Theta stdPhi : Alt 3 →L[ℝ] Alt 4)‖, ContinuousLinearMap.opNorm_nonneg _, fun w hw η => ?_⟩
  obtain ⟨A, rfl⟩ := hw
  have hstd : IsPositive (stdPhi : Alt 3) := ⟨1, by simp [pullAlt]; rfl⟩
  set A' : E7 ≃L[ℝ] E7 := A.symm with hA'
  have e1 : η = pullAlt (A : E7 →L[ℝ] E7) (pullAlt ((A' : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η) := by
    ext v; simp [pullAlt, hA']
  have e2 := fderiv_Theta_pullAlt hstd A (pullAlt ((A' : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)
  rw [← e1] at e2
  rw [e2, sia_formNorm_natural hstd A, bfA_formNorm_std, formNorm_eq]
  exact (fderiv ℝ Theta stdPhi : Alt 3 →L[ℝ] Alt 4).le_opNorm _


variable {Is : ℕ → ConstructionInput}

/-- Eventually `g_s ≤ L_T/4`. -/
theorem rs4_gs_le (hI : FamilyScales Is) (Sf : SolFamily Is) :
    ∃ k₃ : ℕ, ∀ k, k₃ ≤ k → (Sf.datum hI k).gs ≤ (Sf.datum hI k).LT / 4 := by
  obtain ⟨N₁, hrel⟩ := famV_rel hI
  have ht0 : Tendsto (fun k => (Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2) atTop (𝓝 0) :=
    famV_tendsto hI Sf.N₀
  set c : ℝ := 5 / (2 * Real.pi) with hc
  have h2 : Tendsto (fun k => c * ((Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2) ^ 2) atTop (𝓝 0) := by
    simpa using (ht0.pow 2).const_mul c
  obtain ⟨k₃, h⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨k₃, fun k hk => ?_⟩
  have e3 : (Sf.datum hI k).gs / (Sf.datum hI k).LT = c * ((Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2) ^ 2 :=
    (hrel (k + Sf.N₀)).2.2.2.1
  have hLT : 0 < (Sf.datum hI k).LT := (Sf.datum hI k).gs_pos.trans (Sf.datum hI k).gs_lt
  have := h k hk
  rw [← e3, div_lt_iff₀ hLT] at this
  linarith

/-- **Reduction of `red_core`**: from the pointwise bound for `dκ_a` and the boundedness of `κ_b` on the core. -/
theorem red_core_aux (hI : FamilyScales Is) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3)
    (Mr : Matrix (Fin 7) (Fin 7) ℝ) (Cd : ℝ)
    (hd : ∀ k a (x : (Sf.datum hI k).M),
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x) ≤
        Cd * (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x + |(Sf.datum hI k).τ₀|))
    (Cb : ℝ) (k₂ : ℕ)
    (hb : ∀ k, k₂ ≤ k → ∀ b (x : (Sf.datum hI k).M), (Sf.datum hI k).r x ≤ (Sf.datum hI k).LT / 4 →
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 3) (κ k b) x) ≤ Cb) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ a (x : (Sf.datum hI k).M), (Sf.datum hI k).r x ≤ (Sf.datum hI k).LT / 4 →
      formNorm ((Sf.datum hI k).φ x)
        (starφ ((Sf.datum hI k).φ x) Models.four_add_three (atPoint (k := 4) ((Sf.datum hI k).P (κ k a)) x) -
          (Sf.datum hI k).τ₀ • ∑ b, Mr a b • atPoint (k := 3) (κ k b) x) ≤
        C * (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x +
          |(Sf.datum hI k).τ₀| * (if (Sf.datum hI k).ρ x ≤ (Sf.datum hI k).LT / 4 then 1 else 0)) := by
  obtain ⟨Cs, hCs0, hCs⟩ := rs4_star_le (k := 4) (l := 3) Models.four_add_three
  obtain ⟨Cθ, hCθ0, hCθ⟩ := rs4_dTheta_le
  obtain ⟨k₃, hk₃⟩ := rs4_gs_le hI Sf
  set Cd' := max Cd 0 with hCd'
  set Cb' := max Cb 0 with hCb'
  set S : ℝ := ∑ a, ∑ b, |Mr a b| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  set K : ℝ := Cs * Cd' + (Cs * Cθ * Cb' + S * Cb') with hK
  have hCd0 : 0 ≤ Cd' := le_max_right _ _
  have hCb0 : 0 ≤ Cb' := le_max_right _ _
  refine ⟨K, max k₂ k₃, fun k hk a => ?_⟩
  have hk2 : k₂ ≤ k := (le_max_left _ _).trans hk
  have hk3 : k₃ ≤ k := (le_max_right _ _).trans hk
  set D := Sf.datum hI k with hD
  intro x hx
  set R := redBound' D (Is (k + Sf.N₀)).P.R x with hRdef
  have hR : 0 ≤ R := redBound'_nonneg _ _ _
  have hT : 0 ≤ |D.τ₀| := abs_nonneg _
  have hρ : D.ρ x ≤ D.LT / 4 := by
    unfold G2Datum.ρ
    exact (min_le_left _ _).trans (max_le hx (hk₃ k hk3))
  rw [if_pos hρ, mul_one]
  have hP : atPoint (k := 4) (D.P (κ k a)) x =
      atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x - D.τ₀ • fderiv ℝ Theta (D.φ x) (κ k a x) := rfl
  have hka : formNorm (D.φ x) (atPoint (k := 3) (κ k a) x) ≤ Cb' :=
    (hb k hk2 a x hx).trans (le_max_left _ _)
  have s1 : formNorm (D.φ x) (atPoint (k := 4) (D.P (κ k a)) x) ≤
      Cd' * (R + |D.τ₀|) + |D.τ₀| * (Cθ * Cb') := by
    rw [hP]
    refine (rs3_fn_sub _ _ _).trans (add_le_add ?_ ?_)
    · exact (hd k a x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    · refine (le_of_eq (bfA_formNorm_smul_right _ _ _)).trans ?_
      exact mul_le_mul_of_nonneg_left ((hCθ _ (D.positive x) _).trans
        (mul_le_mul_of_nonneg_left hka hCθ0)) hT
  have s2 : formNorm (D.φ x) (D.τ₀ • ∑ b, Mr a b • atPoint (k := 3) (κ k b) x) ≤ |D.τ₀| * (S * Cb') := by
    refine (rs3_fn_lin _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hT)
    calc ∑ b, |Mr a b| * formNorm (D.φ x) (atPoint (k := 3) (κ k b) x) ≤ ∑ b, |Mr a b| * Cb' :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
            ((hb k hk2 b x hx).trans (le_max_left _ _)) (abs_nonneg _)
      _ = (∑ b, |Mr a b|) * Cb' := by rw [Finset.sum_mul]
      _ ≤ S * Cb' := by
          refine mul_le_mul_of_nonneg_right ?_ hCb0
          exact Finset.single_le_sum (f := fun a => ∑ b, |Mr a b|) (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _)
            (Finset.mem_univ a)
  have s3 := hCs _ (D.positive x) (atPoint (k := 4) (D.P (κ k a)) x)
  have s4 := rs3_fn_sub (D.φ x)
    (starφ (D.φ x) Models.four_add_three (atPoint (k := 4) (D.P (κ k a)) x))
    (D.τ₀ • ∑ b, Mr a b • atPoint (k := 3) (κ k b) x)
  have s5 := mul_le_mul_of_nonneg_left s1 hCs0
  have hCsCd : 0 ≤ Cs * Cd' := mul_nonneg hCs0 hCd0
  have hX : 0 ≤ Cs * Cθ * Cb' + S * Cb' := add_nonneg (mul_nonneg (mul_nonneg hCs0 hCθ0) hCb0) (mul_nonneg hS0 hCb0)
  calc _ ≤ Cs * (Cd' * (R + |D.τ₀|) + |D.τ₀| * (Cθ * Cb')) + |D.τ₀| * (S * Cb') := by linarith
    _ ≤ K * (R + |D.τ₀|) := by
        rw [hK]
        nlinarith [mul_nonneg hX hR, mul_nonneg hX hT]

end Approx
end EinsteinSmallDiameter
