import EinsteinSmallDiameter.G2.StandardCross
import EinsteinSmallDiameter.Existence.ThetaSmooth
import EinsteinSmallDiameter.Approx.AtlasPartsAux4

open scoped RealInnerProductSpace ContDiff
namespace EinsteinSmallDiameter
namespace Existence
namespace AtlasPartsAux5

open E7 in
theorem apa5_unit_triple (ξ : E7) (hξ : ‖ξ‖ = 1) :
    ∃ η ζ : E7, ‖η‖ = 1 ∧ ‖ζ‖ = 1 ∧ stdPhi ![ξ, η, ζ] = 1 := by
  have hsum : ∑ i : Fin 7, coord i ξ * coord i ξ = 1 := by
    rw [← norm_sq_eq, hξ]; norm_num
  have hj : ∃ j : Fin 7, ⟪ξ, e j⟫ ^ 2 < 1 := by
    have h2 : coord 0 ξ ^ 2 + coord 1 ξ ^ 2 ≤ 1 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => coord i ξ * coord i ξ)
        (Finset.subset_univ ({0, 1} : Finset (Fin 7))) (fun i _ _ => mul_self_nonneg _)
      rw [Finset.sum_pair (by decide)] at this
      nlinarith [this]
    by_cases h0 : coord 0 ξ ^ 2 < 1
    · refine ⟨0, ?_⟩
      rw [real_inner_comm, E7.inner_e_left]; exact h0
    · refine ⟨1, ?_⟩
      rw [real_inner_comm, E7.inner_e_left]
      nlinarith [sq_nonneg (coord 0 ξ), sq_nonneg (coord 1 ξ)]
  obtain ⟨j, hj⟩ := hj
  have enorm1 : ‖e j‖ = 1 := by
    have h := E7.norm_sq_eq (e j)
    have : ‖e j‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, E7.inner_e_left]; simp
    nlinarith [norm_nonneg (e j)]
  set c := G2.cross ξ (e j) with hc
  have hcn : ⟪c, c⟫ = 1 - ⟪ξ, e j⟫ ^ 2 := by
    rw [hc, G2.norm_cross_sq, hξ, enorm1]; ring
  have hcpos : 0 < ‖c‖ := by
    have : ‖c‖ ^ 2 = 1 - ⟪ξ, e j⟫ ^ 2 := by rw [← real_inner_self_eq_norm_sq]; exact hcn
    have h2 : 0 < ‖c‖ ^ 2 := by rw [this]; linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at h2; simp at h2)
  set η := ‖c‖⁻¹ • c with hη
  have hηn : ‖η‖ = 1 := by
    rw [hη, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcpos.ne']
  have hξη : ⟪ξ, η⟫ = 0 := by
    rw [hη, inner_smul_right, real_inner_comm, hc, G2.inner_cross_self_left, mul_zero]
  set ζ := G2.cross ξ η with hζ
  have hζn : ⟪ζ, ζ⟫ = 1 := by
    rw [hζ, G2.norm_cross_sq, hξη, hξ, hηn]; norm_num
  refine ⟨η, ζ, hηn, ?_, ?_⟩
  · have : ‖ζ‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact hζn
    nlinarith [norm_nonneg ζ]
  · rw [stdPhi_eq_phi0, ← G2.inner_cross]; exact hζn

theorem apa5_frame_upper {w : Alt 3} (hw : IsPositive w) {A : ℝ} (hA : 0 < A) (hwn : ‖w‖ ≤ A)
    (hlow : ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2) (v : E7) :
    ‖frame w v‖ ^ 2 ≤ A ^ 4 * ‖v‖ ^ 2 := by
  have hspec : w = pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    unfold frame; rw [dif_pos hw]; exact hw.choose_spec
  set B := frame w with hB
  have hunit : ∀ u : E7, ‖u‖ = 1 → ‖B u‖ ≤ A ^ 2 := by
    intro u hu
    by_cases hm : ‖B u‖ = 0
    · rw [hm]; positivity
    have hmpos : 0 < ‖B u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hm)
    set m := ‖B u‖ with hmdef
    set ξ := m⁻¹ • B u with hξdef
    have hξ : ‖ξ‖ = 1 := by
      rw [hξdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hmpos.ne']
    obtain ⟨η, ζ, hη, hζ, hφ⟩ := apa5_unit_triple ξ hξ
    have hBu : B u = m • ξ := by rw [hξdef, smul_smul, mul_inv_cancel₀ hmpos.ne', one_smul]
    have hv' : ‖B.symm η‖ ^ 2 ≤ A := by
      have h := hlow (B.symm η)
      simp only [ContinuousLinearEquiv.apply_symm_apply, hη, one_pow] at h
      have h2 : ‖B.symm η‖ ^ 2 ≤ A * 1 := by
        calc ‖B.symm η‖ ^ 2 = A * (A⁻¹ * ‖B.symm η‖ ^ 2) := by field_simp
          _ ≤ A * 1 := by gcongr
      linarith
    have hz : ‖B.symm ζ‖ ^ 2 ≤ A := by
      have h := hlow (B.symm ζ)
      simp only [ContinuousLinearEquiv.apply_symm_apply, hζ, one_pow] at h
      have h2 : ‖B.symm ζ‖ ^ 2 ≤ A * 1 := by
        calc ‖B.symm ζ‖ ^ 2 = A * (A⁻¹ * ‖B.symm ζ‖ ^ 2) := by field_simp
          _ ≤ A * 1 := by gcongr
      linarith
    have hval : w ![u, B.symm η, B.symm ζ] = m := by
      rw [hspec]
      simp only [pullAlt_apply]
      have : (fun i => (B : E7 →L[ℝ] E7) (![u, B.symm η, B.symm ζ] i)) = ![m • ξ, η, ζ] := by
        ext i : 1
        fin_cases i <;> simp [hBu]
      rw [this]
      have h3 : stdPhi (Function.update ![ξ, η, ζ] 0 (m • ξ)) = m • stdPhi ![ξ, η, ζ] := by
        have := stdPhi.toMultilinearMap.map_update_smul ![ξ, η, ζ] 0 m ξ
        have e : Function.update ![ξ, η, ζ] 0 ξ = ![ξ, η, ζ] := by
          ext i : 1
          fin_cases i <;> simp
        rw [e] at this
        exact this
      have h4 : (![m • ξ, η, ζ] : Fin 3 → E7) = Function.update ![ξ, η, ζ] 0 (m • ξ) := by
        ext i : 1
        fin_cases i <;> simp
      rw [h4, h3, hφ, smul_eq_mul, mul_one]
    have hle := (w.le_opNorm ![u, B.symm η, B.symm ζ])
    rw [hval, Fin.prod_univ_three] at hle
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hu, one_mul] at hle
    have hprod : ‖B.symm η‖ * ‖B.symm ζ‖ ≤ A := by
      have h1 : (‖B.symm η‖ * ‖B.symm ζ‖) ^ 2 ≤ A ^ 2 := by
        rw [mul_pow]
        calc _ ≤ A * A := mul_le_mul hv' hz (by positivity) hA.le
          _ = A ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (by positivity) hA.le (by norm_num)).1 h1
    have hmle : m ≤ A * A := by
      calc m ≤ ‖w‖ * (‖B.symm η‖ * ‖B.symm ζ‖) := le_trans (le_abs_self _) (by simpa using hle)
        _ ≤ A * A := mul_le_mul hwn hprod (by positivity) hA.le
    nlinarith [hmle]
  by_cases hv : v = 0
  · subst hv; simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hnu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
  have h1 := hunit _ hnu
  have h2 : ‖B v‖ = ‖v‖ * ‖B (‖v‖⁻¹ • v)‖ := by
    rw [map_smul, norm_smul, norm_inv, norm_norm, ← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul]
  rw [h2, mul_pow]
  have h3 : ‖B (‖v‖⁻¹ • v)‖ ^ 2 ≤ (A ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ‖v‖ ^ 2 * ‖B (‖v‖⁻¹ • v)‖ ^ 2 ≤ ‖v‖ ^ 2 * (A ^ 2) ^ 2 := by gcongr
    _ = A ^ 4 * ‖v‖ ^ 2 := by ring

/-- The admissible set of constant `C`. -/
def apa5Adm (C : ℝ) : Set (Alt 3) :=
  {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2}

theorem apa5_adm_mono {C C' : ℝ} (hC : 0 < C) (h : C ≤ C') {w : Alt 3} (hw : w ∈ apa5Adm C) :
    w ∈ apa5Adm C' := by
  refine ⟨hw.1, fun v => ⟨?_, ?_⟩⟩
  · exact le_trans (by gcongr) (hw.2 v).1
  · exact le_trans (hw.2 v).2 (by gcongr)

/-- A positive form with `‖w‖ ≤ A` and a lower metric bound lies in the admissible set of
constant `max A (A⁴)`. -/
theorem apa5_adm_of_lower {w : Alt 3} (hw : IsPositive w) {A : ℝ} (hA : 0 < A) (hwn : ‖w‖ ≤ A)
    (hlow : ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2) : w ∈ apa5Adm (max A (A ^ 4)) := by
  refine ⟨hw, fun v => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (hlow v)
    gcongr
    exact le_max_left _ _
  · exact (apa5_frame_upper hw hA hwn hlow v).trans (by gcongr; exact le_max_right _ _)

/-- **`‖Θ∘a − Θ∘b‖_{C²} ≤ C‖a − b‖_{C²}`** for `C²` families of positive forms in an admissible set. -/
theorem apa5_theta_comp (C : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Cθ : ℝ, 0 < Cθ ∧ ∀ {s : Set E7}, IsOpen s → ∀ {a b : E7 → Alt 3}, ContDiffOn ℝ 2 a s →
      ContDiffOn ℝ 2 b s → (∀ y ∈ s, a y ∈ apa5Adm C) → (∀ y ∈ s, b y ∈ apa5Adm C) →
      (∀ y ∈ s, ‖iteratedFDeriv ℝ 1 a y‖ₑ ≤ ENNReal.ofReal B ∧
        ‖iteratedFDeriv ℝ 2 a y‖ₑ ≤ ENNReal.ofReal B) →
      (∀ y ∈ s, ‖iteratedFDeriv ℝ 1 b y‖ₑ ≤ ENNReal.ofReal B ∧
        ‖iteratedFDeriv ℝ 2 b y‖ₑ ≤ ENNReal.ofReal B) →
      holderENormOn 2 0 s (fun x => Theta (a x) - Theta (b x)) ≤
        ENNReal.ofReal Cθ * holderENormOn 2 0 s (fun x => a x - b x) := by
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hΘ : ContDiffOn ℝ 3 Theta {w : Alt 3 | IsPositive w} := contDiffOn_Theta.of_le (by norm_cast)
  have hK : IsCompact (apa5Adm C) := isCompact_admissible C
  have hKP : apa5Adm C ⊆ {w : Alt 3 | IsPositive w} := fun w hw => hw.1
  obtain ⟨Cθ, hC0, h⟩ := AtlasPartsAux4.apa4_holder_comp' hP hΘ hK hKP hB
  exact ⟨Cθ, hC0, fun {s} hs {a b} ha hb haK hbK hBa hBb => h hs ha hb haK hbK hBa hBb⟩

end AtlasPartsAux5
end Existence
end EinsteinSmallDiameter
