import EinsteinSmallDiameter.Approx.AtlasEndRawAux9
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW4E8

/-!
# AtlasModelsCoreReadingCrudeAuxW4E9: copy of the `GHPtG`-dependent part of `AtlasEndRawAux9` for the centres
`GHPtW4` (lower radius `R₁ + 1`, scale `s ≤ g_s|x₀|/(8(R₁+2))`); declarations renamed `…G` → `…W4`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate

open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter

namespace Approx

namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem fEnd_mfderiv_wW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) :
    mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w =
      (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s w)).comp
        (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w) := by
  have hR := AH.two_lt_R₁
  have hr := h.2.1.1
  have hbd := (ghF_sqNorm_boundsW4 P AH north x₀ ψ₀ s hi h hw.le).1
  have hR1 : AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s w) := by
    have := (w4_sqNorm ψ₀ h w (by linarith)).1; linarith
  have hF : ContDiffAt ℝ ∞ (ghF P north x₀ ψ₀ s) w := u1_contDiffAt_ghFW4 P AH north x₀ ψ₀ s hi h w hw.le
  have hFm : MDifferentiableAt 𝓘₄ 𝓘(ℝ, C2) (ghF P north x₀ ψ₀ s) w :=
    (hF.contMDiffAt).mdifferentiableAt (by simp)
  have hE : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s w) :=
    (endMap_contMDiffAt' AH hR1).mdifferentiableAt (by simp)
  have := mfderiv_comp (I := 𝓘₄) (I' := 𝓘(ℝ, C2)) (I'' := 𝓘₄) w hE hFm
  rw [mfderiv_eq_fderiv] at this
  exact this


/-- **model + error**: the scaled reading of `W_j` on the basis of `E4`. -/
theorem Sab_eqW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (j : Fin 3) (a b : Fin 4) :
    (ghκ P s)⁻¹ ^ 2 * (AH.W j).val (fEndG P AH north x₀ ψ₀ s w)
        ![mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w (e4G a), mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w (e4G b)] =
      MainabG P north x₀ ψ₀ s j a b w + QabG P AH north x₀ ψ₀ s j a b w := by
  have hκ := (ghκ_posG P h.1).ne'
  rw [fEnd_mfderiv_wW4 P AH north x₀ ψ₀ s hi h hw]
  set z := ghF P north x₀ ψ₀ s w with hz
  set Da := _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4G a) with hDa
  set Db := _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4G b) with hDb
  show (ghκ P s)⁻¹ ^ 2 * (AH.W j).val (AH.endMap z) ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z Da,
    mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z Db] = _
  rw [Wz_expandG AH j z Da Db]
  have hsplit : ∀ c d, pullW (AH.W j) AH.endMap z c d = WTN j z (basis c) (basis d) + EjcdG AH j c d z := fun c d ↦ by
    unfold EjcdG; ring
  simp only [hsplit, mul_add, Finset.sum_add_distrib]
  rw [← WTN_expandG]
  have hm := main_abW4 P AH north x₀ ψ₀ s hi h hw j a b
  have hQ : (ghκ P s)⁻¹ ^ 2 * ∑ c : Fin 4, ∑ d : Fin 4, ucoord c Da * ucoord d Db * EjcdG AH j c d z =
      QabG P AH north x₀ ψ₀ s j a b w := by
    unfold QabG GcaG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hQ]
  unfold MainabG
  rw [← hm]


/-- `sqNorm (ghF w) = ‖x₀ + κ ghX3 w‖`. -/
theorem sqNorm_ghFW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {w : E4} (hw : ‖w‖ ≤ 1) :
    sqNorm (ghF P north x₀ ψ₀ s w) = ‖x₀ + ghκ P s • ghX3 w‖ := by
  have hc := u1_hcW4 P AH north x₀ s hi h w hw
  have := (u1_ghZ_specG north _ (ψ₀ + ghκ P s * w.ofLp 0) hc).1
  unfold ghF
  exact this


theorem jb_Vfun_chartW4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtW4 P AH north x₀ s hi →
      JB 3 (ball (0 : E4) 1) (fun w ↦ Vfun (ghF P north x₀ ψ₀ s w)) C := by
  obtain ⟨C, hC0, hC⟩ := exists_normInv_boundG
  refine ⟨1 + 2 * (6 * C * (max (9 / 8 : ℝ) 1) ^ 3), by positivity, fun P AH north x₀ ψ₀ s hi h ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1.1; linarith
  have hr0 : 0 < ‖x₀‖ := by linarith
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have hsm : ContDiffOn ℝ 3 (fun y : E3 ↦ ‖y‖⁻¹) (u1VG north) := fun y hy ↦ by
    have hne : y ≠ 0 := by
      intro h0; have := u1V_posG north hy; rw [h0, norm_zero] at this; exact lt_irrefl _ this
    have hn : ContDiffAt ℝ 3 (fun y : E3 ↦ ‖y‖) y := contDiffAt_norm ℝ hne
    exact (hn.inv (norm_ne_zero_iff.2 hne)).contDiffWithinAt
  have hcomp := JB.comp (n := 3) isOpen_ball (u1V_openG north) (g := fun y : E3 ↦ ‖y‖⁻¹)
    (f := yChartG P x₀ s) (d := 9 / 8) (C := C) hsm (jb_yChartW4 P AH north x₀ ψ₀ s hi h)
    (fun w hw ↦ u1K_sub_VG north (yChart_memW4 P AH north x₀ ψ₀ s hi h (by simpa using hw)))
    hC0 (fun w hw k hk ↦ hC north _ (yChart_memW4 P AH north x₀ ψ₀ s hi h (by simpa using hw)) k hk)
  have hs := hcomp.smul_const isOpen_ball (2 * ‖x₀‖⁻¹)
  have h1 := (JB.const (n := 3) (ball (0 : E4) 1) (1 : ℝ)).sub isOpen_ball hs
  refine (h1.mono le_rfl ?_).congr isOpen_ball (fun w hw ↦ ?_)
  · have : |2 * ‖x₀‖⁻¹| ≤ 2 := by
      rw [abs_of_pos (by positivity)]
      have : ‖x₀‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      linarith
    have h0 : 0 ≤ (Nat.factorial 3 : ℝ) * C * (max (9 / 8 : ℝ) 1) ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_right this h0
    simp [Nat.factorial] at this ⊢
    nlinarith
  · have hw1 : ‖w‖ < 1 := by simpa using hw
    unfold Vfun
    rw [sqNorm_ghFW4 P AH north x₀ ψ₀ s hi h hw1.le]
    have hy := yChart_eqG P x₀ s w
    have hn : ‖x₀ + ghκ P s • ghX3 w‖ = ‖x₀‖ * ‖yChartG P x₀ s w‖ := by
      rw [hy, norm_smul, norm_inv, norm_norm]; field_simp
    have hyp : 0 < ‖yChartG P x₀ s w‖ := u1V_posG north (u1K_sub_VG north (yChart_memW4 P AH north x₀ ψ₀ s hi h hw1))
    rw [hn]
    simp only [smul_eq_mul]
    field_simp


end Phi1RR2

end Approx

end EinsteinSmallDiameter
