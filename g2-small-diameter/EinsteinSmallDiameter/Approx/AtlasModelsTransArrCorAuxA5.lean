import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCorAuxA4
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCorAuxK3

/-! Helpers for `AtlasModelsTransArrCor.lean`: K3 `tra_realize_gen`. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

set_option maxHeartbeats 1600000 in
/-- **K3** `tra_realize_gen` (statement identical to `arr_realize'`). -/
theorem tra_realize_gen (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * traE hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * traE hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ g ∈ (arrM hI Sf k p₀ fr).allowed, g.toFun v ∈ (arrM hI Sf k p₀ fr).Adm Rm → ‖g.toFun v - v‖ ≤ Rm →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((arrM hI Sf k p₀ fr).rad v / 2), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) (g.toFun v) (τ p') = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p') ∧
            holderENormOn 2 0 (ball v ((arrM hI Sf k p₀ fr).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E ∧
            ContDiffOn ℝ 2 τ (ball v ((arrM hI Sf k p₀ fr).rad v / 2)) := by
  obtain ⟨N₁, Kθ, hK, Htr⟩ := arr_transition hI hF Yc hY C K Kt Cp
  obtain ⟨N₂, htail⟩ := tra_tail' hI 32
  refine ⟨max N₁ N₂, 200 + 200 * Kθ, ?_⟩
  intro Sf hT k p₀ fr Rm hAH hCa E hE v hv g hg hgv hgR
  have hT1 : TailHyp C K Kt Cp N₁ Sf := ⟨hT.1, hT.2.1, hT.2.2.1, (le_max_left _ _).trans hT.2.2.2⟩
  have hN2 : N₂ ≤ Sf.N₀ := (le_max_right _ _).trans hT.2.2.2
  obtain ⟨hXi, hX2, hX3⟩ := htail Sf hN2 k p₀ fr Rm hAH
  have hR2 : 2 ≤ Rm := hAH.2.1
  set P := (Is (k + Sf.N₀)).P with hP
  set s := hiS hI Sf k p₀ with hsdef
  set m := arrM hI Sf k p₀ fr with hmdef
  set tE := traE hI Sf k p₀ Rm with htE
  set Hp := hiErr Sf k with hHp
  set Lb := Scales.Lb P with hLb
  have hs0 : 0 < s := (hi_scale hI Sf k p₀).pos
  have hgs0 : 0 < P.gs := P.gs_pos
  have hHp0 : 0 ≤ Hp := hiErr_nonneg Sf k
  have hR0 : 0 < Rm := by linarith
  have hmt : 0 ≤ Scales.mt P := abx_mt_nonneg P
  have hLb0 : 0 ≤ Lb := by
    rw [hLb]; unfold Scales.Lb; exact Real.sqrt_nonneg _
  have htE0 : 0 ≤ tE := tra_traE_nonneg hI Sf k p₀ Rm
  have htEdef : tE = Hp + P.gs * Rm ^ 2 / s := rfl
  have hgRs : P.gs * Rm ^ 2 / s ≤ tE := by
    rw [htEdef]; linarith
  set Ca := 200 + 200 * Kθ with hCadef
  have hCa1 : 200 ≤ Ca := by rw [hCadef]; linarith
  have htE1 : tE ≤ 1 / Ca := by rw [le_div_iff₀ (by linarith)]; linarith
  have htEE : tE ≤ E := by nlinarith
  have hHpt : Hp ≤ tE := by
    rw [htEdef]
    have : 0 ≤ P.gs * Rm ^ 2 / s := by positivity
    linarith
  set Xt := Scales.mt P * (2 * Lb + s * (Rm + 2)) * (Rm + 2) with hXt
  have hXt0 : 0 ≤ Xt := by rw [hXt]; positivity
  have hX2' : 32 * Xt ≤ Hp := by
    have : 32 * Scales.mt P * (2 * Lb + s * (Rm + 2)) * (Rm + 2) = 32 * Xt := by rw [hXt]; ring
    rw [← this]; exact hX2
  have hX3' : Hp ≤ 1 / (32 * Rm) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [(le_div_iff₀ hR0).1 hX3]
  have hrv := traC_rad m (by linarith : (1:ℝ) ≤ Rm) hv
  have hv0 : 0 < m.rad v := lt_of_lt_of_le (by positivity) hrv.1
  have hvR : ‖v‖ ≤ Rm := hv.1
  have hwR : ‖g.toFun v‖ ≤ Rm := hgv.1
  have hrad : m.rad (g.toFun v) = m.rad v := (tra_rad_allowed m hg v).1
  set rv := m.rad v with hrvdef
  set w : E7 := g.toFun v with hwdef
  -- deck data
  have hg' : g ∈ arrAllowed P fr s := hg
  obtain ⟨⟨kk, hgA⟩, h, hhP, hh⟩ := hg'
  have hsign := tra_sign_char P (hI.L2_eq_L3 _) fr hs0 ⟨h, hhP⟩ g (sgnV kk) hgA hh
  have hA0 : ∀ ζ : E7, E7.coord 0 (g.A ζ) = (((wPihat (⟨h, hhP⟩ : Pihat) : ℤˣ) : ℤ) : ℝ) * E7.coord 0 ζ := by
    intro ζ; rw [hgA, GroupAux.coord_signIso, hsign]
  have hgxv : ∀ x, g.toFun x - w = g.A (x - v) := fun x => by
    simp [hwdef, AllowedMap.toFun, map_sub]
  have hgn : ∀ x, ‖g.toFun x - w‖ = ‖x - v‖ := fun x => by rw [hgxv, LinearIsometryEquiv.norm_map]
  have hid : g.A.toContinuousLinearEquiv.toContinuousLinearMap = g.A.toContinuousLinearEquiv.toContinuousLinearMap := rfl
  set U : Set E7 := ball v (rv / 2) with hU
  have hxv : ∀ x ∈ U, ‖x - v‖ < rv / 2 := fun x hx => by rw [← dist_eq_norm]; exact hx
  have hgxR : ∀ x ∈ U, ‖g.toFun x‖ ≤ Rm + 1 := by
    intro x hx
    have h1 := hxv x hx
    have h2 : ‖g.toFun x‖ ≤ ‖g.toFun x - w‖ + ‖w‖ := by
      have := norm_add_le (g.toFun x - w) w
      simpa using this
    rw [hgn] at h2
    linarith [hrv.2]
  have hdev : ∀ x ∈ U, ‖traAff P s (arrXi fr s) g 0 v w x - g.toFun x‖ ≤ 32 * Xt := by
    intro x hx
    have h1 := (traA_aff_dev P s hs0.le (arrXi fr s) g (sgnV kk) hgA 0 v w (2 * Lb / s) (by
      intro i; exact hXi i)).1 x
    rw [zero_smul, add_zero] at h1
    refine h1.trans ?_
    have := traC_dev_arith (Scales.mt P) s Lb Rm ‖v‖ ‖w‖ ‖x - v‖ ‖g.toFun x‖ hmt hs0 hLb0 hR2 (norm_nonneg _) hvR
      (norm_nonneg _) hwR (norm_nonneg _) (by linarith [hxv x hx, hrv.2]) (norm_nonneg _) (hgxR x hx)
    simpa [hXt, mul_assoc] using this
  have hLdev : ‖traAffL P s (arrXi fr s) g v w - g.A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 8 * Xt := by
    have h1 := (traA_aff_dev P s hs0.le (arrXi fr s) g (sgnV kk) hgA 0 v w (2 * Lb / s) (by
      intro i; exact hXi i)).2
    refine h1.trans ?_
    have := traC_L_arith (Scales.mt P) s Lb Rm ‖v‖ ‖w‖ hmt hs0 hLb0 hR2 (norm_nonneg _) hvR (norm_nonneg _) hwR
    simpa [hXt, mul_assoc] using this
  have hXtH : Xt ≤ Hp / 32 := by linarith
  have hq : 1 / (2 * Rm) ≤ rv := hrv.1
  have hHq : Hp ≤ 1 / (2 * Rm) / 16 := by
    have : 1 / (2 * Rm) / 16 = 1 / (32 * Rm) := by field_simp; ring
    rw [this]; exact hX3'
  have hdevq : 32 * Xt ≤ rv / 16 := by linarith
  have hLn : ‖traAffL P s (arrXi fr s) g v w‖ ≤ 2 := by
    have h1 : ‖traAffL P s (arrXi fr s) g v w‖ ≤
        ‖traAffL P s (arrXi fr s) g v w - g.A.toContinuousLinearEquiv.toContinuousLinearMap‖ +
          ‖g.A.toContinuousLinearEquiv.toContinuousLinearMap‖ := by
      have := norm_add_le (traAffL P s (arrXi fr s) g v w - g.A.toContinuousLinearEquiv.toContinuousLinearMap)
        (g.A.toContinuousLinearEquiv.toContinuousLinearMap)
      simpa using this
    have h2 : ‖g.A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
    have : Hp ≤ 1 / 16 := by
      have h3 : 1 / (2 * Rm) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    linarith
  have hUv : ∀ x ∈ U, x - v ∈ ball (0 : E7) (13 / 10 * rv) := by
    intro x hx
    rw [mem_ball_zero_iff]
    linarith [hxv x hx]
  have hUw : ∀ x ∈ U, traAff P s (arrXi fr s) g 0 v w x - w ∈ ball (0 : E7) (13 / 10 * m.rad w) := by
    intro x hx
    rw [mem_ball_zero_iff, hrad]
    have h1 := hdev x hx
    have h2 := hxv x hx
    have h3 := norm_sub_le_norm_sub_add_norm_sub (traAff P s (arrXi fr s) g 0 v w x) (g.toFun x) w
    rw [hgn] at h3
    linarith
  have hvU : v ∈ U := mem_ball_self (by linarith)
  obtain ⟨τ, hC2, hid', hoff, hcirc, hjet⟩ := Htr Sf hT1 k p₀ fr Rm hAH v hv w hgv ⟨h, hhP⟩ g hh hA0 0 U
    isOpen_ball (convex_ball _ _) hUv hUw v hvU (E7.coord 0 w)
  set ℓ := traAff P s (arrXi fr s) g 0 v w with hℓ
  set A : E7 →L[ℝ] E7 := g.A.toContinuousLinearEquiv.toContinuousLinearMap with hAdef
  set G : E7 → E7 := fun x => τ x - ℓ x with hG
  set F : E7 → E7 := fun x => τ x - g.toFun x with hFdef
  set Hh : E7 → E7 := fun x => ℓ x - g.toFun x with hHh
  have hFGH : F = G + Hh := by
    funext x; simp only [hFdef, hG, hHh, Pi.add_apply]; abel
  have hgfun : g.toFun = fun x => A x + g.b := funext fun x => rfl
  have hgd : ∀ x, HasFDerivAt g.toFun A x := fun x => by
    rw [hgfun]; exact A.hasFDerivAt.add_const _
  have hHd : ∀ x, HasFDerivAt Hh (traAffL P s (arrXi fr s) g v w - A) x := fun x =>
    (tra_aff_hasFDerivAt P s (arrXi fr s) g 0 v w x).sub (hgd x)
  have hHc : ContDiff ℝ 2 Hh := by
    have h1 : ContDiff ℝ 2 g.toFun := by rw [hgfun]; exact A.contDiff.add contDiff_const
    exact (tra_aff_contDiff P s (arrXi fr s) g 0 v w (n := 2)).sub h1
  have hHfd : fderiv ℝ Hh = fun _ => traAffL P s (arrXi fr s) g v w - A := funext fun x => (hHd x).fderiv
  have hH1 : ∀ x, ‖iteratedFDeriv ℝ 1 Hh x‖ ≤ 8 * Xt := by
    intro x
    rw [norm_iteratedFDeriv_one, (hHd x).fderiv]
    exact hLdev
  have hH2 : ∀ x, ‖iteratedFDeriv ℝ 2 Hh x‖ = 0 := by
    intro x
    have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := Hh) (x := x) (n := 1)
    rw [hHfd, iteratedFDeriv_const_of_ne one_ne_zero] at this
    simpa using this.symm
  have hGc : ∀ x ∈ U, ContDiffAt ℝ 2 G x := fun x hx =>
    (hC2.contDiffAt (isOpen_ball.mem_nhds hx)).sub
      (tra_aff_contDiff P s (arrXi fr s) g 0 v w (n := 2)).contDiffAt
  have hKt : 0 ≤ Kθ * tE := mul_nonneg hK htE0
  have hGj : ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j G x‖ ≤ 9 * (Kθ * tE) := by
    intro x hx j hj1 hj2
    refine (hjet x hx j hj1 hj2).trans ?_
    have h2 : (1 + ‖traAffL P s (arrXi fr s) g v w‖) ^ 2 ≤ 9 := by
      nlinarith [norm_nonneg (traAffL P s (arrXi fr s) g v w)]
    exact mul_le_mul_of_nonneg_right h2 hKt
  have hFj : ∀ x ∈ U, ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i F x‖ ≤ (9 * Kθ + 1) * tE := by
    intro x hx i hi1 hi2
    have hGi : ContDiffAt ℝ i G x := (hGc x hx).of_le (by exact_mod_cast hi2)
    have hHi : ContDiffAt ℝ i Hh x := (hHc.of_le (by exact_mod_cast hi2)).contDiffAt
    rw [hFGH, iteratedFDeriv_add_apply hGi hHi]
    have hj := hGj x hx i hi1 hi2
    refine (norm_add_le _ _).trans ?_
    interval_cases i
    · have := hH1 x
      nlinarith
    · have := hH2 x
      nlinarith
  -- order 0 at v
  have hpg : Real.pi * P.gs / s ≤ 4 * (P.gs / s) := by
    have : Real.pi * P.gs / s = Real.pi * (P.gs / s) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity)
  have hgsq : P.gs / s * (128 * Rm) ≤ 1 := by
    have h1 : P.gs / s * Rm ^ 2 ≤ tE := by
      have : P.gs / s * Rm ^ 2 = P.gs * Rm ^ 2 / s := by ring
      rw [this]; exact hgRs
    have h2 : P.gs / s * (128 * Rm) ≤ P.gs / s * (64 * Rm ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : tE * 64 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right htE1 (by norm_num : (0:ℝ) ≤ 64)
      have h4 : 1 / Ca * 64 ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
      linarith
    nlinarith
  have haq : Real.pi * P.gs / s ≤ rv / 16 := by
    have h1 : 4 * (P.gs / s) ≤ 1 / (32 * Rm) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have : 1 / (32 * Rm) = 1 / (2 * Rm) / 16 := by field_simp; ring
    linarith
  have hat : Real.pi * P.gs / s ≤ tE := by
    have h1 : P.gs / s * Rm ^ 2 ≤ tE := by
      have : P.gs / s * Rm ^ 2 = P.gs * Rm ^ 2 / s := by ring
      rw [this]; exact hgRs
    have h2 : P.gs / s * 4 ≤ P.gs / s * Rm ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have hℓ0 : E7.coord 0 (ℓ v) = E7.coord 0 w := by
    rw [hℓ, traC_aff_coord0 P s _ g (sgnV kk) hgA]; simp [hwdef]
  have hFv : ‖F v‖ ≤ Real.pi * P.gs / s := by
    have hHv : Hh v = 0 := by
      show ℓ v - g.toFun v = 0
      rw [hℓ, traC_aff_vv P s _ g (sgnV kk) hgA]; simp
    have e : F v = G v := by rw [hFGH]; simp [Pi.add_apply, hHv]
    rw [e]
    rw [k1_norm_of_coord0]
    · have : E7.coord 0 (G v) = E7.coord 0 (τ v) - E7.coord 0 w := by
        show E7.coord 0 (τ v - ℓ v) = _
        rw [map_sub, hℓ0]
      rw [this]; exact hcirc
    · intro i hi
      show E7.coord i (τ v - ℓ v) = 0
      rw [map_sub, hoff v i hi, sub_self]
  have hFd : ∀ y ∈ U, DifferentiableAt ℝ F y := by
    intro y hy
    rw [hFGH]
    exact ((hGc y hy).differentiableAt (by norm_num)).add (hHc.differentiable (by norm_num) y)
  have hFb : ∀ y ∈ U, ‖fderiv ℝ F y‖ ≤ (9 * Kθ + 1) * tE := by
    intro y hy
    rw [← norm_iteratedFDeriv_one]
    exact hFj y hy 1 le_rfl (by norm_num)
  have hFx : ∀ x ∈ U, ‖F x‖ ≤ Real.pi * P.gs / s + (9 * Kθ + 1) * tE * (rv / 2) := by
    intro x hx
    have hmv := (convex_ball v (rv / 2)).norm_image_sub_le_of_norm_fderiv_le hFd hFb hvU hx
    have hxv' := hxv x hx
    have : ‖F x - F v‖ ≤ (9 * Kθ + 1) * tE * (rv / 2) :=
      hmv.trans (mul_le_mul_of_nonneg_left hxv'.le (by positivity))
    have h2 : ‖F x‖ ≤ ‖F v‖ + ‖F x - F v‖ := by
      calc ‖F x‖ = ‖F v + (F x - F v)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  have hCt : (9 * Kθ + 1) * tE ≤ 9 / 200 := by
    have : (9 * Kθ + 1) * tE ≤ (9 * Kθ + 1) * (1 / Ca) := mul_le_mul_of_nonneg_left htE1 (by positivity)
    have h5 : (9 * Kθ + 1) * (1 / Ca) ≤ 9 / 200 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    linarith
  have hτb : ∀ p' ∈ U, ‖τ p' - w‖ ≤ 13 / 10 * m.rad w := by
    intro p' hp'
    have e : τ p' - w = F p' + (g.toFun p' - w) := by simp only [hFdef]; abel
    rw [e, hrad]
    have h1 := hFx p' hp'
    have h2 := hgn p'
    have h3 := hxv p' hp'
    have : (9 * Kθ + 1) * tE * (rv / 2) ≤ 9 / 200 * (rv / 2) :=
      mul_le_mul_of_nonneg_right hCt (by positivity)
    calc _ ≤ ‖F p'‖ + ‖g.toFun p' - w‖ := norm_add_le _ _
      _ ≤ _ := by rw [h2]; linarith
  refine ⟨τ, ?_, ?_, hC2⟩
  · intro p' hp'
    show arrPsi (Is (k + Sf.N₀)) p₀ fr s m Rm w (τ p') = arrPsi (Is (k + Sf.N₀)) p₀ fr s m Rm v p'
    rw [tra_psi_eq _ _ _ _ _ _ hgv (by rw [hrad]; exact hv0) (hτb p' hp'),
      tra_psi_eq _ _ _ _ _ _ hv hv0 ((hxv p' hp').le.trans (by linarith)), hid' p' hp']
    exact bulkMap_invariant _ ⟨h, hhP⟩ _
  · refine (ShellReduceAux7.holder_of_jets (j := 2) (B := (9 * Kθ + 4) * tE) (by positivity) ?_).trans ?_
    · intro i hi x hx
      interval_cases i
      · rw [norm_iteratedFDeriv_zero]
        refine (hFx x hx).trans ?_
        have : (9 * Kθ + 1) * tE * (rv / 2) ≤ (9 * Kθ + 1) * tE * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [hrv.2]) (by positivity)
        nlinarith
      · exact (hFj x hx 1 le_rfl (by norm_num)).trans (by nlinarith)
      · exact (hFj x hx 2 (by norm_num) le_rfl).trans (by nlinarith)
    · apply ENNReal.ofReal_le_ofReal
      push_cast
      nlinarith

end Approx
end EinsteinSmallDiameter
