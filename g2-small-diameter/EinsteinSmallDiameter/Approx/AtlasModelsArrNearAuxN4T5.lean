import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4T5a

/-!
# `arrN_GE`, term (e): the reading of `basicPull φ_ext⁰`

`n4_basicExt0`: in the unwrapped end chart with centre `GHPt … (2r_c)` and `2s ≤ g_s|x₀|`, `basicPull φ_ext⁰` reads
`≤ C(m̃L_T + 1/|x₀|)` with three derivatives, for every regular `A_h` with the jets of `GaugeExt`.
Proof: copy of `ExtJet.phiExt_jets_core` at the scale `L := s` (instead of `L_T`) on the box of `basicPull_read`:
`framed φ_ext⁰ = phiForm α a s_F` (`n4e_framed`), `α` from `chartCoframe_jets` (`L_T^{-m} ≤ s^{-m}`), `a` from the
`GaugeExt` jets and `thetaHat_JB` (`≤ C m̃L_T s^{-m}`), `s_F = 1 − w_F ∈ {0, 2g_s/|X|}` with `|D^m(1/|X|)| ≤ C|X|^{-1-m}`
(`n4e_invnorm`) and `|X| ≥ 15g_s|x₀|/16 ≥ 15s/8` (so `≤ (4C/|x₀|) s^{-m}`); then `jets_phiForm` and `basicPull_read`.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN4

open Construction Existence Nil AHEndModel Models EndDefs ExtJet GaugeExtX

/-- Jet bound of `η ↦ c‖η.2‖⁻¹` at scale `s` at a point with `‖ξ.2‖ ≥ ρ ≥ s`. -/
theorem n4e_inv_JB {Ci : ℝ} (hCi0 : 0 ≤ Ci) (hCi : ∀ η : NX, η.2 ≠ 0 → ∀ m ≤ 3,
      ‖iteratedFDeriv ℝ m (fun η : NX ↦ ‖η.2‖⁻¹) η‖ ≤ Ci * ‖η.2‖⁻¹ ^ (m + 1))
    {U : Set NX} (hU : IsOpen U) (hUne : ∀ η ∈ U, η.2 ≠ 0) {ξ : NX} (hξ : ξ ∈ U) {s ρ c : ℝ} (hs : 0 < s)
    (hsρ : s ≤ ρ) (hρ : ρ ≤ ‖ξ.2‖) (hc : 0 ≤ c) :
    JB 3 U ξ s (c * Ci / ρ) (fun η : NX ↦ c * ‖η.2‖⁻¹) := by
  have hρ0 : 0 < ρ := hs.trans_le hsρ
  have hsm : ∀ η : NX, η.2 ≠ 0 → ContDiffAt ℝ ∞ (fun η : NX ↦ ‖η.2‖⁻¹) η := fun η hη ↦
    (contDiffAt_norm ℝ hη).comp η contDiff_snd.contDiffAt |>.inv (norm_ne_zero_iff.2 hη)
  refine ⟨fun η hη ↦ (contDiffAt_const.mul (hsm η (hUne η hη))).contDiffWithinAt, fun m hm ↦ ?_⟩
  have hξ2 := hUne ξ hξ
  have e : (fun η : NX ↦ c * ‖η.2‖⁻¹) = fun η ↦ c • ‖η.2‖⁻¹ := rfl
  rw [e, iteratedFDeriv_const_smul_apply' ((hsm ξ hξ2).of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hc]
  have h1 := hCi ξ hξ2 m hm
  have hx0 : 0 < ‖ξ.2‖ := norm_pos_iff.2 hξ2
  have h2 : ‖ξ.2‖⁻¹ ^ (m + 1) ≤ ρ⁻¹ * s ^ (-(m : ℤ)) := by
    rw [pow_succ, zpow_neg, zpow_natCast, mul_comm]
    have a1 : ‖ξ.2‖⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ0 hρ
    have a2 : ‖ξ.2‖⁻¹ ^ m ≤ (s ^ m)⁻¹ := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hs (hsρ.trans hρ)) m
    exact mul_le_mul a1 a2 (by positivity) (by positivity)
  calc c * ‖iteratedFDeriv ℝ m (fun η : NX ↦ ‖η.2‖⁻¹) ξ‖ ≤ c * (Ci * (ρ⁻¹ * s ^ (-(m : ℤ)))) := by
        gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 hCi0)
    _ = c * Ci / ρ * s ^ (-(m : ℤ)) := by ring

theorem n4_basicExt0 (Cg : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)),
    ContDiffOn ℝ ∞ Ah {p : NX | ‖p.2‖ < 3 * P.LT / 8} →
    (∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀
        (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q))) p‖ ≤
        Cg * Scales.mt P * P.LT ^ (1 - (k : ℤ))) →
    ∀ (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      GHPt P AH north x₀ s (2 * Scales.rc P) → 2 * s ≤ P.gs * ‖x₀‖ →
      EndReadU P n₀ north x₀ ψ₀ s (basicPull P (phiExt0NX P Fm Ah)) 3
        (C * (Scales.mt P * P.LT + 1 / ‖x₀‖)) := by
  obtain ⟨Cα, hCα0, hα⟩ := chartCoframe_jets
  obtain ⟨Ci, hCi0, hCi⟩ := n4e_invnorm
  obtain ⟨Cj, hCj0, hread⟩ := basicPull_read 3 3
  have hCg0 : 0 ≤ max Cg 0 := le_max_right _ _
  set K : ℝ := 18 * (max Cg 0 + 176) * Cα ^ 2 * 64 + 24 * (4 * Ci) * Cα ^ 3 * 512 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Cj * K, by positivity, ?_⟩
  intro P h23 hgs Fm Ah hAh hjets AH n₀ north x₀ ψ₀ s hG h2s
  have hs : 0 < s := hG.1
  have hT := P.LT_pos
  have hg := P.gs_pos
  have mt0 := BulkTorsion.mt_pos P
  have hR := AH.two_lt_R₁
  have hx0 : 0 < ‖x₀‖ := by have := hG.2.1; linarith
  have hxr : P.gs * ‖x₀‖ ≤ P.LT / 4 := by
    have := hG.2.2.2.1; have e : Scales.rc P = P.LT / 8 := rfl; rw [e] at this; linarith
  have hsLT : s ≤ P.LT := by linarith
  set X₀ : E3 := P.gs • xtOf (fun i ↦ x₀ i) with hX₀def
  have hX₀ : ‖X₀‖ = P.gs * ‖x₀‖ := by
    rw [hX₀def, norm_smul, Real.norm_of_nonneg hg.le, n4e_xtOf_norm]
  set U : Set NX := {p : NX | ‖p.1‖ < 2 * s ∧ ‖p.2 - X₀‖ < s / 4} with hUdef
  have hU : IsOpen U := by
    have h1 : IsOpen {p : NX | ‖p.1‖ < 2 * s} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    have h2 : IsOpen {p : NX | ‖p.2 - X₀‖ < s / 4} :=
      isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const
    exact h1.inter h2
  have hUlo : ∀ p ∈ U, 7 / 8 * (P.gs * ‖x₀‖) ≤ ‖p.2‖ := fun p hp ↦ by
    have a := norm_sub_norm_le X₀ p.2
    rw [norm_sub_rev, hX₀] at a
    have b : ‖p.2 - X₀‖ < s / 4 := hp.2
    linarith
  have hUhi : ∀ p ∈ U, ‖p.2‖ < 3 * P.LT / 8 := fun p hp ↦ by
    have a := norm_le_insert' p.2 X₀
    rw [hX₀] at a
    have b : ‖p.2 - X₀‖ < s / 4 := hp.2
    linarith
  have hUne : ∀ p ∈ U, p.2 ≠ 0 := fun p hp h0 ↦ by
    have := hUlo p hp; rw [h0, norm_zero] at this; nlinarith
  set B : ℝ := K * (Scales.mt P * P.LT + 1 / ‖x₀‖) with hBdef
  -- the jets at a point of the box
  have key : ∀ p : NX, ‖p.1‖ ≤ s → ‖p.2 - X₀‖ ≤ s / 8 → JB 3 U p s B (nxFramed P n₀ (phiExt0NX P Fm Ah)) := by
    intro p hp1 hp2
    have hpU : p ∈ U := ⟨by linarith, by linarith⟩
    have hp2lo : 15 / 16 * (P.gs * ‖x₀‖) ≤ ‖p.2‖ := by
      have := norm_sub_norm_le X₀ p.2
      rw [norm_sub_rev] at this; rw [hX₀] at this; linarith
    have hp2hi : ‖p.2‖ ≤ 9 * P.LT / 32 := by
      have := norm_le_insert' p.2 X₀; rw [hX₀] at this; linarith
    have hpn : ‖p‖ ≤ P.LT := by rw [Prod.norm_def]; exact max_le (by linarith) (by linarith)
    -- coframe
    have hαJB : ∀ i, JB 3 U p s Cα (alphaF P Fm n₀ i) := fun i ↦ by
      obtain ⟨hcd, hb⟩ := hα P h23 Fm n₀ i
      have h0 : JB 3 U p P.LT Cα (chartCoframe P Fm n₀ i) :=
        ⟨hcd.contDiffOn, fun m hm ↦ hb m (by omega) p (by linarith) (by linarith)⟩
      exact n4e_JB_rescale (JB.comp_lie hU hpU
        (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toLinearIsometry h0) hs hsLT hCα0
    -- connection part
    have hAh' : ContDiffOn ℝ ∞ (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q))
        {p : NX | ‖p.2‖ < 3 * P.LT / 8} :=
      (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
        (NX →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (NX [⋀^Fin 1]→L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn hAh
    have hJB1 : JB 3 U p P.LT (max Cg 0 * (Scales.mt P * P.LT)) (nxFramed P n₀
        (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q))) := by
      refine ⟨(contDiffOn_nxFramed_inf P n₀ _ hAh').mono (fun q hq ↦ hUhi q hq), fun m hm ↦ ?_⟩
      refine (hjets n₀ m (by omega) p (by linarith) hp2hi).trans ?_
      have e : P.LT ^ (1 - (m : ℤ)) = P.LT * P.LT ^ (-(m : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hT.ne', zpow_one]
      rw [e]
      have h1 : 0 ≤ Scales.mt P * P.LT * P.LT ^ (-(m : ℤ)) := by positivity
      have h2 : Cg ≤ max Cg 0 := le_max_left _ _
      nlinarith [mul_le_mul_of_nonneg_right h2 h1]
    have hJB2 : JB 3 U p P.LT (22 * 2 ^ 3 * (Scales.mt P * P.LT))
        (fun η ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (thetaHat P η)) :=
      JB.comp_lie hU hpU (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toLinearIsometry
        (thetaHat_JB P 3 hU hpU hpn)
    have e1 : nxFramed P n₀ (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q) -
          thetaLinNX P q) =
        fun η ↦ nxFramed P n₀ (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q)) η -
          ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (thetaHat P η) := by
      funext η
      rw [← thetaFramed_eq P n₀ η]
      unfold nxFramed
      ext v
      simp
    have haJB : JB 3 U p s ((max Cg 0 + 176) * (Scales.mt P * P.LT))
        (nxFramed P n₀ (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q) -
          thetaLinNX P q)) := by
      rw [e1]
      refine n4e_JB_rescale (JB.mono (hJB1.sub hU hpU hJB2) hT (le_of_eq (by ring))) hs hsLT (by positivity)
    -- scalar coefficients
    have hsJB : ∀ F : Fam, JB 3 U p s (4 * Ci / ‖x₀‖)
        (fun η ↦ 1 - wA P Fm F (nxPt P n₀ η).2) := by
      intro F
      by_cases hF : F = Fm
      · have e : (fun η ↦ 1 - wA P Fm F (nxPt P n₀ η).2) = fun _ ↦ (0 : ℝ) := by
          funext η; simp [wA, hF]
        rw [e]; exact JB.zero.mono hs (by positivity)
      · have e : (fun η ↦ 1 - wA P Fm F (nxPt P n₀ η).2) = fun η : NX ↦ (2 * P.gs) * ‖η.2‖⁻¹ := by
          funext η; simp only [wA, hF, ite_false]; show 1 - (1 - 2 * P.gs / ‖η.2‖) = _; ring
        rw [e]
        have h := n4e_inv_JB hCi0 hCi hU hUne hpU hs (ρ := 15 / 16 * (P.gs * ‖x₀‖)) (c := 2 * P.gs)
          (by linarith) hp2lo (by positivity)
        refine h.mono hs (le_of_eq_of_le rfl ?_)
        rw [div_le_div_iff₀ (by positivity) hx0]
        have : 0 ≤ Ci * P.gs * ‖x₀‖ := by positivity
        nlinarith
    let sv : Fin 4 → NX → ℝ := fun j η ↦ 1 - wA P Fm (![Fam.F0, Fam.F3, Fam.F1, Fam.F2] j) (nxPt P n₀ η).2
    have hbig := jets_phiForm 3 hU hpU hs (alphaF P Fm n₀)
      (nxFramed P n₀ (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q) - thetaLinNX P q))
      sv hαJB haJB (fun j ↦ hsJB (![Fam.F0, Fam.F3, Fam.F1, Fam.F2] j))
    have eq : nxFramed P n₀ (phiExt0NX P Fm Ah) = phiForm (alphaF P Fm n₀)
        (nxFramed P n₀ (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q) -
          thetaLinNX P q)) sv := by
      funext η
      rw [n4e_framed]
      rfl
    rw [eq]
    refine hbig.mono hs ?_
    rw [hBdef, hK]
    have hA : 0 ≤ Scales.mt P * P.LT := by positivity
    have hb : 0 ≤ 1 / ‖x₀‖ := by positivity
    have e2 : 4 * Ci / ‖x₀‖ = 4 * Ci * (1 / ‖x₀‖) := by ring
    rw [e2]
    have c1 : 0 ≤ 18 * (max Cg 0 + 176) * Cα ^ 2 * 64 * (1 / ‖x₀‖) := by positivity
    have c2 : 0 ≤ 24 * (4 * Ci) * Cα ^ 3 * 512 * (Scales.mt P * P.LT) := by positivity
    nlinarith [c1, c2]
  -- apply `basicPull_read`
  have hX0mem : (((0 : E3), X₀) : NX) ∈ U := ⟨by simp; linarith, by simp; linarith⟩
  have hcd : ContDiffOn ℝ 3 (nxFramed P n₀ (phiExt0NX P Fm Ah))
      {p : NX | ‖p.1‖ < 2 * s ∧ ‖p.2 - P.gs • xtOf (fun i ↦ x₀ i)‖ < s / 4} :=
    (key ((0 : E3), X₀) (by simp; linarith) (by simp; linarith)).1.of_le
      (WithTop.coe_le_coe.2 (by exact_mod_cast le_top))
  have hbd : ∀ i ≤ 3, ∀ p : NX, ‖p.1‖ ≤ s → ‖p.2 - P.gs • xtOf (fun i ↦ x₀ i)‖ ≤ s / 8 →
      s ^ i * ‖iteratedFDeriv ℝ i (nxFramed P n₀ (phiExt0NX P Fm Ah)) p‖ ≤ B := by
    intro i hi p hp1 hp2
    have h := (key p hp1 hp2).2 i hi
    have hsi : 0 < s ^ i := by positivity
    calc s ^ i * ‖iteratedFDeriv ℝ i (nxFramed P n₀ (phiExt0NX P Fm Ah)) p‖ ≤ s ^ i * (B * s ^ (-(i : ℤ))) :=
          mul_le_mul_of_nonneg_left h hsi.le
      _ = B := by rw [zpow_neg, zpow_natCast]; field_simp
  have := hread P AH n₀ north x₀ ψ₀ s (2 * Scales.rc P) (phiExt0NX P Fm Ah) B hG hcd hbd
  rwa [show Cj * B = Cj * K * (Scales.mt P * P.LT + 1 / ‖x₀‖) by rw [hBdef]; ring] at this

end ArrNearN4
end Approx
end EinsteinSmallDiameter
