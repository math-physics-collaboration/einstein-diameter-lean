import EinsteinSmallDiameter.Approx.ExtGammaExtJetAux2
import EinsteinSmallDiameter.Approx.ExtGammaExtJetAux3
import EinsteinSmallDiameter.Approx.ExtGammaExtJetAux4

/-!
# `ExtGammaExtJetAux5`: `phiExt_jets` (core statement)

`phiExt_jets_core`: `|∇^kφ_ext| ≤ C ε log(1/ε) L_T^{−k}`, `k ≤ 4`, frame-normalised, for every `Ah` that is smooth on the wide
tube with the jets of `GaugeExt.jets` (stated here as hypotheses so that the file does not import `ExtGammaLeaves`).
Route: `framed_phiExt` (Aux4) writes `nxFramed φ_ext` as `a ∧ Ĵ₀ + Σ s_F V̂_F`; `a = nxFramed Ah − θ̂` (jets: hypothesis and
`thetaHat_JB`, Aux2), `α_i` (JF3 `chartCoframe_jets`), `s_F = Σ_{F'≠F} hRegChart` (`hRegChart_jets`, J3/J4); Leibniz `jets_phiForm` (Aux3).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

theorem hRegChart_JB (P : Params) (k : ℕ) (hk : k ≤ 6) {p : NX} {Cr : ℝ} (hCr : 0 ≤ Cr) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (Fm F : Fam) (n₀ : E3)
    (hc : ContDiffOn ℝ ∞ (hRegChart P Fm F n₀) {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8})
    (hb : |hRegChart P Fm F n₀ p| ≤ Cr * Scales.ε P * Real.log (1 / Scales.ε P))
    (hb' : ∀ m : ℕ, 1 ≤ m → m ≤ 6 → ‖iteratedFDeriv ℝ m (hRegChart P Fm F n₀) p‖ ≤ Cr * Scales.ε P * P.LT ^ (-(m : ℤ))) :
    JB k {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} p P.LT (Cr * Scales.ε P * Real.log (1 / Scales.ε P))
      (hRegChart P Fm F n₀) := by
  have hε := PotAux2a.eps_pos P h23 hgs
  have hLg := PotAux2a.one_le_logeps P h23 hgs
  have hT := P.LT_pos
  refine ⟨hc, fun m hm => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simpa using hb
  · refine (hb' m hm0 (hm.trans hk)).trans ?_
    have h0 : 0 ≤ Cr * Scales.ε P * P.LT ^ (-(m : ℤ)) := by positivity
    have : Cr * Scales.ε P * P.LT ^ (-(m : ℤ)) * 1 ≤ Cr * Scales.ε P * P.LT ^ (-(m : ℤ)) * Real.log (1 / Scales.ε P) :=
      mul_le_mul_of_nonneg_left hLg h0
    nlinarith [this]

theorem mt_LT_eq (P : Params) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) :
    Scales.mt P * P.LT = Real.pi / 5 * Scales.ε P := by
  have hT := P.LT_pos
  have hp := Real.pi_pos
  unfold Scales.ε
  rw [hgs]
  field_simp

theorem phiExt_jets_core (Cg : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)),
    ContDiffOn ℝ ∞ Ah {p : NX | ‖p.2‖ < 3 * P.LT / 8} →
    (∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀
        (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q))) p‖ ≤
        Cg * Scales.mt P * P.LT ^ (1 - (k : ℤ))) →
    ∀ (n₀ : E3) (k : ℕ), k ≤ 4 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀ (phiExtNX P Fm Ah)) p‖ ≤
        C * Scales.ε P * Real.log (1 / Scales.ε P) * P.LT ^ (-(k : ℤ)) := by
  obtain ⟨Cα, hCα0, hα⟩ := chartCoframe_jets
  obtain ⟨Cr, hCr0, hr⟩ := hRegChart_jets
  have hCg0 : 0 ≤ max Cg 0 := le_max_right _ _
  refine ⟨18 * (max Cg 0 + 352) * (Real.pi / 5) * Cα ^ 2 * 256 + 72 * Cr * Cα ^ 3 * 4096, by positivity, ?_⟩
  intro P h23 hgs Fm Ah hAh hjets n₀ k hk p hp1 hp2
  have hT := P.LT_pos
  have hε := PotAux2a.eps_pos P h23 hgs
  have hLg := PotAux2a.one_le_logeps P h23 hgs
  have hmt := mt_LT_eq P hgs
  have mt0 := BulkTorsion.mt_pos P
  set U : Set NX := {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  have hpU : p ∈ U := by simp only [hUdef, Set.mem_setOf_eq]; linarith
  have hpn : ‖p‖ ≤ P.LT := by rw [Prod.norm_def]; exact max_le hp1 (by linarith)
  -- the coframe
  have hαJB : ∀ i, JB k U p P.LT Cα (alphaF P Fm n₀ i) := fun i => by
    obtain ⟨hcd, hb⟩ := hα P h23 Fm n₀ i
    have h0 : JB k U p P.LT Cα (chartCoframe P Fm n₀ i) :=
      ⟨hcd.contDiffOn, fun m hm => hb m (by omega) p (by linarith) (by linarith)⟩
    exact JB.comp_lie hU hpU (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toLinearIsometry h0
  -- the connection part
  have hAh' : ContDiffOn ℝ ∞ (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q)) U :=
    by
    have h := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
      (NX →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (NX [⋀^Fin 1]→L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn hAh
    exact h
  have hJB1 : JB k U p P.LT (max Cg 0 * (Scales.mt P * P.LT)) (nxFramed P n₀
      (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q))) := by
    refine ⟨contDiffOn_nxFramed_inf P n₀ _ hAh', fun m hm => ?_⟩
    refine (hjets n₀ m (by omega) p hp1 hp2).trans ?_
    have e : P.LT ^ (1 - (m : ℤ)) = P.LT * P.LT ^ (-(m : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ hT.ne', zpow_one]
    rw [e]
    have h1 : 0 ≤ Scales.mt P * P.LT * P.LT ^ (-(m : ℤ)) := by positivity
    have h2 : Cg ≤ max Cg 0 := le_max_left _ _
    nlinarith [mul_le_mul_of_nonneg_right h2 h1]
  have hJB2 : JB k U p P.LT (22 * 2 ^ k * (Scales.mt P * P.LT)) (fun η => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (thetaHat P η)) :=
    JB.comp_lie hU hpU (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toLinearIsometry
      (thetaHat_JB P k hU hpU hpn)
  have e1 : nxFramed P n₀ (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q) - thetaLinNX P q) =
      fun η => nxFramed P n₀ (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q)) η -
        ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (thetaHat P η) := by
    funext η
    rw [← thetaFramed_eq P n₀ η]
    unfold nxFramed
    ext v
    simp
  have haJB : JB k U p P.LT ((max Cg 0 + 22 * 2 ^ k) * (Scales.mt P * P.LT))
      (nxFramed P n₀ (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q) - thetaLinNX P q)) := by
    rw [e1]
    exact JB.mono (hJB1.sub hU hpU hJB2) hT (le_of_eq (by ring))
  -- the scalar coefficients
  have hsJB : ∀ F : Fam, JB k U p P.LT (3 * (Cr * Scales.ε P * Real.log (1 / Scales.ε P)))
      (fun η => cF P F (chartF P Fm (nxPt P n₀ η).1 (nxPt P n₀ η).2) - wA P Fm F (nxPt P n₀ η).2) := by
    intro F
    have e : (fun η => cF P F (chartF P Fm (nxPt P n₀ η).1 (nxPt P n₀ η).2) - wA P Fm F (nxPt P n₀ η).2) =
        fun η => ∑ F' ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F, hRegChart P Fm F' n₀ η :=
      funext (sF_eq P Fm F n₀)
    rw [e]
    have hcard : (({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F).card = 3 := by
      cases F <;> decide
    have := JB.finsetSum hU hpU (({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F)
      (B := Cr * Scales.ε P * Real.log (1 / Scales.ε P)) (f := fun F' η => hRegChart P Fm F' n₀ η)
      (fun F' _ => by
        obtain ⟨hc, hb⟩ := hr P h23 hgs Fm F' n₀
        obtain ⟨hb0, hb1⟩ := hb p hp1 hp2
        exact hRegChart_JB P k (by omega) hCr0 h23 hgs Fm F' n₀ hc hb0 hb1)
    rw [hcard] at this
    simpa using this
  let sv : Fin 4 → NX → ℝ := fun j η =>
    cF P (![Fam.F0, Fam.F3, Fam.F1, Fam.F2] j) (chartF P Fm (nxPt P n₀ η).1 (nxPt P n₀ η).2) -
      wA P Fm (![Fam.F0, Fam.F3, Fam.F1, Fam.F2] j) (nxPt P n₀ η).2
  have hbig := jets_phiForm k hU hpU hT (alphaF P Fm n₀)
    (nxFramed P n₀ (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q) - thetaLinNX P q))
    sv hαJB haJB (fun j => hsJB (![Fam.F0, Fam.F3, Fam.F1, Fam.F2] j))
  have eq : nxFramed P n₀ (phiExtNX P Fm Ah) = phiForm (alphaF P Fm n₀)
      (nxFramed P n₀ (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q) - thetaLinNX P q)) sv := by
    funext η
    rw [framed_phiExt]
    rfl
  rw [eq]
  refine (hbig.2 k le_rfl).trans ?_
  -- numerics
  set X := Scales.ε P with hX
  set Lg := Real.log (1 / Scales.ε P) with hLgdef
  have ht1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have ht16 : (2 : ℝ) ^ k ≤ 16 := by
    calc (2 : ℝ) ^ k ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
      _ = 16 := by norm_num
  have hLp : 0 ≤ P.LT ^ (-(k : ℤ)) := by positivity
  have hXLg : X ≤ X * Lg := by nlinarith
  have hB : 18 * ((max Cg 0 + 22 * 2 ^ k) * (Scales.mt P * P.LT)) * Cα ^ 2 * (2 ^ k) ^ 2 +
      24 * (3 * (Cr * X * Lg)) * Cα ^ 3 * (2 ^ k) ^ 3 ≤
      (18 * (max Cg 0 + 352) * (Real.pi / 5) * Cα ^ 2 * 256 + 72 * Cr * Cα ^ 3 * 4096) * X * Lg := by
    rw [hmt]
    have t2 : ((2 : ℝ) ^ k) ^ 2 ≤ 256 := by nlinarith
    have t3 : ((2 : ℝ) ^ k) ^ 3 ≤ 4096 := by nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2 ^ k) ht16 3]
    have c1 : (max Cg 0 + 22 * 2 ^ k) ≤ max Cg 0 + 352 := by linarith
    have hπ := Real.pi_pos
    have A1 : 18 * ((max Cg 0 + 22 * 2 ^ k) * (Real.pi / 5 * X)) * Cα ^ 2 * (2 ^ k) ^ 2 ≤
        18 * ((max Cg 0 + 352) * (Real.pi / 5 * X)) * Cα ^ 2 * 256 := by gcongr
    have A2 : 24 * (3 * (Cr * X * Lg)) * Cα ^ 3 * (2 ^ k) ^ 3 ≤ 24 * (3 * (Cr * X * Lg)) * Cα ^ 3 * 4096 := by gcongr
    have A3 : 18 * ((max Cg 0 + 352) * (Real.pi / 5 * X)) * Cα ^ 2 * 256 ≤
        18 * (max Cg 0 + 352) * (Real.pi / 5) * Cα ^ 2 * 256 * (X * Lg) := by
      have : 0 ≤ 18 * (max Cg 0 + 352) * (Real.pi / 5) * Cα ^ 2 * 256 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hXLg this]
    nlinarith [A1, A2, A3]
  exact mul_le_mul_of_nonneg_right hB hLp |>.trans_eq' rfl |>.trans (le_of_eq (by ring))

end ExtJet
end Approx
end EinsteinSmallDiameter
