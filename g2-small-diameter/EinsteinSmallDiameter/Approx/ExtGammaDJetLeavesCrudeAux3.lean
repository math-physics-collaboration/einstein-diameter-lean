import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesCrudeAux2

/-!
# `crudeD_jets` helper 3 (DJ-8): assembly
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace CrudeAux

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX GaugeExtX.JFAux
open EinsteinSmallDiameter.Approx.ExtJet

theorem JB_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {U : Set NX} {ξ : NX} {L B : ℝ}
    {f g : NX → E} (h : ∀ η, f η = g η) (hf : JB k U ξ L B f) : JB k U ξ L B g := by
  have : f = g := funext h
  rw [← this]; exact hf

theorem norm_wedgeC13_le' (a : NX [⋀^Fin 1]→L[ℝ] ℝ) (b : NX [⋀^Fin 3]→L[ℝ] ℝ) :
    ‖wedgeC 1 3 a b‖ ≤ 4 * ‖a‖ * ‖b‖ := by
  have := norm_wedgeC_le 1 3 a b
  norm_num [Nat.choose] at this
  simpa using this

theorem crudeD_jets_aux (Cg : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)),
    ContDiffOn ℝ ∞ Ah (tube P) →
    (∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀
        (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q))) p‖ ≤
        Cg * Scales.mt P * P.LT ^ (1 - (k : ℤ))) →
    ∀ n₀ : E3, JetB P 3 (crudeD P Fm Ah n₀)
      (C * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) := by
  obtain ⟨Cr, hCr0, hr⟩ := hRegChart_jets
  have hCg0 : 0 ≤ max Cg 0 := le_max_right _ _
  refine ⟨150000 * (max Cg 0 + 176) + 20000000 * Cr, by positivity, ?_⟩
  intro P h23 hgs Fm Ah hAh hjets n₀
  have hT := P.LT_pos
  have hε := PotAux2a.eps_pos P h23 hgs
  have hLg := PotAux2a.one_le_logeps P h23 hgs
  have hmt := mt_LT_eq P hgs
  have mt0 := BulkTorsion.mt_pos P
  set U : Set NX := tube P with hUdef
  have hU : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  have hAh' : ContDiffOn ℝ ∞ (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q)) U := by
    have h := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
      (NX →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (NX [⋀^Fin 1]→L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn hAh
    exact h
  have hmain : ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      JB 3 U p P.LT ((150000 * (max Cg 0 + 176) + 20000000 * Cr) * Scales.mt P * Scales.ε P *
        Real.log (1 / Scales.ε P)) (crudeD P Fm Ah n₀) := by
    intro p hp1 hp2
    have hpU : p ∈ U := by simp only [hUdef, tube, Set.mem_setOf_eq]; linarith
    have hpn : ‖p‖ ≤ P.LT := by rw [Prod.norm_def]; exact max_le hp1 (by linarith)
    -- `a`
    have hJB1 : JB 3 U p P.LT (max Cg 0 * (Scales.mt P * P.LT)) (nxFramed P n₀
        (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q))) := by
      refine ⟨contDiffOn_nxFramed_inf P n₀ _ hAh', fun m hm => ?_⟩
      refine (hjets n₀ m (by omega) p hp1 hp2).trans ?_
      have e : P.LT ^ (1 - (m : ℤ)) = P.LT * P.LT ^ (-(m : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hT.ne', zpow_one]
      rw [e]
      have h1 : 0 ≤ Scales.mt P * P.LT * P.LT ^ (-(m : ℤ)) := by positivity
      have h2 : Cg ≤ max Cg 0 := le_max_left _ _
      nlinarith [mul_le_mul_of_nonneg_right h2 h1]
    have hJB2 : JB 3 U p P.LT (22 * 2 ^ 3 * (Scales.mt P * P.LT))
        (fun η => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (thetaHat P η)) :=
      JB.comp_lie hU hpU (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toLinearIsometry
        (thetaHat_JB P 3 hU hpU hpn)
    have e1 : nxFramed P n₀ (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q) - thetaLinNX P q) =
        fun η => nxFramed P n₀ (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q)) η -
          ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (thetaHat P η) := by
      funext η
      rw [← thetaFramed_eq P n₀ η]
      unfold nxFramed
      ext v
      simp
    have haJB : JB 3 U p P.LT ((max Cg 0 + 22 * 2 ^ 3) * (Scales.mt P * P.LT)) (aF P Ah n₀) := by
      have : aF P Ah n₀ = nxFramed P n₀ (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q) - thetaLinNX P q) := by
        funext η; rfl
      rw [this, e1]
      exact JB.mono (hJB1.sub hU hpU hJB2) hT (le_of_eq (by ring))
    -- `s_F`
    have hsJB : ∀ F : Fam, JB 3 U p P.LT (3 * (Cr * Scales.ε P * Real.log (1 / Scales.ε P))) (sF P Fm n₀ F) := by
      intro F
      have e : sF P Fm n₀ F = fun η => ∑ F' ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F, hRegChart P Fm F' n₀ η :=
        funext (sF_eq P Fm F n₀)
      rw [e]
      have hcard : (({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F).card = 3 := by
        cases F <;> decide
      have := JB.finsetSum hU hpU (({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F)
        (B := Cr * Scales.ε P * Real.log (1 / Scales.ε P)) (f := fun F' η => hRegChart P Fm F' n₀ η)
        (fun F' _ => by
          obtain ⟨hc, hb⟩ := hr P h23 hgs Fm F' n₀
          obtain ⟨hb0, hb1⟩ := hb p hp1 hp2
          exact hRegChart_JB P 3 (by omega) hCr0 h23 hgs Fm F' n₀ hc hb0 hb1)
      rw [hcard] at this
      simpa using this
    -- products
    have hdJ := dJp_JB P Fm n₀ hU hpU hpn
    have hT1 := JB.bil hU hpU hT (wedgeC 1 3) (β := 4) (by norm_num) norm_wedgeC13_le' haJB hdJ
    have hT2 : ∀ F : Fam, JB 3 U p P.LT (1 * (3 * (Cr * Scales.ε P * Real.log (1 / Scales.ε P))) *
        (196608 * Scales.mt P) * 2 ^ 3) (fun y => sF P Fm n₀ F y • (extDeriv (Vp P Fm n₀ F) y : NX [⋀^Fin (3 + 1)]→L[ℝ] ℝ)) := by
      intro F
      have := JB.bil hU hpU hT (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NX [⋀^Fin (3 + 1)]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin (3 + 1)]→L[ℝ] ℝ))
        (β := 1) (by norm_num) (fun a b => by simpa using norm_smul_le a b) (hsJB F) (dVp_JB P Fm n₀ F hU hpU hpn)
      simpa only [ContinuousLinearMap.lsmul_apply] using this
    have hsum := JB.finsetSum hU hpU Curv.CM.S4 (fun F _ => hT2 F)
    have hcard : (Curv.CM.S4).card = 4 := by simp [Curv.CM.S4]
    rw [hcard] at hsum
    have hfull := (hT1.neg).add hU hpU hsum
    refine JB.mono (JB_congr (fun η => ?_) hfull) hT ?_
    · rfl
    · -- numerics
      push_cast
      set X := Scales.ε P with hX
      set Lg := Real.log (1 / Scales.ε P) with hLgdef
      have hXLg : X ≤ X * Lg := by nlinarith
      have hpi := Real.pi_le_four
      have hLp : (0 : ℝ) < Scales.mt P := mt0
      have ht : Scales.mt P * P.LT ≤ 4 / 5 * X := by
        rw [hmt]; have := mul_le_mul_of_nonneg_right hpi hε.le; nlinarith
      set M := max Cg 0 with hM
      have hM176 : 0 ≤ M + 176 := by positivity
      have A1 : 4 * ((M + 22 * 2 ^ 3) * (Scales.mt P * P.LT)) * (4608 * Scales.mt P) * 2 ^ 3 ≤
          150000 * (M + 176) * Scales.mt P * (X * Lg) := by
        have e1 : 4 * ((M + 22 * 2 ^ 3) * (Scales.mt P * P.LT)) * (4608 * Scales.mt P) * 2 ^ 3 =
            147456 * (M + 176) * (Scales.mt P * (Scales.mt P * P.LT)) := by ring
        rw [e1]
        have h2 : Scales.mt P * (Scales.mt P * P.LT) ≤ Scales.mt P * (4 / 5 * X) := by gcongr
        have h3 : 4 / 5 * X ≤ X * Lg := by nlinarith
        have h4 : Scales.mt P * (Scales.mt P * P.LT) ≤ Scales.mt P * (X * Lg) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 hLp.le)
        nlinarith [mul_le_mul_of_nonneg_left h4 hM176, mul_nonneg hM176 hLp.le, mul_nonneg hM176 (mul_nonneg hLp.le hε.le)]
      have A2 : 4 * (1 * (3 * (Cr * X * Lg)) * (196608 * Scales.mt P) * 2 ^ 3) ≤
          20000000 * Cr * Scales.mt P * (X * Lg) := by
        have : 4 * (1 * (3 * (Cr * X * Lg)) * (196608 * Scales.mt P) * 2 ^ 3) =
            18874368 * Cr * Scales.mt P * (X * Lg) := by ring
        rw [this]
        have : 0 ≤ Cr * Scales.mt P * (X * Lg) := by positivity
        nlinarith
      nlinarith [A1, A2]
  refine ⟨(hmain 0 (by simp [hT.le]) (by simp; positivity)).1, ?_⟩
  intro m hm ξ h1 h2
  exact (hmain ξ h1 h2).2 m hm

end CrudeAux
end DJet
end Approx
end EinsteinSmallDiameter
