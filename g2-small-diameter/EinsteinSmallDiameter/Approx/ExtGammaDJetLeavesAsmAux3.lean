import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesBase
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOwn
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOther
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAsmAux2

/-!
# DJ-9 helpers, part 3: `mainR_jets` (Leibniz assembly of `mainR` from the statements of `Rb_jets`, `Ro_jets`,
`Rf_jets`, `Pa_own_jets`, `Pa_other_jets`, `Jp_chiP_jets`)
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace AsmAux3

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX AsmAux1 AsmAux2

theorem norm_wedgeC22_le (a b : NX [⋀^Fin 2]→L[ℝ] ℝ) : ‖ExtJet.wedgeC 2 2 a b‖ ≤ 6 * ‖a‖ * ‖b‖ := by
  have := ExtJet.norm_wedgeC_le 2 2 a b
  norm_num [Nat.choose] at this
  simpa using this

theorem norm_wedgeC13_le (a : NX [⋀^Fin 1]→L[ℝ] ℝ) (b : NX [⋀^Fin 3]→L[ℝ] ℝ) :
    ‖ExtJet.wedgeC 1 3 a b‖ ≤ 4 * ‖a‖ * ‖b‖ := by
  have := ExtJet.norm_wedgeC_le 1 3 a b
  norm_num [Nat.choose] at this
  simpa using this

theorem card_S4 : ((Curv.CM.S4 : Finset Fam).card : ℝ) = 4 := by
  have : (Curv.CM.S4 : Finset Fam).card = 4 := by simp [Curv.CM.S4]
  rw [this]; norm_num

/-- Pointwise assembly: from jet bounds of the pieces to the bound of `mainR`. -/
theorem mainR_JB (P : Params) (Fm : Fam) (a b : ℝ) (n₀ : E3) (X Cb Co Cf Cp CJ : ℝ) (hX : 0 ≤ X)
    (hCb : 0 ≤ Cb) (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hCp : 0 ≤ Cp) (hCJ : 0 ≤ CJ)
    (hRb : JetB P 3 (Rb P Fm a b n₀) (Cb * X)) (hRo : JetB P 3 (Ro P Fm n₀) (Co * X))
    (hRf : ∀ F ∈ Curv.CM.S4.erase Fm, JetB P 3 (Rf P Fm n₀ F) (Cf * X))
    (hPa : ∀ F ∈ Curv.CM.S4, JetB P 3 (Pa P Fm n₀ F) (Cp * X))
    (hJ : JetB P 3 (Jp P Fm n₀) CJ) (hχ : ∀ F, JetB P 3 (chiP P Fm n₀ F) CJ) :
    JetB P 3 (mainR P Fm a b n₀) ((48 * (Cb + Co + 3 * Cf) * CJ + 128 * Cp * CJ) * X) := by
  have hT := P.LT_pos
  refine jetB_of_JB P 3 _ _ (fun ξ h1 h2 => ?_)
  have hU := tube_open P
  have hξ := mem_tube_of_region P ξ h2
  have j1 := JB_of_jetB P (k := 3) le_rfl hRb ξ h1 h2
  have j2 := JB_of_jetB P (k := 3) le_rfl hRo ξ h1 h2
  have j3 := ExtJet.JB.finsetSum hU hξ (Curv.CM.S4.erase Fm) (fun F hF => JB_of_jetB P (k := 3) le_rfl (hRf F hF) ξ h1 h2)
  rw [card_erase_S4] at j3
  have jS := (j1.add hU hξ j2).add hU hξ j3
  have jJ := JB_of_jetB P (k := 3) le_rfl hJ ξ h1 h2
  have jW := ExtJet.JB.bil hU hξ hT (ExtJet.wedgeC 2 2) (β := 6) (by norm_num) norm_wedgeC22_le jS jJ
  have jP : ∀ F ∈ Curv.CM.S4, ExtJet.JB 3 (tube P) ξ P.LT (4 * (Cp * X) * CJ * 2 ^ 3)
      (fun y => ExtJet.wedgeC 1 3 (Pa P Fm n₀ F y) (chiP P Fm n₀ F y)) := fun F hF =>
    ExtJet.JB.bil hU hξ hT (ExtJet.wedgeC 1 3) (β := 4) (by norm_num) norm_wedgeC13_le
      (JB_of_jetB P (k := 3) le_rfl (hPa F hF) ξ h1 h2) (JB_of_jetB P (k := 3) le_rfl (hχ F) ξ h1 h2)
  have jQ := ExtJet.JB.finsetSum hU hξ Curv.CM.S4 jP
  rw [card_S4] at jQ
  have jT := jW.add hU hξ jQ
  refine ExtJet.JB.mono jT hT (le_of_eq ?_)
  ring

theorem mainR_jets_aux : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : ℝ), |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
    ∀ (Fm : Fam) (n₀ : E3),
    JetB P 3 (mainR P Fm a b n₀) (C * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) := by
  obtain ⟨Cb, hCb, hb⟩ := Rb_jets
  obtain ⟨Co, hCo, ho⟩ := Ro_jets
  obtain ⟨Cf, hCf, hf⟩ := Rf_jets
  obtain ⟨Cq, hCq, hq⟩ := Pa_own_jets
  obtain ⟨Cr, hCr, hr⟩ := Pa_other_jets
  obtain ⟨CJ, hCJ, hJ⟩ := Jp_chiP_jets_aux
  refine ⟨(48 * (Cb + Co + 3 * Cf) * CJ + 128 * max Cq Cr * CJ), by positivity, ?_⟩
  intro P h23 hgs a b ha hb' Fm n₀
  have hm := BulkTorsion.mt_pos P
  have he := PotAux2a.eps_pos P h23 hgs
  have hl := PotAux2a.one_le_logeps P h23 hgs
  have hmono : ∀ (C : ℝ), 0 ≤ C → C * Scales.mt P * Scales.ε P ≤ C * (Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) := by
    intro C hC
    have : 0 ≤ C * (Scales.mt P * Scales.ε P) := by positivity
    nlinarith
  have hX : 0 ≤ Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P) := by positivity
  have e : ∀ C : ℝ, C * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P) =
      C * (Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) := fun C => by ring
  have hRb := jetB_mono P (hb P h23 hgs a b ha hb' Fm n₀) (hmono Cb hCb)
  have hRo : JetB P 3 (Ro P Fm n₀) (Co * (Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P))) := by
    have := ho P h23 hgs Fm n₀; rwa [e] at this
  have hRf : ∀ F ∈ Curv.CM.S4.erase Fm,
      JetB P 3 (Rf P Fm n₀ F) (Cf * (Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P))) := fun F hF => by
    have := hf P h23 hgs Fm F (Finset.ne_of_mem_erase hF) n₀; rwa [e] at this
  have hPa : ∀ F ∈ Curv.CM.S4, JetB P 3 (Pa P Fm n₀ F) (max Cq Cr * (Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P))) := by
    intro F _
    by_cases hF : F = Fm
    · subst hF
      exact jetB_mono P (jetB_mono P (hq P h23 hgs F n₀) (hmono Cq hCq))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
    · exact jetB_mono P (jetB_mono P (hr P h23 hgs Fm F hF n₀) (hmono Cr hCr))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hX)
  have := mainR_JB P Fm a b n₀ _ Cb Co Cf (max Cq Cr) CJ hX hCb hCo hCf (le_trans hCq (le_max_left _ _)) hCJ
    hRb hRo hRf hPa (hJ P h23 Fm n₀).1 (hJ P h23 Fm n₀).2
  rw [e]; exact this

end AsmAux3
end DJet
end Approx
end EinsteinSmallDiameter
