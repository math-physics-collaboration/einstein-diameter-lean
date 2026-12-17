import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOwnAux3

/-!
# DJ-6 helpers, part 4: the parallel part of the own family (lemma Bpo)

`Pa Fm Fm = Σ_{c ∈ plI} s_c Φ'_{πc}(X) α_c`, with `πc ∈ {0,1,2}` for `c ∈ plI(Fm)`, `Φ'_p = ∓2m̃X_i ∂_z hreg`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace OwnAux

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX Curv Curv.CM
open EinsteinSmallDiameter.Approx.BulkTorsion
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1b
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1c
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1d
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1e
open EinsteinSmallDiameter.Approx.ExtJet

theorem stdPull_sum (P : Params) (Fm : Fam) (n₀ : E3) {k : ℕ} {ι : Type*} (s : Finset ι)
    (S : ι → Existence.Alt k) (ξ : NX) :
    stdPull P Fm n₀ (∑ i ∈ s, S i) ξ = ∑ i ∈ s, stdPull P Fm n₀ (S i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => ext v; simp [stdPull]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, stdPull_add, ih]

theorem psiPerm_plI (Fm : Fam) (j : Fin 3) : (psiPerm Fm (plI (fidx Fm) j)).val < 3 := by
  cases Fm <;> fin_cases j <;> simp [plI, fidx, psiPerm]

/-- The coefficient of `α_c` in `Pa`. -/
noncomputable def cPa (P : Params) (Fm : Fam) (j : Fin 3) (X : E3a) : ℝ :=
  psiSign Fm (plI (fidx Fm) j) * Phid P (psiPerm Fm (plI (fidx Fm) j)) X

theorem Pa_eq (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (n₀ : E3) (ξ : NX) (hξ : ‖ξ.2‖ < 3 * P.LT / 8) :
    Pa P Fm n₀ Fm ξ = ∑ j : Fin 3, cPa P Fm j ξ.2 • alphaF P Fm n₀ (plI (fidx Fm) j) ξ := by
  unfold Pa BulkTorsion.parS
  rw [stdPull_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [stdPull_smul, stdPull_e1s_succ, uF_own P h23 Fm n₀ ξ hξ]
  rfl

theorem Pa_jets_core : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (n₀ : E3),
    JetB P 3 (Pa P Fm n₀ Fm) (C * Scales.mt P * Scales.ε P) := by
  obtain ⟨Cp, hCp0, hp⟩ := Phid_small
  obtain ⟨Cα, hCα0, hα⟩ := chartCoframe_jets
  refine ⟨3 * (Cp * Cα * 8), by positivity, ?_⟩
  intro P h23 hgs Fm n₀
  have hLT := P.LT_pos
  have hmt := mt_pos P
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  set U : Set NX := {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  have hc : ∀ j, JetOK P.LT (Cp * Scales.mt P * Scales.ε P) (cPa P Fm j) := fun j => by
    have h1 := (hp P h23 hgs _ (psiPerm_plI Fm j)).const_mul (psiSign Fm (plI (fidx Fm) j)) hLT
    rw [abs_psiSign, one_mul] at h1
    exact h1
  have hsnd := fun j => snd_jet hLT (hc j)
  have hαs : ∀ i, ContDiffOn ℝ ∞ (alphaF P Fm n₀ i) U := fun i => by
    have h := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
      (NX →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (NX [⋀^Fin 1]→L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hα P h23 Fm n₀ i).1.contDiffOn (s := U)
    exact h
  have hsum : ContDiffOn ℝ ∞ (fun η : NX => ∑ j : Fin 3, cPa P Fm j η.2 • alphaF P Fm n₀ (plI (fidx Fm) j) η) U :=
    ContDiffOn.sum fun j _ => (hsnd j).1.smul (hαs _)
  have hPa : ∀ η ∈ U, Pa P Fm n₀ Fm η = ∑ j : Fin 3, cPa P Fm j η.2 • alphaF P Fm n₀ (plI (fidx Fm) j) η :=
    fun η hη => Pa_eq P h23 Fm n₀ η hη
  refine ⟨hsum.congr hPa, ?_⟩
  intro m hm ξ hξ1 hξ2
  have hξU : ξ ∈ U := by simp only [hUdef, Set.mem_setOf_eq]; linarith
  have hev : Pa P Fm n₀ Fm =ᶠ[nhds ξ] (fun η : NX => ∑ j : Fin 3,
      cPa P Fm j η.2 • alphaF P Fm n₀ (plI (fidx Fm) j) η) := by
    filter_upwards [hU.mem_nhds hξU] with η hη using hPa η hη
  rw [(hev.iteratedFDeriv ℝ m).self_of_nhds]
  have hαJB : ∀ i, JB 3 U ξ P.LT Cα (alphaF P Fm n₀ i) := fun i => by
    obtain ⟨hcd, hb⟩ := hα P h23 Fm n₀ i
    have h0 : JB 3 U ξ P.LT Cα (chartCoframe P Fm n₀ i) :=
      ⟨hcd.contDiffOn, fun m hm => hb m (by omega) ξ (by linarith) (by linarith)⟩
    exact JB.comp_lie hU hξU (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toLinearIsometry h0
  have hfJB : ∀ j, JB 3 U ξ P.LT (Cp * Scales.mt P * Scales.ε P) (fun η : NX => cPa P Fm j η.2) := fun j =>
    ⟨(hsnd j).1, fun m hm => (hsnd j).2 m (by omega) ξ hξ2⟩
  have hterm : ∀ j, JB 3 U ξ P.LT (1 * (Cp * Scales.mt P * Scales.ε P) * Cα * 2 ^ 3)
      (fun η : NX => cPa P Fm j η.2 • alphaF P Fm n₀ (plI (fidx Fm) j) η) := fun j => by
    have := JB.bil hU hξU hLT (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NX [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin 1]→L[ℝ] ℝ))
      (β := 1) (by norm_num) (fun a b => by simpa using norm_smul_le a b) (hfJB j) (hαJB (plI (fidx Fm) j))
    simpa [ContinuousLinearMap.lsmul_apply] using this
  have htot := JB.finsetSum hU hξU Finset.univ (fun j _ => hterm j)
  have := htot.2 m hm
  simp only [Finset.card_univ, Fintype.card_fin] at this
  refine this.trans ?_
  have hpow : 0 ≤ P.LT ^ (-(m : ℤ)) := by positivity
  have h2 : 0 ≤ Cp * Scales.mt P * Scales.ε P := by positivity
  apply le_of_eq
  push_cast
  ring

end OwnAux
end DJet
end Approx
end EinsteinSmallDiameter
