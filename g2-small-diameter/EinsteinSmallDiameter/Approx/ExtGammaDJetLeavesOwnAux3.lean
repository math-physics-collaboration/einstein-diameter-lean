import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOwnAux2

/-!
# DJ-6 helpers, part 3: `Ro` as `Σ c_ij α_i∧α_j` with `c_ij = ½ s_i s_j ρ(πi,πj)(X)`, and the jets (lemma Bo)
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

/-- A function of `X` in the class `JetOK` is, as a function of `ξ = (u, X)`, smooth on the tube with the same jets. -/
theorem snd_jet {L B : ℝ} (hL : 0 < L) {f : E3a → ℝ} (hf : JetOK L B f) :
    ContDiffOn ℝ ∞ (fun ξ : NX => f ξ.2) {ξ : NX | ‖ξ.2‖ < 3 * L / 8} ∧
    ∀ k ≤ 5, ∀ ξ : NX, ‖ξ.2‖ ≤ 9 * L / 32 → ‖iteratedFDeriv ℝ k (fun ξ : NX => f ξ.2) ξ‖ ≤ B * L ^ (-(k : ℤ)) := by
  have heq : (fun ξ : NX => f ξ.2) = f ∘ (ContinuousLinearMap.snd ℝ E3a E3a) := rfl
  rw [heq]
  refine ⟨hf.1.comp (ContinuousLinearMap.snd ℝ E3a E3a).contDiff.contDiffOn (fun ξ hξ => ?_), ?_⟩
  · simpa using hξ
  · intro k hk ξ hξ2
    have hmem : (ContinuousLinearMap.snd ℝ E3a E3a) ξ ∈ Metric.ball (0 : E3a) (3 * L / 8) :=
      mem_ball_of_le hL hξ2
    refine (BulkTorsion.cfb_iter_comp_right _ _ Metric.isOpen_ball hf.1 _ ξ hmem k).trans ?_
    have h1 := hf.2 k hk ξ.2 hξ2
    have h2 : ‖ContinuousLinearMap.snd ℝ E3a E3a‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) norm_snd_le_one
    have hB : 0 ≤ B * L ^ (-(k : ℤ)) := (norm_nonneg _).trans h1
    calc _ ≤ (B * L ^ (-(k : ℤ))) * 1 := mul_le_mul h1 h2 (by positivity) hB
      _ = _ := mul_one _

/-- The coefficient of `Ro` in the coframe `α_i∧α_j`. -/
noncomputable def cRo (P : Params) (Fm : Fam) (i j : Fin 6) (X : E3a) : ℝ :=
  (1 / 2 : ℝ) * (psiSign Fm i * psiSign Fm j * rho P (psiPerm Fm i) (psiPerm Fm j) X)

theorem Ro_eq (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (n₀ : E3) (ξ : NX) (hξ : ‖ξ.2‖ < 3 * P.LT / 8) :
    Ro P Fm n₀ ξ = ∑ i : Fin 6, ∑ j : Fin 6,
      cRo P Fm i j ξ.2 • wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ) := by
  unfold Ro
  rw [stdPull_starS]
  have hu : uF P Fm n₀ Fm ξ = fun c => psiSign Fm c * Phid P (psiPerm Fm c) ξ.2 := by
    funext c; exact uF_own P h23 Fm n₀ ξ hξ c
  rw [hu]
  unfold form2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  beta_reduce
  have hsc := starSc_perm Fm (fun p => Phid P p ξ.2) i j
  beta_reduce at hsc
  rw [← add_smul, hsc, show ownCoef P Fm i j (psiHat P Fm n₀ ξ) = ownC P Fm i j (psiHat P Fm n₀ ξ) from rfl,
    ownC_eq]
  unfold cRo rho
  congr 1
  ring

theorem Ro_jets_core : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (n₀ : E3),
    JetB P 3 (Ro P Fm n₀) (C * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) := by
  obtain ⟨Cρ, hCρ0, hρ⟩ := rho_jet
  obtain ⟨Cα, hCα0, hα⟩ := chartCoframe_jets
  choose Ck hCk0 hCk using fun k : ℕ => jets_wedge_sum k
  have hS : 0 ≤ ∑ k ∈ Finset.range 4, Ck k := Finset.sum_nonneg fun k _ => hCk0 k
  refine ⟨(∑ k ∈ Finset.range 4, Ck k) * Cρ * Cα ^ 2, by positivity, ?_⟩
  intro P h23 hgs Fm n₀
  have hLT := P.LT_pos
  have hmt := mt_pos P
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hLg := PotAux2a.one_le_logeps P h23 hgs
  set B : ℝ := Cρ * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P) with hB
  have hB0 : 0 ≤ B := by positivity
  set U : Set NX := {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  have hc : ∀ i j, JetOK P.LT B (cRo P Fm i j) := fun i j => by
    have h1 := (hρ P h23 hgs (psiPerm Fm i) (psiPerm Fm j)).const_mul ((1 / 2 : ℝ) * (psiSign Fm i * psiSign Fm j)) hLT
    have habs : |(1 / 2 : ℝ) * (psiSign Fm i * psiSign Fm j)| = 1 / 2 := by
      rw [abs_mul, abs_mul, abs_psiSign, abs_psiSign]; norm_num
    rw [habs] at h1
    refine JetOK.mono hLT (JetOK.congr hLT (fun X _ => ?_) h1) ?_
    · unfold cRo; ring
    · rw [hB]
      have : 0 ≤ Cρ * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P) := by positivity
      linarith
  have hsnd := fun i j => snd_jet hLT (hc i j)
  have hαs : ∀ i, ContDiffOn ℝ ∞ (fun η => chartCoframe P Fm n₀ i η) U := fun i => (hα P h23 Fm n₀ i).1.contDiffOn
  have hsum : ContDiffOn ℝ ∞ (fun η : NX => ∑ i : Fin 6, ∑ j : Fin 6,
      cRo P Fm i j η.2 • wedgeNX (chartCoframe P Fm n₀ i η) (chartCoframe P Fm n₀ j η)) U :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hsnd i j).1.smul (JFAux.contDiffOn_bil JFAux.wedgeB (hαs i) (hαs j))
  have hRo : ∀ η ∈ U, Ro P Fm n₀ η = ∑ i : Fin 6, ∑ j : Fin 6,
      cRo P Fm i j η.2 • wedgeNX (chartCoframe P Fm n₀ i η) (chartCoframe P Fm n₀ j η) :=
    fun η hη => Ro_eq P h23 Fm n₀ η hη
  refine ⟨hsum.congr hRo, ?_⟩
  intro m hm ξ hξ1 hξ2
  have hξU : ξ ∈ U := by simp only [hUdef, Set.mem_setOf_eq]; linarith
  have hev : Ro P Fm n₀ =ᶠ[nhds ξ] (fun η : NX => ∑ i : Fin 6, ∑ j : Fin 6,
      cRo P Fm i j η.2 • wedgeNX (chartCoframe P Fm n₀ i η) (chartCoframe P Fm n₀ j η)) := by
    filter_upwards [hU.mem_nhds hξU] with η hη using hRo η hη
  rw [(hev.iteratedFDeriv ℝ m).self_of_nhds]
  have hW := hCk m (fun i j η => cRo P Fm i j η.2) (fun i η => chartCoframe P Fm n₀ i η) U ξ Cα B P.LT hU hξU hLT
    hCα0 hB0 (fun i j => (hsnd i j).1) hαs
    (fun i j m' hm' => (hsnd i j).2 m' (by omega) ξ hξ2)
    (fun i m' hm' => (hα P h23 Fm n₀ i).2 m' (by omega) ξ (by linarith) (by linarith))
  refine hW.trans ?_
  have hk' : m ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
  have hle : Ck m ≤ ∑ k ∈ Finset.range 4, Ck k :=
    Finset.single_le_sum (f := fun k => Ck k) (fun k _ => hCk0 k) hk'
  have hpow : 0 ≤ P.LT ^ (-(m : ℤ)) := by positivity
  have h1 : 0 ≤ Cρ * Cα ^ 2 := by positivity
  have h2 : 0 ≤ Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P) := by positivity
  calc Ck m * B * Cα ^ 2 * P.LT ^ (-(m : ℤ))
      = (Ck m * Cρ * Cα ^ 2) * (Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) * P.LT ^ (-(m : ℤ)) := by
        rw [hB]; ring
    _ ≤ ((∑ k ∈ Finset.range 4, Ck k) * Cρ * Cα ^ 2) * (Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) *
          P.LT ^ (-(m : ℤ)) := by gcongr
    _ = _ := by ring

end OwnAux
end DJet
end Approx
end EinsteinSmallDiameter
