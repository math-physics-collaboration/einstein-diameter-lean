import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOtherAux3
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOtherAux4

/-!
# DJ-7 helpers, part 5: assembly of `Rf_jets` and `Pa_other_jets`

From the local formulas (`OtherAux3.local_other`, `rf_decomp`, `pa_decomp`), the scaled Faà di Bruno bound
(`OtherAux4.comp_theta_jets`) for the sharp atoms (`OtherAux2.rform_jets`, `OtherAux4.pq_jets`) and the Leibniz bounds
for the sums `Σ c_ij α_i∧α_j` (`JFAux.jets_wedge_sum_aux`) resp. `Σ q_j α_j` (`OtherAux4.jets_oneform_sum`).
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace OtherAux5

open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM Curv.CD Curv.CS
open EinsteinSmallDiameter.Approx.GaugeExtX EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2a
open EinsteinSmallDiameter.Approx.BulkTorsion

theorem plI_perm_lt (F : Fam) (j : Fin 3) : (psiPerm F (plI (fidx F) j)).val < 3 := by
  cases F <;> fin_cases j <;> simp [psiPerm, plI, fidx]

/-- **Bf, assembled.** -/
theorem Rf_jets_main : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm F : Fam), F ≠ Fm → ∀ n₀ : E3,
    JetB P 3 (Rf P Fm n₀ F) (C * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) := by
  obtain ⟨CR, hCR0, hR⟩ := OtherAux2.rform_jets
  obtain ⟨K, hK1, hKc⟩ := OtherAux4.comp_theta_jets
  obtain ⟨Ccf, hCcf0, hcf⟩ := chartCoframe_jets
  have hK0 : 0 ≤ K := by linarith
  refine ⟨72 * 64 * 60 * K ^ 5 * Ccf ^ 2 * CR, by positivity, fun P h23 hgs Fm F hF n₀ => ?_⟩
  have hLT := P.LT_pos
  have hmt := mt_pos P
  have hε0 : 0 < Scales.ε P := PotAux2a.eps_pos P h23 hgs
  have hl : 1 ≤ Real.log (1 / Scales.ε P) := PotAux2a.one_le_logeps P h23 hgs
  set Bm : ℝ := Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)) with hBm
  have hBm0 : 0 ≤ Bm := by positivity
  set U : Set NX := {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} with hU
  have hUo : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  have hα : ∀ i, ContDiffOn ℝ ∞ (fun ξ => chartCoframe P Fm n₀ i ξ) U := fun i =>
    ((hcf P h23 Fm n₀ i).1).contDiffOn
  -- local data at a point of the tube
  have local_data : ∀ ξ : NX, ‖ξ.2‖ < 3 * P.LT / 8 → ∃ mn0 : ℤ × ℤ,
      ‖baseUnit P (toE6.symm (psiE F (psiHat P Fm n₀ ξ))) - latPt mn0‖ < 3 / 4 ∧
      (∀ᶠ ξ' in nhds ξ, Rf P Fm n₀ F ξ' = ∑ i : Fin 6, ∑ j : Fin 6,
        (((1 / 2 : ℝ) * (psiSign F i * psiSign F j)) •
          Rform P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) •
          wedgeNX (chartCoframe P Fm n₀ i ξ') (chartCoframe P Fm n₀ j ξ')) := by
    intro ξ hξ
    obtain ⟨mn0, hmn0, hev⟩ := OtherAux3.local_other P h23 Fm F hF n₀ ξ hξ
    refine ⟨mn0, hmn0, ?_⟩
    filter_upwards [hev] with ξ' hξ'
    obtain ⟨-, hc, hu⟩ := hξ'
    rw [OtherAux3.rf_decomp P Fm F n₀ mn0 ξ' hc hu]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_eq_mul]
    congr 1
    ring
  -- jets of the coefficient functions, for a fixed `mn0`
  have coef : ∀ (mn0 : ℤ × ℤ) (i j : Fin 6),
      (∀ ξ : NX, ‖ξ.2‖ < 3 * P.LT / 8 →
        ContDiffAt ℝ ∞ (fun ξ' => Rform P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) ξ) ∧
      ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
        ‖baseUnit P (toE6.symm (psiE F (psiHat P Fm n₀ ξ))) - latPt mn0‖ < 3 / 4 →
        ∀ k ≤ 5, ‖iteratedFDeriv ℝ k
          (fun ξ' => Rform P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) ξ‖ ≤
          120 * K ^ 5 * (CR * Bm) * P.LT ^ (-(k : ℤ)) := fun mn0 i j =>
    hKc P h23 Fm F hF n₀ mn0 (Rform P mn0 (psiPerm F i) (psiPerm F j)) (CR * Bm) (by positivity)
      (fun X hX => hR P h23 hgs mn0 _ _ X hX)
  have hsum_smooth : ∀ (mn0 : ℤ × ℤ), ∀ ξ : NX, ‖ξ.2‖ < 3 * P.LT / 8 →
      ContDiffAt ℝ ∞ (fun ξ' => ∑ i : Fin 6, ∑ j : Fin 6,
        (((1 / 2 : ℝ) * (psiSign F i * psiSign F j)) •
          Rform P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) •
          wedgeNX (chartCoframe P Fm n₀ i ξ') (chartCoframe P Fm n₀ j ξ')) ξ := by
    intro mn0 ξ hξ
    have hξU : ξ ∈ U := hξ
    have hterm : ∀ i j : Fin 6, ContDiffOn ℝ ∞ (fun η => JFAux.wedgeB (chartCoframe P Fm n₀ i η)
        (chartCoframe P Fm n₀ j η)) U := fun i j => JFAux.contDiffOn_bil JFAux.wedgeB (hα i) (hα j)
    have hc : ∀ i j : Fin 6, ContDiffOn ℝ ∞ (fun ξ' =>
        ((1 / 2 : ℝ) * (psiSign F i * psiSign F j)) •
          Rform P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) U := fun i j ξ' hξ' =>
      (((coef mn0 i j).1 ξ' hξ').const_smul _).contDiffWithinAt
    have h2 : ∀ i j : Fin 6, ContDiffOn ℝ ∞ (fun ξ' =>
        (((1 / 2 : ℝ) * (psiSign F i * psiSign F j)) •
          Rform P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) •
          wedgeNX (chartCoframe P Fm n₀ i ξ') (chartCoframe P Fm n₀ j ξ')) U := by
      intro i j
      have := JFAux.contDiffOn_bil
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ))
        (hc i j) (hterm i j)
      simpa [JFAux.wedgeB_apply] using this
    have h3 : ContDiffOn ℝ ∞ (fun ξ' => ∑ i : Fin 6, ∑ j : Fin 6,
        (((1 / 2 : ℝ) * (psiSign F i * psiSign F j)) •
          Rform P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) •
          wedgeNX (chartCoframe P Fm n₀ i ξ') (chartCoframe P Fm n₀ j ξ')) U :=
      ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => h2 i j
    exact h3.contDiffAt (hUo.mem_nhds hξU)
  refine ⟨?_, ?_⟩
  · intro ξ hξ
    obtain ⟨mn0, -, hev⟩ := local_data ξ hξ
    exact ((hsum_smooth mn0 ξ hξ).congr_of_eventuallyEq hev).contDiffWithinAt
  · intro m hm ξ hξ1 hξ2
    have hξ2' : ‖ξ.2‖ < 3 * P.LT / 8 := by linarith
    obtain ⟨mn0, hmn0, hev⟩ := local_data ξ hξ2'
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev m).self_of_nhds]
    -- coefficient bounds
    have hcb : ∀ i j : Fin 6, ∀ m' ≤ m, ‖iteratedFDeriv ℝ m' (fun ξ' =>
        ((1 / 2 : ℝ) * (psiSign F i * psiSign F j)) •
          Rform P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) ξ‖ ≤
        (60 * K ^ 5 * (CR * Bm)) * P.LT ^ (-(m' : ℤ)) := by
      intro i j m' hm'
      have hk' : ContDiffAt ℝ (m' : WithTop ℕ∞) (fun ξ' =>
          Rform P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) ξ :=
        ((coef mn0 i j).1 ξ hξ2').of_le (by exact_mod_cast le_top)
      rw [iteratedFDeriv_const_smul_apply' hk', norm_smul, Real.norm_eq_abs]
      have ha : |(1 / 2 : ℝ) * (psiSign F i * psiSign F j)| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_psiSign, abs_psiSign]; norm_num
      have h1 := (coef mn0 i j).2 ξ hξ1 hξ2 hmn0 m' (by omega)
      have hz : 0 ≤ P.LT ^ (-(m' : ℤ)) := zpow_nonneg hLT.le _
      calc _ ≤ (1 / 2 : ℝ) * (120 * K ^ 5 * (CR * Bm) * P.LT ^ (-(m' : ℤ))) :=
            mul_le_mul ha h1 (norm_nonneg _) (by norm_num)
        _ = _ := by ring
    have hαb : ∀ i : Fin 6, ∀ m' ≤ m, ‖iteratedFDeriv ℝ m' (fun ξ' => chartCoframe P Fm n₀ i ξ') ξ‖ ≤
        Ccf * P.LT ^ (-(m' : ℤ)) := fun i m' hm' =>
      (hcf P h23 Fm n₀ i).2 m' (by omega) ξ (by linarith) (by linarith)
    have hcU : ∀ i j : Fin 6, ContDiffOn ℝ ∞ (fun ξ' =>
        ((1 / 2 : ℝ) * (psiSign F i * psiSign F j)) •
          Rform P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) U := fun i j ξ' hξ' =>
      (((coef mn0 i j).1 ξ' hξ').const_smul _).contDiffWithinAt
    have key := JFAux.jets_wedge_sum_aux m
      (fun i j ξ' => ((1 / 2 : ℝ) * (psiSign F i * psiSign F j)) •
          Rform P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ'))
      (fun i ξ' => chartCoframe P Fm n₀ i ξ') U ξ Ccf (60 * K ^ 5 * (CR * Bm)) P.LT hUo hξ2' hLT hCcf0
      (by positivity) hcU hα hcb hαb
    refine key.trans ?_
    have hz : 0 ≤ P.LT ^ (-(m : ℤ)) := zpow_nonneg hLT.le _
    have h4 : (4 : ℝ) ^ m ≤ 64 := by
      calc (4 : ℝ) ^ m ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) hm
        _ = 64 := by norm_num
    have hB0 : 0 ≤ 60 * K ^ 5 * (CR * Bm) := by positivity
    calc 72 * 4 ^ m * (60 * K ^ 5 * (CR * Bm)) * Ccf ^ 2 * P.LT ^ (-(m : ℤ))
        ≤ 72 * 64 * (60 * K ^ 5 * (CR * Bm)) * Ccf ^ 2 * P.LT ^ (-(m : ℤ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) hB0)
            (by positivity)) hz
      _ = 72 * 64 * 60 * K ^ 5 * Ccf ^ 2 * CR * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P) *
            P.LT ^ (-(m : ℤ)) := by rw [hBm]; ring

/-- **Bpf, assembled.** -/
theorem Pa_other_jets_main : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm F : Fam), F ≠ Fm → ∀ n₀ : E3,
    JetB P 3 (Pa P Fm n₀ F) (C * Scales.mt P * Scales.ε P) := by
  obtain ⟨CP, hCP0, hP⟩ := OtherAux4.pq_jets
  obtain ⟨K, hK1, hKc⟩ := OtherAux4.comp_theta_jets
  obtain ⟨Ccf, hCcf0, hcf⟩ := chartCoframe_jets
  have hK0 : 0 ≤ K := by linarith
  refine ⟨3 * 8 * 120 * K ^ 5 * CP * Ccf, by positivity, fun P h23 hgs Fm F hF n₀ => ?_⟩
  have hLT := P.LT_pos
  have hmt := mt_pos P
  have hε0 : 0 < Scales.ε P := PotAux2a.eps_pos P h23 hgs
  set Bm : ℝ := Scales.mt P * Scales.ε P with hBm
  have hBm0 : 0 ≤ Bm := by positivity
  set U : Set NX := {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} with hU
  have hUo : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  have hα : ∀ i, ContDiffOn ℝ ∞ (fun ξ => chartCoframe P Fm n₀ i ξ) U := fun i =>
    ((hcf P h23 Fm n₀ i).1).contDiffOn
  set e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := NX) (F := ℝ) (0 : Fin 1) with he
  have local_data : ∀ ξ : NX, ‖ξ.2‖ < 3 * P.LT / 8 → ∃ mn0 : ℤ × ℤ,
      ‖baseUnit P (toE6.symm (psiE F (psiHat P Fm n₀ ξ))) - latPt mn0‖ < 3 / 4 ∧
      (∀ᶠ ξ' in nhds ξ, Pa P Fm n₀ F ξ' = e (∑ j : Fin 3,
        (psiSign F (plI (fidx F) j) • OtherAux4.pq P (psiPerm F (plI (fidx F) j)) (thetaHat P Fm F mn0 n₀ ξ')) •
          chartCoframe P Fm n₀ (plI (fidx F) j) ξ')) := by
    intro ξ hξ
    obtain ⟨mn0, hmn0, hev⟩ := OtherAux3.local_other P h23 Fm F hF n₀ ξ hξ
    refine ⟨mn0, hmn0, ?_⟩
    filter_upwards [hev] with ξ' hξ'
    obtain ⟨h2, -, hu⟩ := hξ'
    rw [OtherAux3.pa_decomp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdist := thetaHat_charge_dist P Fm F hF mn0 n₀ ξ' h2
    have hnc : (1 / P.LT) • thetaHat P Fm F mn0 n₀ ξ' ∉ Assembly.Potentials.charges :=
      notCharge_of_pos P _ (fun j => lt_of_lt_of_le (by positivity) (hdist j))
    rw [hu, OtherAux4.dsig_par P mn0 _ hnc _ (plI_perm_lt F j), map_smul, smul_eq_mul]
    rfl
  have coef : ∀ (mn0 : ℤ × ℤ) (j : Fin 3),
      (∀ ξ : NX, ‖ξ.2‖ < 3 * P.LT / 8 →
        ContDiffAt ℝ ∞ (fun ξ' => OtherAux4.pq P (psiPerm F (plI (fidx F) j)) (thetaHat P Fm F mn0 n₀ ξ')) ξ) ∧
      ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
        ‖baseUnit P (toE6.symm (psiE F (psiHat P Fm n₀ ξ))) - latPt mn0‖ < 3 / 4 →
        ∀ k ≤ 5, ‖iteratedFDeriv ℝ k
          (fun ξ' => OtherAux4.pq P (psiPerm F (plI (fidx F) j)) (thetaHat P Fm F mn0 n₀ ξ')) ξ‖ ≤
          120 * K ^ 5 * (CP * Bm) * P.LT ^ (-(k : ℤ)) := fun mn0 j =>
    hKc P h23 Fm F hF n₀ mn0 (OtherAux4.pq P (psiPerm F (plI (fidx F) j))) (CP * Bm) (by positivity)
      (fun X hX => hP P h23 hgs _ (plI_perm_lt F j) X hX)
  have hq_smooth : ∀ (mn0 : ℤ × ℤ) (j : Fin 3), ContDiffOn ℝ ∞ (fun ξ' =>
      psiSign F (plI (fidx F) j) • OtherAux4.pq P (psiPerm F (plI (fidx F) j)) (thetaHat P Fm F mn0 n₀ ξ')) U :=
    fun mn0 j ξ' hξ' => (((coef mn0 j).1 ξ' hξ').const_smul _).contDiffWithinAt
  have hsum_smooth : ∀ (mn0 : ℤ × ℤ), ContDiffOn ℝ ∞ (fun ξ' => ∑ j : Fin 3,
      (psiSign F (plI (fidx F) j) • OtherAux4.pq P (psiPerm F (plI (fidx F) j)) (thetaHat P Fm F mn0 n₀ ξ')) •
        chartCoframe P Fm n₀ (plI (fidx F) j) ξ') U := by
    intro mn0
    refine ContDiffOn.sum fun j _ => ?_
    exact JFAux.contDiffOn_bil
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NX →L[ℝ] ℝ) →L[ℝ] (NX →L[ℝ] ℝ))
      (hq_smooth mn0 j) (hα _)
  refine ⟨?_, ?_⟩
  · intro ξ hξ
    obtain ⟨mn0, -, hev⟩ := local_data ξ hξ
    have h1 : ContDiffAt ℝ ∞ (fun ξ' => e (∑ j : Fin 3,
        (psiSign F (plI (fidx F) j) • OtherAux4.pq P (psiPerm F (plI (fidx F) j)) (thetaHat P Fm F mn0 n₀ ξ')) •
          chartCoframe P Fm n₀ (plI (fidx F) j) ξ')) ξ :=
      e.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffAt.comp ξ
        ((hsum_smooth mn0).contDiffAt (hUo.mem_nhds hξ))
    exact (h1.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro m hm ξ hξ1 hξ2
    have hξ2' : ‖ξ.2‖ < 3 * P.LT / 8 := by linarith
    obtain ⟨mn0, hmn0, hev⟩ := local_data ξ hξ2'
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev m).self_of_nhds]
    have hcomp : (fun ξ' => e (∑ j : Fin 3,
        (psiSign F (plI (fidx F) j) • OtherAux4.pq P (psiPerm F (plI (fidx F) j)) (thetaHat P Fm F mn0 n₀ ξ')) •
          chartCoframe P Fm n₀ (plI (fidx F) j) ξ')) = e ∘ (fun ξ' => ∑ j : Fin 3,
        (psiSign F (plI (fidx F) j) • OtherAux4.pq P (psiPerm F (plI (fidx F) j)) (thetaHat P Fm F mn0 n₀ ξ')) •
          chartCoframe P Fm n₀ (plI (fidx F) j) ξ') := rfl
    rw [hcomp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
    have hqb : ∀ j : Fin 3, ∀ m' ≤ m, ‖iteratedFDeriv ℝ m' (fun ξ' =>
        psiSign F (plI (fidx F) j) • OtherAux4.pq P (psiPerm F (plI (fidx F) j)) (thetaHat P Fm F mn0 n₀ ξ')) ξ‖ ≤
        (120 * K ^ 5 * (CP * Bm)) * P.LT ^ (-(m' : ℤ)) := by
      intro j m' hm'
      have hk' : ContDiffAt ℝ (m' : WithTop ℕ∞) (fun ξ' =>
          OtherAux4.pq P (psiPerm F (plI (fidx F) j)) (thetaHat P Fm F mn0 n₀ ξ')) ξ :=
        ((coef mn0 j).1 ξ hξ2').of_le (by exact_mod_cast le_top)
      rw [iteratedFDeriv_const_smul_apply' hk', norm_smul, Real.norm_eq_abs, abs_psiSign, one_mul]
      exact (coef mn0 j).2 ξ hξ1 hξ2 hmn0 m' (by omega)
    have hαb : ∀ j : Fin 3, ∀ m' ≤ m, ‖iteratedFDeriv ℝ m'
        (fun ξ' => chartCoframe P Fm n₀ (plI (fidx F) j) ξ') ξ‖ ≤ Ccf * P.LT ^ (-(m' : ℤ)) := fun j m' hm' =>
      (hcf P h23 Fm n₀ _).2 m' (by omega) ξ (by linarith) (by linarith)
    have key := OtherAux4.jets_oneform_sum m
      (fun j ξ' => psiSign F (plI (fidx F) j) • OtherAux4.pq P (psiPerm F (plI (fidx F) j)) (thetaHat P Fm F mn0 n₀ ξ'))
      (fun j ξ' => chartCoframe P Fm n₀ (plI (fidx F) j) ξ') U ξ Ccf (120 * K ^ 5 * (CP * Bm)) P.LT hUo hξ2' hLT
      hCcf0 (by positivity) (fun j => hq_smooth mn0 j) (fun j => hα _) hqb hαb
    refine key.trans ?_
    have hz : 0 ≤ P.LT ^ (-(m : ℤ)) := zpow_nonneg hLT.le _
    have h2 : (2 : ℝ) ^ m ≤ 8 := by
      calc (2 : ℝ) ^ m ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hm
        _ = 8 := by norm_num
    have hB0 : 0 ≤ 120 * K ^ 5 * (CP * Bm) := by positivity
    calc 3 * (120 * K ^ 5 * (CP * Bm) * Ccf * 2 ^ m) * P.LT ^ (-(m : ℤ))
        ≤ 3 * (120 * K ^ 5 * (CP * Bm) * Ccf * 8) * P.LT ^ (-(m : ℤ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)) hz
      _ = 3 * 8 * 120 * K ^ 5 * CP * Ccf * Scales.mt P * Scales.ε P * P.LT ^ (-(m : ℤ)) := by
          rw [hBm]; ring

end OtherAux5
end DJet
end Approx
end EinsteinSmallDiameter
