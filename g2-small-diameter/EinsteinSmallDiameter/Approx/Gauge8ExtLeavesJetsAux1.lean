import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesFrame
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoef

/-!
# Proof of `gaugeG_jets` (helper file)
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace JAAux

open Construction Construction.PrequantumCert Nil EndDefs

theorem gaugeG_jets_aux : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (a b : ℝ), |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
    ∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀ (gaugeG P Fm a b)) p‖ ≤ C * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
  obtain ⟨C1, hC1, hF⟩ := frameCoef_jets
  obtain ⟨C2, hC2, hα⟩ := chartCoframe_jets
  choose Ck hCk0 hCk using fun k : ℕ => jets_wedge_sum k
  refine ⟨∑ k ∈ Finset.range 6, Ck k * C1 * C2 ^ 2, by
    exact Finset.sum_nonneg fun k _ => by have := hCk0 k; positivity, ?_⟩
  intro P h23 hgs Fm a b ha hb n₀ k hk p hp1 hp2
  have hLT : 0 < P.LT := P.LT_pos
  have hmt : 0 < Scales.mt P := by
    unfold Scales.mt
    have := P.L2_pos; have := P.L3_pos
    positivity
  have hfun : nxFramed P n₀ (gaugeG P Fm a b) = fun ξ => ∑ i : Fin 6, ∑ j : Fin 6,
      ((1 / 2 : ℝ) * frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) •
        wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ) := by
    funext ξ
    exact nxFramed_gaugeG_expand P Fm a b n₀ ξ
  have hFs := fun i j => (hF P h23 hgs a b ha hb Fm n₀ i j).1
  have hFj := fun i j => (hF P h23 hgs a b ha hb Fm n₀ i j).2
  have hαs := fun i => (hα P h23 Fm n₀ i).1
  have hαj := fun i => (hα P h23 Fm n₀ i).2
  set U : Set NX := {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} with hU
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hpU : p ∈ U := by
    show ‖p.2‖ < 3 * P.LT / 8
    linarith
  have hcj : ∀ i j m, m ≤ 5 → ‖iteratedFDeriv ℝ m (fun ξ => (1 / 2 : ℝ) * frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) p‖
      ≤ (C1 * Scales.mt P) * P.LT ^ (-(m : ℤ)) := by
    intro i j m hm
    have hat : ContDiffAt ℝ ∞ (fun ξ => frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) p :=
      (hFs i j).contDiffAt (hUo.mem_nhds hpU)
    have hat' : ContDiffAt ℝ (m : WithTop ℕ∞) (fun ξ => frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) p :=
      hat.of_le (by exact_mod_cast le_top)
    have h1 : ‖iteratedFDeriv ℝ m ((1 / 2 : ℝ) • fun ξ => frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) p‖ ≤
        ‖(1 / 2 : ℝ)‖ * ‖iteratedFDeriv ℝ m (fun ξ => frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) p‖ := by
      rw [iteratedFDeriv_const_smul_apply hat', norm_smul]
    have h2 := hFj i j m hm p hp1 hp2
    have h3 : (fun ξ => (1 / 2 : ℝ) * frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) =
        (1 / 2 : ℝ) • fun ξ => frameCoef P Fm a b i j (psiHat P Fm n₀ ξ) := rfl
    rw [h3]
    have hpow : 0 ≤ P.LT ^ (-(m : ℤ)) := by positivity
    calc _ ≤ ‖(1 / 2 : ℝ)‖ * ‖iteratedFDeriv ℝ m (fun ξ => frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) p‖ := h1
      _ ≤ 1 * (C1 * Scales.mt P * P.LT ^ (-(m : ℤ))) := by
          gcongr
          · norm_num
      _ = _ := by ring
  have hW := hCk k (fun i j ξ => (1 / 2 : ℝ) * frameCoef P Fm a b i j (psiHat P Fm n₀ ξ))
    (fun i ξ => chartCoframe P Fm n₀ i ξ) U p C2 (C1 * Scales.mt P) P.LT hUo hpU hLT hC2
    (by positivity)
    (fun i j => ((hFs i j).const_smul (1 / 2 : ℝ))) (fun i => (hαs i).contDiffOn)
    (fun i j m hm => hcj i j m (by omega))
    (fun i m hm => hαj i m (by omega) p (by linarith) (by linarith))
  rw [hfun]
  refine hW.trans ?_
  have hk' : k ∈ Finset.range 6 := Finset.mem_range.mpr (by omega)
  have hle : Ck k * C1 * C2 ^ 2 ≤ ∑ k ∈ Finset.range 6, Ck k * C1 * C2 ^ 2 :=
    Finset.single_le_sum (f := fun k => Ck k * C1 * C2 ^ 2)
      (fun k _ => by have := hCk0 k; positivity) hk'
  have hpow : 0 ≤ P.LT ^ (-(k : ℤ)) := by positivity
  have := hCk0 k
  have hm := hmt.le
  calc Ck k * (C1 * Scales.mt P) * C2 ^ 2 * P.LT ^ (-(k : ℤ))
      = (Ck k * C1 * C2 ^ 2) * Scales.mt P * P.LT ^ (-(k : ℤ)) := by ring
    _ ≤ (∑ k ∈ Finset.range 6, Ck k * C1 * C2 ^ 2) * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
        gcongr

end JAAux
end GaugeExtX
end Approx
end EinsteinSmallDiameter
