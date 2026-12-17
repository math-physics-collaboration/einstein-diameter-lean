import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux1e
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux1

/-!
# JC3: assembly of the frame coefficient from the three families of terms

`frameCoef = baseCoef + ownCoef + Σ_{F ≠ Fm} otherCoef` (`GlocP`, `(basePlane Fm).F = Fm`). `frameCoef_jets_of` proves the
statement of `frameCoef_jets` from the statements of `baseCoef_jets`, `ownCoef_jets`, `otherCoef_jets` (as hypotheses, since
`Gauge8ExtLeavesCoef.lean` imports this file; the bodies of `baseC`, `ownC`, `otherC` are those of `baseCoef`, ...).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux1f

open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM
open EinsteinSmallDiameter.Approx.BulkTorsion
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1e

/-- Same body as `GaugeExtX.otherCoef`. -/
noncomputable def otherC (P : Params) (F : Fam) (i j : Fin 6) (z : E6) : ℝ :=
  pullC (CD.psiE F) (fun v ↦ Gsigma P (toE6.symm v)) z ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z]

theorem frameCoef_decomp (P : Params) (Fm : Fam) (a b : ℝ) (i j : Fin 6) (z : E6) :
    frameCoef P Fm a b i j z = baseC P a b i j z + ownC P Fm i j z +
      ∑ F ∈ (S4 : Finset Fam).erase Fm, otherC P F i j z := by
  have hFm : Fm ∈ (S4 : Finset Fam) := by cases Fm <;> simp [S4]
  unfold frameCoef baseC GlocP
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sum_apply]
  rw [← Finset.add_sum_erase _ _ hFm]
  have e1 : (if Fm = (BulkTorsion.basePlane Fm).F then pullC (CD.psiE Fm) (fun v => Rb0 P v - Sg0S P (BulkTorsion.basePlane Fm) v) z
      else pullC (CD.psiE Fm) (fun v => Gsigma P (toE6.symm v)) z) ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z] =
      ownC P Fm i j z := by
    have hc : Fm = (BulkTorsion.basePlane Fm).F := rfl
    rw [if_pos hc]; rfl
  have e2 : ∀ F ∈ (S4 : Finset Fam).erase Fm,
      (if F = (BulkTorsion.basePlane Fm).F then pullC (CD.psiE F) (fun v => Rb0 P v - Sg0S P (BulkTorsion.basePlane Fm) v) z
        else pullC (CD.psiE F) (fun v => Gsigma P (toE6.symm v)) z) ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z] =
      otherC P F i j z := by
    intro F hF
    have hne : F ≠ Fm := (Finset.mem_erase.1 hF).1
    have hc : ¬ F = (BulkTorsion.basePlane Fm).F := hne
    rw [if_neg hc]; rfl
  rw [e1, Finset.sum_congr rfl e2]
  ring

theorem frameCoef_jets_of
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
      P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : ℝ), |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
      ∀ (Fm : Fam) (n₀ : E3) (i j : Fin 6),
      ContDiff ℝ ∞ (fun ξ ↦ baseC P a b i j (psiHat P Fm n₀ ξ)) ∧
      ∀ k ≤ 5, ∀ ξ : NX, ‖iteratedFDeriv ℝ k (fun ξ ↦ baseC P a b i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
        C * Scales.mt P * P.LT ^ (-(k : ℤ)))
    (ho : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
      P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (n₀ : E3) (i j : Fin 6),
      ContDiffOn ℝ ∞ (fun ξ ↦ ownC P Fm i j (psiHat P Fm n₀ ξ)) {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} ∧
      ∀ k ≤ 5, ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
        ‖iteratedFDeriv ℝ k (fun ξ ↦ ownC P Fm i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
          C * Scales.mt P * P.LT ^ (-(k : ℤ)))
    (hot : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
      P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm F : Fam), F ≠ Fm → ∀ (n₀ : E3) (i j : Fin 6),
      ContDiffOn ℝ ∞ (fun ξ ↦ otherC P F i j (psiHat P Fm n₀ ξ)) {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} ∧
      ∀ k ≤ 5, ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
        ‖iteratedFDeriv ℝ k (fun ξ ↦ otherC P F i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
          C * Scales.mt P * P.LT ^ (-(k : ℤ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
      P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : ℝ), |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
      ∀ (Fm : Fam) (n₀ : E3) (i j : Fin 6),
      ContDiffOn ℝ ∞ (fun ξ ↦ frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} ∧
      ∀ k ≤ 5, ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
        ‖iteratedFDeriv ℝ k (fun ξ ↦ frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
          C * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
  obtain ⟨Cb, hCb0, hb⟩ := hb
  obtain ⟨Co, hCo0, ho⟩ := ho
  obtain ⟨Ct, hCt0, hot⟩ := hot
  refine ⟨Cb + Co + 3 * Ct, by positivity, fun P h23 hgs a b ha hb' Fm n₀ i j => ?_⟩
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hU : IsOpen {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} :=
    isOpen_lt (continuous_snd.norm) continuous_const
  obtain ⟨hb1, hb2⟩ := hb P h23 hgs a b ha hb' Fm n₀ i j
  obtain ⟨ho1, ho2⟩ := ho P h23 hgs Fm n₀ i j
  have hot' := fun F (hF : F ∈ (S4 : Finset Fam).erase Fm) => hot P h23 hgs Fm F (Finset.mem_erase.1 hF).1 n₀ i j
  have heq : (fun ξ : NX => frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) =
      fun ξ => baseC P a b i j (psiHat P Fm n₀ ξ) + ownC P Fm i j (psiHat P Fm n₀ ξ) +
        ∑ F ∈ (S4 : Finset Fam).erase Fm, otherC P F i j (psiHat P Fm n₀ ξ) :=
    funext fun ξ => frameCoef_decomp P Fm a b i j _
  rw [heq]
  refine ⟨(hb1.contDiffOn.add ho1).add (ContDiffOn.sum fun F hF => (hot' F hF).1), ?_⟩
  intro k hk ξ hξ1 hξ2
  have hξU : ξ ∈ {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} := by
    show ‖ξ.2‖ < 3 * P.LT / 8
    linarith
  have cb : ContDiffAt ℝ k (fun ξ => baseC P a b i j (psiHat P Fm n₀ ξ)) ξ :=
    (hb1.contDiffAt).of_le (by exact_mod_cast le_top)
  have co : ContDiffAt ℝ k (fun ξ => ownC P Fm i j (psiHat P Fm n₀ ξ)) ξ :=
    ((ho1.contDiffAt (hU.mem_nhds hξU))).of_le (by exact_mod_cast le_top)
  have cs : ∀ F ∈ (S4 : Finset Fam).erase Fm, ContDiffAt ℝ k (fun ξ => otherC P F i j (psiHat P Fm n₀ ξ)) ξ :=
    fun F hF => (((hot' F hF).1.contDiffAt (hU.mem_nhds hξU))).of_le (by exact_mod_cast le_top)
  have hsum : ContDiffAt ℝ k (fun ξ => ∑ F ∈ (S4 : Finset Fam).erase Fm, otherC P F i j (psiHat P Fm n₀ ξ)) ξ :=
    ContDiffAt.sum cs
  have e1 := iteratedFDeriv_add_apply (cb.add co) hsum
  have e2 := iteratedFDeriv_add_apply cb co
  have e3 := iteratedFDeriv_fun_sum_apply (u := (S4 : Finset Fam).erase Fm)
    (f := fun F ξ => otherC P F i j (psiHat P Fm n₀ ξ)) cs
  show ‖iteratedFDeriv ℝ k ((fun ξ => baseC P a b i j (psiHat P Fm n₀ ξ) + ownC P Fm i j (psiHat P Fm n₀ ξ)) +
    (fun ξ => ∑ F ∈ (S4 : Finset Fam).erase Fm, otherC P F i j (psiHat P Fm n₀ ξ))) ξ‖ ≤ _
  have e2' : iteratedFDeriv ℝ k (fun ξ => baseC P a b i j (psiHat P Fm n₀ ξ) + ownC P Fm i j (psiHat P Fm n₀ ξ)) ξ =
      iteratedFDeriv ℝ k (fun ξ => baseC P a b i j (psiHat P Fm n₀ ξ)) ξ +
        iteratedFDeriv ℝ k (fun ξ => ownC P Fm i j (psiHat P Fm n₀ ξ)) ξ := e2
  rw [e1, e2', e3]
  have h1 := hb2 k hk ξ
  have h2 := ho2 k hk ξ hξ1 hξ2
  have h3 : ∀ F ∈ (S4 : Finset Fam).erase Fm,
      ‖iteratedFDeriv ℝ k (fun ξ => otherC P F i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
        Ct * Scales.mt P * P.LT ^ (-(k : ℤ)) := fun F hF => (hot' F hF).2 k hk ξ hξ1 hξ2
  have hcard : ((S4 : Finset Fam).erase Fm).card = 3 := by
    rw [Finset.card_erase_of_mem (by cases Fm <;> simp [S4])]
    have : (S4 : Finset Fam).card = 4 := by decide
    rw [this]
  have hs : ‖∑ F ∈ (S4 : Finset Fam).erase Fm, iteratedFDeriv ℝ k (fun ξ => otherC P F i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
      3 * (Ct * Scales.mt P * P.LT ^ (-(k : ℤ))) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [hcard]; simp
  have := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) hs)
  refine this.trans (le_of_eq ?_)
  ring

end CoefAux1f
end GaugeExtX
end Approx
end EinsteinSmallDiameter
