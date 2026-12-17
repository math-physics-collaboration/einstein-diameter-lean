import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAlg
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAsmAux1

/-!
# DJ-9 helpers, part 2: `Jp_chiP_jets`
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace AsmAux2

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

open AsmAux1

theorem famOf_fidx (F : Fam) : BulkTorsion.famOf (fidx F) = F := by cases F <;> rfl

theorem fidx_famOf (i : Fin 4) : fidx (BulkTorsion.famOf i) = i := by fin_cases i <;> rfl

theorem mem_S4' (F : Fam) : F ∈ Curv.CM.S4 := by cases F <;> simp [Curv.CM.S4]

theorem chis_eq (F : Fam) :
    BulkTorsion.chis (fidx F) = ∑ F' ∈ Curv.CM.S4.erase F, BulkTorsion.Vs (fidx F') := by
  unfold BulkTorsion.chis
  refine Finset.sum_nbij' (fun i => BulkTorsion.famOf i) (fun F' => fidx F') ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
    refine ⟨fun h => hi ?_, mem_S4' _⟩
    rw [← fidx_famOf i, h]
  · intro F' hF'
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hF' ⊢
    intro h
    exact hF'.1 (by rw [← famOf_fidx F', h, famOf_fidx])
  · intro i _; exact fidx_famOf i
  · intro F' _; exact famOf_fidx F'
  · intro i _; rw [fidx_famOf]

theorem Jp_eq (P : Params) (Fm : Fam) (n₀ : E3) :
    Jp P Fm n₀ = ExtJet.Jhat (ExtJet.alphaF P Fm n₀) := by
  funext η
  unfold Jp
  rw [ExtJet.framed_pullJ0]
  rfl

theorem Vp_eq (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) :
    Vp P Fm n₀ F = match F with
      | Fam.F0 => ExtJet.Vhat (ExtJet.alphaF P Fm n₀) 0 1 2
      | Fam.F3 => ExtJet.Vhat (ExtJet.alphaF P Fm n₀) 0 3 4
      | Fam.F1 => ExtJet.Vhat (ExtJet.alphaF P Fm n₀) 2 3 5
      | Fam.F2 => ExtJet.Vhat (ExtJet.alphaF P Fm n₀) 1 4 5 := by
  funext η
  cases F
  · exact ExtJet.framed_pull3 P Fm n₀ 0 1 2 η
  · exact ExtJet.framed_pull3 P Fm n₀ 0 3 4 η
  · exact ExtJet.framed_pull3 P Fm n₀ 2 3 5 η
  · exact ExtJet.framed_pull3 P Fm n₀ 1 4 5 η

theorem chiP_eq (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) (ξ : NX) :
    chiP P Fm n₀ F ξ = ∑ F' ∈ Curv.CM.S4.erase F, Vp P Fm n₀ F' ξ := by
  unfold chiP
  rw [chis_eq]
  have hd := fun F' => (stdPull_dict P Fm n₀ ξ).2.2.1 F'
  simp only [← hd]
  ext v
  simp [stdPull, ContinuousAlternatingMap.compContinuousLinearMap_apply]

theorem card_erase_S4 (F : Fam) : ((Curv.CM.S4.erase F).card : ℝ) = 3 := by
  rw [Finset.card_erase_of_mem (mem_S4' F)]
  have : Curv.CM.S4.card = 4 := by simp [Curv.CM.S4]
  rw [this]; norm_num

theorem Jp_chiP_jets_aux : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → ∀ (Fm : Fam) (n₀ : E3),
    JetB P 3 (Jp P Fm n₀) C ∧ ∀ F : Fam, JetB P 3 (chiP P Fm n₀ F) C := by
  obtain ⟨Cα, hCα0, hα⟩ := chartCoframe_jets
  refine ⟨max (2 * Cα * Cα * 2 ^ 3 + 2 * Cα * Cα * 2 ^ 3 + 2 * Cα * Cα * 2 ^ 3)
    (3 * (3 * Cα * (2 * Cα * Cα * 2 ^ 3) * 2 ^ 3)), le_trans (by positivity) (le_max_left _ _),
    fun P h23 Fm n₀ => ?_⟩
  have hT := P.LT_pos
  have hG : ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
      _ := fun ξ h1 h2 => JV_gen 3 (tube_open P) (mem_tube_of_region P ξ h2) hT (ExtJet.alphaF P Fm n₀)
        (fun i => alphaF_JB Cα hα P h23 Fm n₀ i ξ h1 h2 3 le_rfl)
  constructor
  · rw [Jp_eq]
    exact jetB_mono P (jetB_of_JB P 3 _ _ (fun ξ h1 h2 => (hG ξ h1 h2).1)) (le_max_left _ _)
  · intro F
    have hc : ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
        ExtJet.JB 3 (tube P) ξ P.LT (3 * (3 * Cα * (2 * Cα * Cα * 2 ^ 3) * 2 ^ 3)) (chiP P Fm n₀ F) :=
      fun ξ h1 h2 => by
      have hU := tube_open P
      have hξ := mem_tube_of_region P ξ h2
      have hVp : ∀ F' ∈ Curv.CM.S4.erase F, ExtJet.JB 3 (tube P) ξ P.LT
          (3 * Cα * (2 * Cα * Cα * 2 ^ 3) * 2 ^ 3) (Vp P Fm n₀ F') := by
        intro F' _
        rw [Vp_eq]
        cases F' <;> exact (hG ξ h1 h2).2 _ _ _
      have := ExtJet.JB.finsetSum hU hξ _ hVp
      rw [card_erase_S4] at this
      have e : chiP P Fm n₀ F = fun y => ∑ F' ∈ Curv.CM.S4.erase F, Vp P Fm n₀ F' y :=
        funext (chiP_eq P Fm n₀ F)
      rw [e]; exact this
    exact jetB_mono P (jetB_of_JB P 3 _ _ hc) (le_max_right _ _)

end AsmAux2
end DJet
end Approx
end EinsteinSmallDiameter
