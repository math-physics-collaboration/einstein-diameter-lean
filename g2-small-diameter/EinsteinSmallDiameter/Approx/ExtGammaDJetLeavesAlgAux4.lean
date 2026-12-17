import EinsteinSmallDiameter.Approx.BulkTorsionAlg2
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux1f
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs

/-!
# DJ-4 helpers, part 4: the standard-frame identity of `mainD_eq_mainR`, indexed by `Fam`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace AlgAux4

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

theorem famOf_fidx (F : Fam) : BulkTorsion.famOf (fidx F) = F := by cases F <;> rfl

theorem fidx_famOf (i : Fin 4) : fidx (BulkTorsion.famOf i) = i := by fin_cases i <;> rfl

theorem sum_S4 {M : Type*} [AddCommMonoid M] (g : Fam → M) :
    ∑ F ∈ Curv.CM.S4, g F = ∑ i : Fin 4, g (BulkTorsion.famOf i) := by
  simp [Curv.CM.S4, Fin.sum_univ_four, BulkTorsion.famOf, Finset.sum_insert, add_assoc]

theorem sum_fin4 {M : Type*} [AddCommMonoid M] (h : Fin 4 → M) :
    ∑ i : Fin 4, h i = ∑ F ∈ Curv.CM.S4, h (fidx F) := by
  simp [Curv.CM.S4, Fin.sum_univ_four, fidx, Finset.sum_insert, add_assoc]

theorem mem_S4 (F : Fam) : F ∈ Curv.CM.S4 := by cases F <;> simp [Curv.CM.S4]

theorem sum_erase_S4 {M : Type*} [AddCommGroup M] (g : Fam → M) (F : Fam) :
    ∑ F' ∈ Curv.CM.S4.erase F, g F' = ∑ j ∈ Finset.univ.erase (fidx F), g (BulkTorsion.famOf j) := by
  rw [Finset.sum_erase_eq_sub (mem_S4 F), Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_S4, famOf_fidx]

/-- The standard-frame core of the cancellation, indexed by `Fam`. -/
theorem std_core (u : Fam → Fin 6 → ℝ) :
    ∑ F ∈ Curv.CM.S4, BulkTorsion.w13 (∑ F' ∈ Curv.CM.S4.erase F, BulkTorsion.dhS (u F'))
        (BulkTorsion.Vs (fidx F)) =
      ∑ F ∈ Curv.CM.S4, BulkTorsion.w13 (BulkTorsion.parS (fidx F) (u F)) (BulkTorsion.chis (fidx F)) +
        ∑ F ∈ Curv.CM.S4, BulkTorsion.w22 (BulkTorsion.starS (fidx F) (u F)) BulkTorsion.J0s := by
  have h1 := BulkTorsion.bt_rearr (fun j => BulkTorsion.dhS (u (BulkTorsion.famOf j)))
  have h2 : ∀ i : Fin 4, BulkTorsion.w13 (BulkTorsion.dhS (u (BulkTorsion.famOf i))) (BulkTorsion.chis i) =
      BulkTorsion.w13 (BulkTorsion.parS i (u (BulkTorsion.famOf i))) (BulkTorsion.chis i) +
        BulkTorsion.w22 (BulkTorsion.starS i (u (BulkTorsion.famOf i))) BulkTorsion.J0s := by
    intro i
    rw [BulkTorsion.bt_n3 i, BulkTorsion.bt_w13_add_left, BulkTorsion.bt_n2]
  simp only [h2, Finset.sum_add_distrib] at h1
  have e1 : ∑ F ∈ Curv.CM.S4, BulkTorsion.w13 (∑ F' ∈ Curv.CM.S4.erase F, BulkTorsion.dhS (u F'))
      (BulkTorsion.Vs (fidx F)) = ∑ i : Fin 4, BulkTorsion.w13
        (∑ j ∈ Finset.univ.erase i, BulkTorsion.dhS (u (BulkTorsion.famOf j))) (BulkTorsion.Vs i) := by
    rw [sum_S4]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sum_erase_S4, fidx_famOf]
  rw [e1, h1, sum_S4, sum_S4]
  simp only [fidx_famOf]

end AlgAux4
end DJet
end Approx
end EinsteinSmallDiameter
