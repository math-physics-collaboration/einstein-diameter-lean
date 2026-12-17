import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAlgAux2

/-!
# DJ-4 helpers, part 3: `stdPull_dict`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace AlgAux3

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX GaugeExtX.JFAux AlgAux1 AlgAux2

theorem dict_J0 (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) :
    stdPull P Fm n₀ BulkTorsion.J0s ξ = Jp P Fm n₀ ξ := by
  unfold Jp
  rw [ExtJet.framed_pullJ0]
  have h1 := stdPull_e2s P Fm n₀ ξ 0 5
  have h2 := stdPull_e2s P Fm n₀ ξ 1 3
  have h3 := stdPull_e2s P Fm n₀ ξ 2 4
  unfold BulkTorsion.J0s
  rw [stdPull_add, stdPull_sub, stdPull_neg]
  exact congrArg₂ _ (congrArg₂ _ (congrArg Neg.neg h1) (congrArg id h2)) h3

theorem dict_V (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (F : Fam) :
    stdPull P Fm n₀ (BulkTorsion.Vs (fidx F)) ξ = Vp P Fm n₀ F ξ := by
  cases F
  · exact (stdPull_e3s P Fm n₀ ξ 0 1 2).trans (ExtJet.framed_pull3 P Fm n₀ 0 1 2 ξ).symm
  · exact (stdPull_e3s P Fm n₀ ξ 0 3 4).trans (ExtJet.framed_pull3 P Fm n₀ 0 3 4 ξ).symm
  · exact (stdPull_e3s P Fm n₀ ξ 2 3 5).trans (ExtJet.framed_pull3 P Fm n₀ 2 3 5 ξ).symm
  · exact (stdPull_e3s P Fm n₀ ξ 1 4 5).trans (ExtJet.framed_pull3 P Fm n₀ 1 4 5 ξ).symm

theorem dict_cov (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (ℓ : NX →L[ℝ] ℝ) :
    stdPull P Fm n₀ (BulkTorsion.dhS (fun c => ℓ (vD P Fm ξ c))) ξ = ExtJet.ofS ℓ := by
  unfold BulkTorsion.dhS
  rw [stdPull_sum]
  simp only [stdPull_smul, stdPull_e1s]
  ext v
  have h := (coframe_dual_aux P Fm n₀ ξ).2 (v 0)
  have h2 : ℓ (v 0) = ∑ c : Fin 6, chartCoframe P Fm n₀ c ξ (v 0) * ℓ (vD P Fm ξ c) := by
    conv_lhs => rw [← h]
    rw [map_sum]
    simp
  simp [h2, mul_comm]

end AlgAux3
end DJet
end Approx
end EinsteinSmallDiameter
