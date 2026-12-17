import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAlgAux1
import EinsteinSmallDiameter.Approx.BulkTorsionAlg2

/-!
# DJ-4 helpers, part 2: the dictionary `stdPull` (`stdPull_dict`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace AlgAux2

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX GaugeExtX.JFAux

theorem coM_apply (P : Params) (Fm : Fam) (n₀ : E3) (ξ v : NX) :
    coM P Fm n₀ ξ v = ∑ a : Fin 6, chartCoframe P Fm n₀ a ξ v • E7.e a.succ := by
  simp [coM]

theorem coord_coM (P : Params) (Fm : Fam) (n₀ : E3) (ξ v : NX) (a : Fin 6) :
    E7.coord a.succ (coM P Fm n₀ ξ v) = chartCoframe P Fm n₀ a ξ v := by
  rw [coM_apply, map_sum]
  simp [Fin.succ_inj]

theorem stdPull_e1s (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (a : Fin 6) :
    stdPull P Fm n₀ (BulkTorsion.e1s a.succ) ξ = ExtJet.ofS (chartCoframe P Fm n₀ a ξ) := by
  ext v
  simp only [stdPull, ContinuousAlternatingMap.compContinuousLinearMap_apply, BulkTorsion.bt_e1s_ev,
    ExtJet.ofS, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  exact coord_coM P Fm n₀ ξ (v 0) a

theorem stdPull_wedge {k l : ℕ} (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (A : Existence.Alt k)
    (B : Existence.Alt l) :
    stdPull P Fm n₀ (ContinuousAlternatingMap.wedge A B : Existence.Alt (k + l)) ξ =
      ContinuousAlternatingMap.wedge (stdPull P Fm n₀ A ξ) (stdPull P Fm n₀ B ξ) := by
  simp only [stdPull]
  rw [ContinuousAlternatingMap.wedge_compContinuousLinearMap]

theorem stdPull_add {k : ℕ} (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (A B : Existence.Alt k) :
    stdPull P Fm n₀ (A + B) ξ = stdPull P Fm n₀ A ξ + stdPull P Fm n₀ B ξ := by
  ext v; simp [stdPull]

theorem stdPull_sub {k : ℕ} (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (A B : Existence.Alt k) :
    stdPull P Fm n₀ (A - B) ξ = stdPull P Fm n₀ A ξ - stdPull P Fm n₀ B ξ := by
  ext v; simp [stdPull]

theorem stdPull_neg {k : ℕ} (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (A : Existence.Alt k) :
    stdPull P Fm n₀ (-A) ξ = -stdPull P Fm n₀ A ξ := by
  ext v; simp [stdPull]

theorem stdPull_smul {k : ℕ} (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (c : ℝ) (A : Existence.Alt k) :
    stdPull P Fm n₀ (c • A) ξ = c • stdPull P Fm n₀ A ξ := by
  ext v; simp [stdPull]

theorem stdPull_sum {k : ℕ} {ι : Type*} (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (s : Finset ι)
    (A : ι → Existence.Alt k) :
    stdPull P Fm n₀ (∑ i ∈ s, A i) ξ = ∑ i ∈ s, stdPull P Fm n₀ (A i) ξ := by
  ext v; simp [stdPull]

theorem stdPull_e2s (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (a b : Fin 6) :
    stdPull P Fm n₀ (BulkTorsion.e2s a.succ b.succ) ξ =
      ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ExtJet.ofS (chartCoframe P Fm n₀ a ξ))
        (ExtJet.ofS (chartCoframe P Fm n₀ b ξ)) := by
  rw [← BulkTorsion.bt_w11_e1s, w11, stdPull_wedge, stdPull_e1s, stdPull_e1s]

theorem stdPull_e3s (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (a b c : Fin 6) :
    stdPull P Fm n₀ (BulkTorsion.e3s a.succ b.succ c.succ) ξ =
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (ExtJet.ofS (chartCoframe P Fm n₀ a ξ))
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ExtJet.ofS (chartCoframe P Fm n₀ b ξ))
          (ExtJet.ofS (chartCoframe P Fm n₀ c ξ))) := by
  rw [← BulkTorsion.bt_w12_e1s, w12, stdPull_wedge, stdPull_e1s, ← stdPull_e2s]

end AlgAux2
end DJet
end Approx
end EinsteinSmallDiameter
