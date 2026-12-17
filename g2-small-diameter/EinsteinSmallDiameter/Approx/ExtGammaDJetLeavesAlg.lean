import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAlgAux5

/-!
# `phiExt_d_jets`, lemmas D4: the exact `O(m̃)` cancellation

The cancellation `(⋆^F_⊥u)∧J₀ = u_⊥∧χ_F` is `BulkTorsion.bt_n2` in the standard frame; it is pulled
back to the chart by the coframe map `coM`. No analysis: pure linear algebra, valid at every point.
Helpers in `ExtGammaDJetLeavesAlgAux*.lean`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- **D4a.** `vD` is the dual frame of the pulled-back coframe, on both sides.
Plan: `chartCoframe_apply` (`α_a = psiSign Fm a · cfE (psiPerm Fm a)`), `cfE` explicit; for `F0`: `cfE(v0 p) = e_p`
(`simp [cfE, v0]`, `Scales.mt P = P.LT / (2 * P.L2 * P.L3)` by `rfl`, `field_simp`); then `fin_cases Fm`, `fin_cases a b`
(`psiSign² = 1`, `psiPerm` bijective); second identity: `Prod.ext`, `EuclideanSpace` coordinates, `Fin.sum_univ_six`. -/
theorem coframe_dual (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) :
    (∀ a b : Fin 6, chartCoframe P Fm n₀ a ξ (vD P Fm ξ b) = if a = b then 1 else 0) ∧
      ∀ x : NX, ∑ c : Fin 6, chartCoframe P Fm n₀ c ξ x • vD P Fm ξ c = x := by
  exact AlgAux1.coframe_dual_aux P Fm n₀ ξ

/-- **D4b.** Dictionary between the chart forms and the standard forms: `e1s a.succ ↦ α_a`, `J0s ↦ Ĵ₀`,
`Vs (fidx F) ↦ V̂_F`, and every covector `ℓ` is `stdPull (dhS (c ↦ ℓ(vD c)))`.
Plan: `stdPull`, `coM`: `E7.coord_e`, `Existence.elemForm` evaluated (`BulkTorsion.bt_e1s_ev`); wedges commute with
`compContinuousLinearMap` (`ContinuousAlternatingMap.wedge_compContinuousLinearMap`, `bt_w11_e1s`, `bt_w12_e1s`);
`Jp` by `ExtJet.framed_pullJ0`, `Vp` by `ExtJet.framed_pull3` (cases on `F`); the covector identity from the second
half of `coframe_dual`. -/
theorem stdPull_dict (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) :
    (∀ a : Fin 6, stdPull P Fm n₀ (BulkTorsion.e1s a.succ) ξ = ExtJet.ofS (chartCoframe P Fm n₀ a ξ)) ∧
    stdPull P Fm n₀ BulkTorsion.J0s ξ = Jp P Fm n₀ ξ ∧
    (∀ F : Fam, stdPull P Fm n₀ (BulkTorsion.Vs (fidx F)) ξ = Vp P Fm n₀ F ξ) ∧
    ∀ ℓ : NX →L[ℝ] ℝ, stdPull P Fm n₀ (BulkTorsion.dhS (fun c => ℓ (vD P Fm ξ c))) ξ = ExtJet.ofS ℓ := by
  exact ⟨fun a => AlgAux2.stdPull_e1s P Fm n₀ ξ a, AlgAux3.dict_J0 P Fm n₀ ξ,
    fun F => AlgAux3.dict_V P Fm n₀ ξ F, fun ℓ => AlgAux3.dict_cov P Fm n₀ ξ ℓ⟩

/-- **D4c (the cancellation).** `mainD = mainR` at every point.
Plan: `frameCoef = baseCoef + ownCoef + Σ_{S4.erase Fm} otherCoef` (`GaugeExtX.CoefAux1f.frameCoef_decomp`; `form2` is
linear in the coefficients), so `form2 frameCoef − dTh = Rb + form2 own + Σ form2 other`; by `stdPull_dict` write
`ofS (fderiv hRegChart F') = stdPull (dhS (uF F'))`, `Vp F = stdPull (Vs (fidx F))`, `Jp = stdPull J0s`; pull back
(`wedge_compContinuousLinearMap`, `compContinuousLinearMap` additive) the standard identities `BulkTorsion.bt_rearr`
(`Σ_F (Σ_{F'≠F} a_F')∧V_F = Σ_F a_F∧χ_F`; reindex `S4` ↔ `Fin 4` with `fidx`/`famOf`), `bt_n3` (`dhS = parS + perpS`),
`bt_n2` (`starS∧J0s = perpS∧chis`); collect: the `starS` terms join `form2 own` (`Ro`) and `form2 other` (`Rf`).
No hypothesis: `uF` is defined through `fderiv`, the identity is
linear algebra in the value `fderiv … ξ`. -/
theorem mainD_eq_mainR (P : Params) (Fm : Fam) (a b : ℝ) (n₀ : E3) (ξ : NX) :
    mainD P Fm a b n₀ ξ = mainR P Fm a b n₀ ξ := by
  exact AlgAux5.mainD_eq_mainR' P Fm a b n₀ ξ

end DJet
end Approx
end EinsteinSmallDiameter
