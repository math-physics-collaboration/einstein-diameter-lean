import EinsteinSmallDiameter.Existence.SolvInstStepsSplitReg
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN2
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN3
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bW
import EinsteinSmallDiameter.Existence.SolvInstBackOpJ

/-!
# `exists_codiffK`, helpers 1: degree-generic pointwise algebra

`topRatio_wedge_gen`: `topRatio_w(α ∧ β) = ⟨α, ⋆_w β⟩_w` for `α ∈ Λᵃ`, `β ∈ Λᵇ`, `a + b = 7`, with the
degree change `a + b = 7` carried by `castDeg` (never by `▸`).  `starφ_starφ_gen`: `⋆⋆ = 1` on `ℝ⁷`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpRWK

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

theorem even_mul_of_add_seven {a b : ℕ} (h : a + b = 7) : (-1 : ℝ) ^ (a * b) = 1 := by
  rcases Nat.even_or_odd a with ha | ha
  · exact (ha.mul_right b).neg_one_pow
  · have hb : Even b := by
      rcases Nat.even_or_odd b with hb | hb
      · exact hb
      · exfalso
        obtain ⟨m, hm⟩ := ha; obtain ⟨n, hn⟩ := hb; omega
    exact (hb.mul_left a).neg_one_pow

/-- `⋆⋆ = 1` for `⋆_w` on `ℝ⁷`. -/
theorem starφ_starφ_gen (w : Alt 3) {a b : ℕ} (h1 : a + b = Module.finrank ℝ E7)
    (h2 : b + a = Module.finrank ℝ E7) (β : Alt a) :
    starφ w h2 (starφ w h1 β) = β := by
  have hk : a + b = 7 := h1.trans G2.finrank_E7.out
  unfold starφ
  rw [pullAlt_symm_pullAlt, G2.o7.formHodgeStar_formHodgeStar h1 h2, even_mul_of_add_seven hk,
    one_smul, pullAlt_pullAlt_symm]

theorem vol_cast_gen {a b : ℕ} (hab : a + b = 7) (q : 7 = a + b) :
    G2.o7.volumeForm (((fun i : Fin (a + b) => E7.e (Fin.cast hab i)) ∘ finCongr q)) = -1 := by
  have h2 : ((fun i : Fin (a + b) => E7.e (Fin.cast hab i)) ∘ finCongr q) =
      ![E7.e 0, E7.e 1, E7.e 2, E7.e 3, E7.e 4, E7.e 5, E7.e 6] := by
    funext i; fin_cases i <;> rfl
  rw [h2]; exact G2.vol_o7_e

/-- `topRatio_w(α ∧ β) = ⟨α, ⋆_w β⟩_w` in degrees `a + b = 7` (generic version of
`SolvJetAux.topRatio_wedge_eq_inner3φ`). -/
theorem topRatio_wedge_gen (w : Alt 3) {a b : ℕ} (hab : a + b = 7) (α : Alt a) (β : Alt b) :
    topRatio w (SolvOpsAux.castDeg hab (ContinuousAlternatingMap.wedge α β)) =
      innerKφ w α (starφ w (show b + a = Module.finrank ℝ E7 by rw [G2.finrank_E7.out]; omega) β) := by
  have hvol : volφ w (fun i => (frame w).symm (E7.e i)) = -1 := CoreVectorVAux2.vol_aux (frame w)
  unfold topRatio
  rw [hvol, SolvOpsAux.castDeg_apply]
  unfold innerKφ starφ
  generalize frame w = A
  rw [pullAlt_symm_pullAlt, L2FormsAux.altInnerK_eq]
  set B : E7 →L[ℝ] E7 := ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) with hB
  set α' := pullAlt B α with hα'
  set β' := pullAlt B β with hβ'
  have hba : b + a = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]; omega
  have hab' : a + b = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]; omega
  set γ' := G2.o7.formHodgeStar hba β' with hγ'
  have hβ : β' = G2.o7.formHodgeStar hab' γ' := by
    rw [hγ', G2.o7.formHodgeStar_formHodgeStar hba hab', even_mul_of_add_seven (by omega : b + a = 7),
      one_smul]
  have hpb : pullAlt B (ContinuousAlternatingMap.wedge α β) = ContinuousAlternatingMap.wedge α' β' :=
    (ContinuousAlternatingMap.wedge_compContinuousLinearMap B α β).symm
  have h1 : (ContinuousAlternatingMap.wedge α β : Alt (a + b))
      ((fun i : Fin 7 => A.symm (E7.e i)) ∘ Fin.cast hab) =
      (pullAlt B (ContinuousAlternatingMap.wedge α β)) (fun i : Fin (a + b) => E7.e (Fin.cast hab i)) := rfl
  rw [h1, hpb, hβ]
  rw [G2.o7.wedge_formHodgeStar_apply]
  have q : 7 = a + b := hab.symm
  have h4 := vol_cast_gen hab q
  have h5 : ((fun i : Fin (a + b) => E7.e (Fin.cast hab i)) ∘
      finCongr ((hab'.trans (Fact.out : Module.finrank ℝ E7 = 7)).symm)) =
      ((fun i : Fin (a + b) => E7.e (Fin.cast hab i)) ∘ finCongr q) := rfl
  rw [h5, h4]
  ring

end GrpRWK
end Existence
end EinsteinSmallDiameter
