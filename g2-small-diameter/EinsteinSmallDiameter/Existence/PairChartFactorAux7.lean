import EinsteinSmallDiameter.Existence.PairChartFactorAux6
import EinsteinSmallDiameter.Existence.ThetaSmooth
import EinsteinSmallDiameter.Existence.PairChartNatural

/-!
# Pair factor, part 4: naturality of the symbol, smoothness of `Kw`, the factor identity
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

local notation "V8" => EuclideanSpace ℝ (Fin 8)

theorem pb_T_pc (F : E7 ≃L[ℝ] E7) (y : Alt 1 × Alt 0) :
    pbT F (pcCoord y) = pcCoord (pullAlt (F : E7 →L[ℝ] E7) y.1, pullAlt (F : E7 →L[ℝ] E7) y.2) := by
  ext1 m
  rw [pb_pc_pull]
  simp only [pbT, pbMat_apply]

theorem pb_T_left_inv (F : E7 ≃L[ℝ] E7) (s : V8) : pbT F.symm (pbT F s) = s := by
  obtain ⟨y, rfl⟩ := pcCoord.surjective s
  rw [pb_T_pc, pb_T_pc]
  simp [pullAlt_symm_pullAlt]

theorem pb_T_right_inv (F : E7 ≃L[ℝ] E7) (s : V8) : pbT F (pbT F.symm s) = s := by
  simpa using pb_T_left_inv F.symm s

theorem pb_symA_nat (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8))
    (hA : ∀ w, IsPositive w → ∀ j x, symA w j (pcCoord x) = pcCoord (symDH w j x))
    (F : E7 ≃L[ℝ] E7) (j : Fin 7) (s : V8) :
    symA (pullAlt (F : E7 →L[ℝ] E7) stdPhi) j (pbT F s) =
      pbT F (pbMat (pbA0M (fun l => pbFi F j l)) s) := by
  obtain ⟨y, rfl⟩ := pcCoord.surjective s
  have hpos : IsPositive (pullAlt (F : E7 →L[ℝ] E7) stdPhi) := ⟨F, rfl⟩
  rw [pb_T_pc, hA _ hpos, pcs_pullAlt F stdPhi sb_isPos j y]
  set z : Alt 1 × Alt 0 := ∑ l, E7.coord j (F.symm (E7.e l)) • symDH stdPhi l y with hz
  have hzc : pbMat (pbA0M (fun l => pbFi F j l)) (pcCoord y) = pcCoord z := by
    ext1 m
    rw [pbMat_apply, hz, map_sum]
    simp only [PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply]
    simp only [pb_bridge, ite_self, one_mul, pbA0M, pbFi, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hzc, pb_T_pc]

noncomputable def pbMatCLM : (Fin 8 → Fin 8 → ℝ) →L[ℝ] (V8 →L[ℝ] V8) :=
  LinearMap.toContinuousLinearMap
    { toFun := pbMat
      map_add' := fun M N => (pbMat_add M N).symm
      map_smul' := fun c M => (pbMat_smul c M).symm }

theorem pbMatCLM_apply (M : Fin 8 → Fin 8 → ℝ) : pbMatCLM M = pbMat M := rfl

theorem pb_kEnt_smooth (j : Fin 7) (m n : Fin 8) :
    ContDiffOn ℝ ∞ (fun w : Alt 3 => kEnt w (symGw w) j m n) {w | IsPositive w} := by
  obtain ⟨hGs, _, _⟩ := symGw_props
  by_cases hm : m.val < 7
  · by_cases hn : n.val < 7
    · simp only [kEnt, dif_pos hm, dif_pos hn]
      have h : (fun w : Alt 3 => -(1 / 2 : ℝ) * w ![E7.e ⟨m.val, hm⟩, pbgv (symGw w) j, pbgv (symGw w) ⟨n.val, hn⟩]) =
          fun w : Alt 3 => -(1 / 2 : ℝ) * ∑ p, ∑ q, symGw w j p * symGw w ⟨n.val, hn⟩ q *
            csymEval ![E7.e ⟨m.val, hm⟩, E7.e p, E7.e q] w := by
        funext w
        unfold pbgv
        rw [pb_w_expand]
        rfl
      rw [h]
      refine contDiffOn_const.mul (ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ => ?_)
      exact ((hGs j p).mul (hGs ⟨n.val, hn⟩ q)).mul (csymEval _).contDiff.contDiffOn
    · simp only [kEnt, dif_pos hm, dif_neg hn]
      exact contDiffOn_const
  · by_cases hn : n.val < 7
    · simp only [kEnt, dif_neg hm, dif_pos hn]
      exact contDiffOn_const.mul (hGs j ⟨n.val, hn⟩)
    · simp only [kEnt, dif_neg hm, dif_neg hn]
      exact contDiffOn_const

theorem pb_symK_smooth (j : Fin 7) :
    ContDiffOn ℝ ∞ (fun w : Alt 3 => pbMat (kEnt w (symGw w) j)) {w | IsPositive w} := by
  have h : ContDiffOn ℝ ∞ (fun w : Alt 3 => fun m n => kEnt w (symGw w) j m n) {w | IsPositive w} := by
    rw [contDiffOn_pi]; intro m; rw [contDiffOn_pi]; intro n; exact pb_kEnt_smooth j m n
  exact pbMatCLM.contDiff.comp_contDiffOn h

theorem pb_fac_op (ξ η : Fin 7 → ℝ) :
    (pbMat (pbK0M ξ)).comp (pbMat (pbA0M η)) + (pbMat (pbK0M η)).comp (pbMat (pbA0M ξ)) =
      (2 * ∑ l, ξ l * η l) • ContinuousLinearMap.id ℝ V8 := by
  rw [pbMat_comp, pbMat_comp, pbMat_add, pbMat_id, pbMat_smul]
  congr 1
  funext a b
  rw [← Finset.sum_add_distrib, pb_fac8]

theorem pb_symA_smooth (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8))
    (hA : ∀ w, IsPositive w → ∀ j x, symA w j (pcCoord x) = pcCoord (symDH w j x)) (j : Fin 7) :
    ContDiffOn ℝ ∞ (fun w => symA w j) {w | IsPositive w} := by
  obtain ⟨symA', symB', hA', _, hAs, _⟩ := pcs_symbols
  refine (hAs j).congr fun w hw => ?_
  ext1 s
  obtain ⟨x, rfl⟩ := pcCoord.surjective s
  rw [hA w hw, hA' w hw]

theorem pb_factor_identity (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8))
    (hA : ∀ w, IsPositive w → ∀ j x, symA w j (pcCoord x) = pcCoord (symDH w j x))
    (w : Alt 3) (hw : IsPositive w) (i j : Fin 7) :
    (pbMat (kEnt w (symGw w) i)).comp (symA w j) + (pbMat (kEnt w (symGw w) j)).comp (symA w i) =
      (2 * symGw w i j) • ContinuousLinearMap.id ℝ V8 := by
  obtain ⟨F, hF⟩ : ∃ F, frame w = F := ⟨_, rfl⟩
  have hspec : w = pullAlt (F : E7 →L[ℝ] E7) stdPhi := by rw [← hF]; exact frame_spec hw
  have hG : symGw w = pbG F := by rw [← hF, pbG_eq_symGw]
  rw [hG]
  have hAn : ∀ (j : Fin 7) (t : V8), symA w j (pbT F t) =
      pbT F (pbMat (pbA0M (fun l => pbFi F j l)) t) := by
    intro j t
    rw [hspec]
    exact pb_symA_nat symA hA F j t
  have hK : ∀ i : Fin 7, (pbMat (kEnt w (pbG F) i)).comp (pbT F) =
      (pbT F).comp (pbMat (pbK0M (fun l => pbFi F i l))) := by
    intro i
    rw [hspec]
    exact pb_KT F i
  have e1 : ∀ (i j : Fin 7) (t : V8), pbMat (kEnt w (pbG F) i) (symA w j (pbT F t)) =
      pbT F (pbMat (pbK0M (fun l => pbFi F i l)) (pbMat (pbA0M (fun l => pbFi F j l)) t)) := by
    intro i j t
    rw [hAn]
    exact congrArg (fun L => L (pbMat (pbA0M (fun l => pbFi F j l)) t)) (hK i)
  ext1 s
  have hs : s = pbT F (pbT F.symm s) := (pb_T_right_inv F s).symm
  set t := pbT F.symm s
  rw [hs]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  rw [e1, e1, ← map_add]
  have hfac := pb_fac_op (fun l => pbFi F i l) (fun l => pbFi F j l)
  have := congrArg (fun L => L t) hfac
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply] at this
  rw [this, map_smul]
  rfl

end Existence
end EinsteinSmallDiameter
