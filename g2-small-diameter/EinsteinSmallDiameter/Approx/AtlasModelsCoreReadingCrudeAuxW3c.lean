import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW3b
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux2

/-!
# AtlasModelsCoreReadingCrudeAuxW3c: the map `π′` of `crC_factor` and its jets
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeW3

open Construction Existence Nil Models Construction.AHEndModel CoreReadingA2 AtlasCpt15

/-- `u ↦ coRA_emb (tProj u)` as a continuous linear map. -/
noncomputable def embT : E7 →L[ℝ] E7 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ E7.ofFun ![0, E7.coord 1 u, E7.coord 2 u, E7.coord 3 u, 0, 0, 0]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [E7.coord_add]
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp }

/-- `E4 → E7`: `(v⁰, v¹, v², v³) ↦ (v⁰, 0, 0, 0, v¹, v², v³)`. -/
noncomputable def embW : E4 →L[ℝ] E7 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ E7.ofFun ![v.ofLp 0, 0, 0, 0, v.ofLp 1, v.ofLp 2, v.ofLp 3]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp <;> rfl
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp [prc_E4_smul] }

theorem embT_eq (u : E7) : embT u = coRA_emb (tProj u) := by
  ext i; fin_cases i <;> simp [embT, coRA_emb, coRA_tProj_apply]

theorem tProj_embT (u : E7) : tProj (embT u) = tProj u := by
  ext i; fin_cases i <;> simp [embT, coRA_tProj_apply]

theorem wProj_embT (u : E7) : wProj (embT u) = 0 := by
  refine e4_ext fun j => ?_
  fin_cases j <;> simp [embT, coRA_wProj_apply]
  all_goals first | rfl | skip

theorem tProj_embW (v : E4) : tProj (embW v) = 0 := by
  ext i; fin_cases i <;> simp [embW, coRA_tProj_apply]

theorem wProj_embW (v : E4) : wProj (embW v) = v := by
  refine e4_ext fun j => ?_
  fin_cases j <;> simp [embW, coRA_wProj_apply]
  all_goals first | rfl | skip

theorem norm_embW_le (v : E4) : ‖embW v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [E7.norm_sq_eq, prc_E4_norm_sq]
  simp only [Fin.sum_univ_seven]
  simp [embW]
  nlinarith

theorem opNorm_embW_le : ‖embW‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_embW_le v

theorem opNorm_embT_le : ‖embT‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [E7.norm_sq_eq, E7.norm_sq_eq]
  simp only [Fin.sum_univ_seven]
  simp [embT]
  nlinarith [mul_self_nonneg (E7.coord 0 u), mul_self_nonneg (E7.coord 4 u), mul_self_nonneg (E7.coord 5 u),
    mul_self_nonneg (E7.coord 6 u)]

theorem opNorm_wProj_le : ‖(wProj : E7 →L[ℝ] E4)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact prc_wProj_norm_le v

/-- Jets of a continuous linear map of order `≥ 1` are bounded by its norm. -/
theorem norm_iteratedFDeriv_clm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E7 →L[ℝ] F) {i : ℕ}
    (hi : 1 ≤ i) (x : E7) : ‖iteratedFDeriv ℝ i T x‖ ≤ ‖T‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have e : fderiv ℝ T = fun _ => T := funext fun y => T.fderiv
  rw [e]
  cases n with
  | zero => simp
  | succ n => rw [iteratedFDeriv_succ_const]; simp

/-- The map `π′` of `crC_factor`: `u ↦ coRA_emb (tProj u) + (A (hf (wProj u) − hp)) x̂` (in the `w`-coordinates). -/
noncomputable def crPw (hf : E4 → ℝ) (A hp : ℝ) (xh : E4) (u : E7) : E7 :=
  embT u + embW ((A * (hf (wProj u) - hp)) • xh)

theorem tProj_crPw (hf : E4 → ℝ) (A hp : ℝ) (xh : E4) (u : E7) : tProj (crPw hf A hp xh u) = tProj u := by
  unfold crPw; rw [map_add, tProj_embW, add_zero, tProj_embT]

theorem wProj_crPw (hf : E4 → ℝ) (A hp : ℝ) (xh : E4) (u : E7) :
    wProj (crPw hf A hp xh u) = (A * (hf (wProj u) - hp)) • xh := by
  unfold crPw; rw [map_add, wProj_embW, wProj_embT, zero_add]

theorem crPw_contDiff {hf : E4 → ℝ} (hh : ContDiff ℝ ∞ hf) (A hp : ℝ) (xh : E4) :
    ContDiff ℝ ∞ (crPw hf A hp xh) := by
  unfold crPw
  refine embT.contDiff.add (embW.contDiff.comp ?_)
  exact ((contDiff_const.mul ((hh.comp wProj.contDiff).sub contDiff_const))).smul contDiff_const

/-- Jets of `π′`. -/
theorem crPw_jets {hf : E4 → ℝ} (hh : ContDiff ℝ ∞ hf) {C0 : ℝ} (hC : ∀ j, 1 ≤ j → j ≤ 3 → ∀ w ∈ ball (0 : E4) 1,
      ‖iteratedFDeriv ℝ j hf w‖ ≤ C0) (A hp : ℝ) (xh : E4) (hx : ‖xh‖ ≤ 1) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (u : E7) (hu : ‖wProj u‖ < 1) :
    ‖iteratedFDeriv ℝ i (crPw hf A hp xh) u‖ ≤ 1 + |A| * C0 := by
  set Gl : ℝ →L[ℝ] E7 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (A • embW xh) with hGl
  set g0 : E7 := embW ((-(A * hp)) • xh) with hg0
  have e : crPw hf A hp xh = ⇑embT + ((fun u => Gl (hf (wProj u))) + fun _ => g0) := by
    funext v
    simp only [crPw, Pi.add_apply, hGl, hg0, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, ← map_smul, ← map_add]
    congr 2
    module
  have hGlc : ContDiff ℝ ∞ (fun u => Gl (hf (wProj u))) := Gl.contDiff.comp (hh.comp wProj.contDiff)
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have c1 : ContDiffAt ℝ i (⇑embT) u := (embT.contDiff.of_le hi').contDiffAt
  have c2 : ContDiffAt ℝ i ((fun u => Gl (hf (wProj u))) + fun _ => g0) u :=
    ((hGlc.add contDiff_const).of_le hi').contDiffAt
  have c3 : ContDiffAt ℝ i (fun u => Gl (hf (wProj u))) u := (hGlc.of_le hi').contDiffAt
  have c4 : ContDiffAt ℝ i (fun _ : E7 => g0) u := (contDiff_const.of_le hi').contDiffAt
  rw [e, iteratedFDeriv_add_apply c1 c2, iteratedFDeriv_add_apply c3 c4,
    iteratedFDeriv_const_of_ne (by omega : i ≠ 0)]
  simp only [Pi.zero_apply, add_zero]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖iteratedFDeriv ℝ i ⇑embT u‖ ≤ 1 :=
    (norm_iteratedFDeriv_clm_le embT hi1 u).trans opNorm_embT_le
  have hhc : ContDiff ℝ i (hf ∘ wProj) := (hh.comp wProj.contDiff).of_le hi'
  have h2 : ‖iteratedFDeriv ℝ i (fun u => Gl (hf (wProj u))) u‖ ≤ ‖Gl‖ * ‖iteratedFDeriv ℝ i (hf ∘ wProj) u‖ := by
    have := Gl.norm_iteratedFDeriv_comp_left (f := hf ∘ wProj) (x := u) hhc.contDiffAt (n := i) le_rfl
    exact this
  have h3 : ‖iteratedFDeriv ℝ i (hf ∘ wProj) u‖ ≤ C0 := by
    rw [wProj.iteratedFDeriv_comp_right (hh.of_le hi') u le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hn : ∏ _ : Fin i, ‖(wProj : E7 →L[ℝ] E4)‖ ≤ 1 := by
      rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) opNorm_wProj_le
    calc _ ≤ ‖iteratedFDeriv ℝ i hf (wProj u)‖ * 1 := by gcongr
      _ ≤ C0 := by
        rw [mul_one]
        exact hC i hi1 hi3 _ (by simpa using hu)
  have hGln : ‖Gl‖ ≤ |A| := by
    rw [hGl, ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
    calc ‖(1 : ℝ →L[ℝ] ℝ)‖ * (|A| * ‖embW xh‖) ≤ 1 * (|A| * 1) := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · exact (norm_embW_le xh).trans hx
      _ = |A| := by ring
  have hC0 : 0 ≤ C0 := by
    refine le_trans (norm_nonneg _) (hC 1 le_rfl (by norm_num) 0 (by simp))
  nlinarith [mul_le_mul hGln h3 (norm_nonneg _) (abs_nonneg A), norm_nonneg (iteratedFDeriv ℝ i (hf ∘ wProj) u)]

end CrudeW3
end Approx
end EinsteinSmallDiameter
