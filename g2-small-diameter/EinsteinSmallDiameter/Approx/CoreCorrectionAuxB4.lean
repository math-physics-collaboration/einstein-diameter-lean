import EinsteinSmallDiameter.Approx.Core
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndCoreY
import EinsteinSmallDiameter.Existence.CoreStep1Aux
import EinsteinSmallDiameter.Existence.CoreFrame
import EinsteinSmallDiameter.Existence.CoreModelForm

/-!
# Helpers for `phi1Of_norm`: `φ_prod|_q = M_q^* φ_N` and the adapted frame

Copy (renamed `ccp…`) of the first part of `Approx/DiamPartsAux2.lean` (`dpa…`), so that this
file does not depend on the heavy `Approx.Verify` chain: for `q = (n, y)` of the core cover,
`φ_prod|_q = M_q^* φ_N|_{(n,y)}` with `M_q (a, w) = (Λ_n a, g_s w)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

section ProdMetric

variable (P : Params) (Y : CoreY)
local notation "AH" => Y.ah

theorem ccp_mfderiv_snd (q : CoreCover P AH) (u : E7) :
    mfderiv 𝓘₇ 𝓘₄ (fun q : CoreCover P AH ↦ q.1.2) q u = (e37.symm u).2 := by
  have h := (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (J := 𝓘₇) (I := 𝓘₄)
    (U := coreCoverOpens P AH) (f := (Prod.snd : E3 × Y.ah.Y → Y.ah.Y)) (x := q) u)
  exact h.trans (coreN_mfderiv_snd Y q.1 u)

/-- The differential of `q ↦ n(q)` as a map `E7 → E3`. -/
noncomputable def ccpD1 (q : CoreCover P AH) : E7 →L[ℝ] E3 :=
  mfderiv 𝓘₇ 𝓘(ℝ, E3) (fun q : CoreCover P AH ↦ q.1.1) q

theorem ccp_mfderiv_fst_prod (q : E3 × Y.ah.Y) (u : E7) :
    mfderiv 𝓘₇ 𝓘(ℝ, E3) (Prod.fst : E3 × Y.ah.Y → E3) q u = (e37.symm u).1 := by
  have hc : ContinuousAt (Prod.fst : E3 × Y.ah.Y → E3) q := by fun_prop
  have h : HasMFDerivAt 𝓘₇ 𝓘(ℝ, E3) (Prod.fst : E3 × Y.ah.Y → E3) q
      ((ContinuousLinearMap.fst ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4)) := by
    refine ⟨hc, ?_⟩
    have hw : writtenInExtChartAt 𝓘₇ 𝓘(ℝ, E3) q (Prod.fst : E3 × Y.ah.Y → E3) =
        fun z => (e37.symm z).1 := by
      funext z
      simp only [writtenInExtChartAt, Function.comp]
      have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × Y.ah.Y) (H := E7) q
      rw [hq]
      simp [chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]
      erw [coreN_e37_chart_symm]
      rfl
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ, hw]
    exact ((ContinuousLinearMap.fst ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4)).hasFDerivAt
  rw [h.mfderiv]
  rfl

theorem ccp_mfderiv_fst (q : CoreCover P AH) (u : E7) :
    ccpD1 P Y q u = (e37.symm u).1 :=
  (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (J := 𝓘₇) (I := 𝓘(ℝ, E3))
    (U := coreCoverOpens P AH) (f := (Prod.fst : E3 × Y.ah.Y → E3)) (x := q) u).trans
    (ccp_mfderiv_fst_prod Y q.1 u)


/-- The linear map `a ↦ (λ¹(a), λ²(a), λ³(a))` of the left-invariant coframe at `n`. -/
noncomputable def ccpLam (n : E3) : E3 →ₗ[ℝ] E3 where
  toFun a := WithLp.toLp 2 ![P.LT * (a 0 - n 1 * a 2), P.L2 * a 1, P.L3 * a 2]
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp <;> ring

theorem ccpLam_apply (n a : E3) (i : Fin 3) :
    ccpLam P n a i = ![P.LT * (a 0 - n 1 * a 2), P.L2 * a 1, P.L3 * a 2] i := rfl

theorem ccpLam_inj (n : E3) : Function.Injective (ccpLam P n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h0 : P.LT * (a 0 - n 1 * a 2) = 0 := congrArg (fun x : E3 => x 0) ha
  have h1 : P.L2 * a 1 = 0 := congrArg (fun x : E3 => x 1) ha
  have h2 : P.L3 * a 2 = 0 := congrArg (fun x : E3 => x 2) ha
  have hT := P.LT_pos
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  have a2 : a 2 = 0 := (mul_eq_zero.1 h2).resolve_left hL3.ne'
  have a1 : a 1 = 0 := (mul_eq_zero.1 h1).resolve_left hL2.ne'
  have a0 : a 0 = 0 := by
    have := (mul_eq_zero.1 h0).resolve_left hT.ne'
    rw [a2] at this; linarith
  ext i
  fin_cases i
  · exact a0
  · exact a1
  · exact a2


/-- The linear map `u = (a, w) ↦ (Λ_n a, g_s w)` of `ℝ⁷ ≅ ℝ³ × ℝ⁴`. -/
noncomputable def ccpMlin (q : CoreCover P AH) : E7 →ₗ[ℝ] E7 :=
  e37.toLinearEquiv.toLinearMap ∘ₗ (((ccpLam P q.1.1).prodMap (P.gs • LinearMap.id : E4 →ₗ[ℝ] E4)) ∘ₗ
    e37.symm.toLinearEquiv.toLinearMap)

theorem ccpMlin_apply (q : CoreCover P AH) (u : E7) :
    ccpMlin P Y q u = e37 (ccpLam P q.1.1 (e37.symm u).1, P.gs • (e37.symm u).2) := rfl

theorem ccpMlin_inj (q : CoreCover P AH) : Function.Injective (ccpMlin P Y q) := by
  intro u v h
  have h' : (ccpLam P q.1.1 (e37.symm u).1, P.gs • (e37.symm u).2) =
      (ccpLam P q.1.1 (e37.symm v).1, P.gs • (e37.symm v).2) := e37.injective (by
    simpa only [ccpMlin_apply] using h)
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  have a1 := ccpLam_inj P q.1.1 h1
  have a2 := smul_right_injective _ P.gs_pos.ne' h2
  exact e37.symm.injective (Prod.ext a1 a2)

/-- The linear automorphism `M_q`: `φ_prod|_q = M_q^* φ_N|_q`. -/
noncomputable def ccpM (q : CoreCover P AH) : E7 ≃L[ℝ] E7 :=
  (LinearEquiv.ofInjectiveEndo _ (ccpMlin_inj P Y q)).toContinuousLinearEquiv

theorem ccpM_apply (q : CoreCover P AH) (u : E7) :
    ccpM P Y q u = e37 (ccpLam P q.1.1 (e37.symm u).1, P.gs • (e37.symm u).2) := rfl


theorem ccp_lamN_apply (n a : E3) (i : Fin 3) :
    lamN P i n ![a] = ccpLam P n a i := by
  fin_cases i
  · simp only [lamN, dn, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      ccpLam_apply, smul_eq_mul]
    exact rfl
  · simp only [lamN, dn, ContinuousAlternatingMap.smul_apply, ccpLam_apply, smul_eq_mul]
    exact rfl
  · simp only [lamN, dn, ContinuousAlternatingMap.smul_apply, ccpLam_apply, smul_eq_mul]
    exact rfl

theorem ccp_lam_apply (q : CoreCover P AH) (i : Fin 3) (u : E7) :
    lam P AH i q ![u] = ccpLam P q.1.1 (e37.symm u).1 i := by
  unfold lam
  rw [atPoint]
  have h := TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘(ℝ, E3)) (fun q : CoreCover P AH ↦ q.1.1)
    (lamN P i) q ![u]
  refine h.trans (Eq.trans ?_ (ccp_lamN_apply P q.1.1 (e37.symm u).1 i))
  congr 1
  funext j
  fin_cases j
  exact ccp_mfderiv_fst P Y q u


theorem ccp_Wc_apply (q : CoreCover P AH) (i : Fin 3) (u v : E7) :
    Wc P AH i q ![u, v] = P.gs ^ 2 * (Y.ah.W i).val q.1.2 ![(e37.symm u).2, (e37.symm v).2] := by
  unfold Wc
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, atPoint]
  congr 1
  have h := TauCeti.mpullback_apply_pair (I := 𝓘₇) (I' := 𝓘₄) (fun q : CoreCover P AH ↦ q.1.2)
    (Y.ah.W i).val q u v
  refine h.trans ?_
  rw [ccp_mfderiv_snd, ccp_mfderiv_snd]

theorem ccp_phiProd_eq (q : CoreCover P AH) :
    atPoint (phiProd P AH) q =
      pullAlt (ccpM P Y q : E7 →L[ℝ] E7) (atPoint (phiN Y) q.1) := by
  have hdx : ∀ (i : Fin 3) (w : E7), atPoint (dxN Y i) q.1 ![(ccpM P Y q : E7 →L[ℝ] E7) w] =
      lam P AH i q ![w] := by
    intro i w
    have hM : (ccpM P Y q : E7 →L[ℝ] E7) w = ccpM P Y q w := rfl
    rw [hM, dxN_apply, ccp_lam_apply, ccpM_apply]
    simp
  have hW : ∀ (i : Fin 3) (w z : E7), atPoint (WN Y i) q.1
      ![(ccpM P Y q : E7 →L[ℝ] E7) w, (ccpM P Y q : E7 →L[ℝ] E7) z] = Wc P AH i q ![w, z] := by
    intro i w z
    have hM : ∀ w, (ccpM P Y q : E7 →L[ℝ] E7) w = ccpM P Y q w := fun w => rfl
    rw [hM, hM, WN_apply, ccp_Wc_apply, ccpM_apply, ccpM_apply]
    simp only [ContinuousLinearEquiv.symm_apply_apply, Prod.snd]
    have h := ContinuousMultilinearMap.map_smul_univ ((Y.ah.W i).val q.1.2).toContinuousMultilinearMap
      (fun _ : Fin 2 => P.gs) ![(e37.symm w).2, (e37.symm z).2]
    have e : (fun j : Fin 2 => P.gs • (![(e37.symm w).2, (e37.symm z).2] : Fin 2 → _) j) =
        ![P.gs • (e37.symm w).2, P.gs • (e37.symm z).2] := by
      funext j; fin_cases j <;> rfl
    have h2 : ((Y.ah.W i).val q.1.2) ![P.gs • (e37.symm w).2, P.gs • (e37.symm z).2] =
        (∏ _j : Fin 2, P.gs) • ((Y.ah.W i).val q.1.2) ![(e37.symm w).2, (e37.symm z).2] :=
      (congrArg ((Y.ah.W i).val q.1.2).toContinuousMultilinearMap e.symm).trans h
    rw [h2]
    simp [Fin.prod_univ_two]
    try ring
  ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv, pullAlt_apply]
  have h3 : (fun i => (ccpM P Y q : E7 →L[ℝ] E7) (![v 0, v 1, v 2] i)) =
      ![(ccpM P Y q : E7 →L[ℝ] E7) (v 0), (ccpM P Y q : E7 →L[ℝ] E7) (v 1),
        (ccpM P Y q : E7 →L[ℝ] E7) (v 2)] := by
    funext i; fin_cases i <;> rfl
  rw [h3]
  unfold atPoint
  simp only [phiProd, phiN, Fin.sum_univ_three, ContinuousAlternatingMap.add_apply, w12, w11]
  rw [wedge111_apply]
  simp only [wedge12_apply, ContinuousAlternatingMap.wedge_apply_one_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hdx, hW]


end ProdMetric

end Approx
end EinsteinSmallDiameter
