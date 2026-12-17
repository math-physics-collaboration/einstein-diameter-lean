import EinsteinSmallDiameter.Approx.Core
import EinsteinSmallDiameter.Existence.CoreStep1Aux2
import EinsteinSmallDiameter.Existence.PackageFieldsAux
import EinsteinSmallDiameter.Existence.CorePi7
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndCoreY

/-!
# Helpers for `theta_phiProd`

`φ_prod(q) = M_q^* φ_N(q)` with `M_q (a, w) = (Λ_n a, g_s w)` on `ℝ³ × ℝ⁴ ≅ ℝ⁷`, `Λ_n a = (L_T(a₀ − n₂a₂), L₂a₁, L₃a₂)`;
likewise `λⁱ = M_q^*dxⁱ`, `Wcᵢ = M_q^*Wᵢ`. All declarations carry the prefix `cta`.
-/

open scoped ContDiff Manifold
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

namespace CoreThetaAux

variable (P : Params) (Y : CoreY)
local notation "AH" => Y.ah

theorem cta_mfderiv_snd (q : CoreCover P AH) (u : E7) :
    mfderiv 𝓘₇ 𝓘₄ (fun q : CoreCover P AH ↦ q.1.2) q u = (e37.symm u).2 := by
  have h := (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (J := 𝓘₇) (I := 𝓘₄)
    (U := coreCoverOpens P AH) (f := (Prod.snd : E3 × Y.ah.Y → Y.ah.Y)) (x := q) u)
  exact h.trans (coreN_mfderiv_snd Y q.1 u)

theorem cta_mfderiv_fst_prod (q : E3 × Y.ah.Y) (u : E7) :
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

theorem cta_mfderiv_fst (q : CoreCover P AH) (u : E7) :
    mfderiv 𝓘₇ 𝓘(ℝ, E3) (fun q : CoreCover P AH ↦ q.1.1) q u = (e37.symm u).1 :=
  (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (J := 𝓘₇) (I := 𝓘(ℝ, E3))
    (U := coreCoverOpens P AH) (f := (Prod.fst : E3 × Y.ah.Y → E3)) (x := q) u).trans
    (cta_mfderiv_fst_prod Y q.1 u)

/-- The linear map `a ↦ (λ¹(a), λ²(a), λ³(a))` of the left-invariant coframe at `n`. -/
noncomputable def ctaLam (n : E3) : E3 →ₗ[ℝ] E3 where
  toFun a := WithLp.toLp 2 ![P.LT * (a 0 - n 1 * a 2), P.L2 * a 1, P.L3 * a 2]
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp <;> ring

theorem ctaLam_apply (n a : E3) (i : Fin 3) :
    ctaLam P n a i = ![P.LT * (a 0 - n 1 * a 2), P.L2 * a 1, P.L3 * a 2] i := rfl

theorem ctaLam_inj (n : E3) : Function.Injective (ctaLam P n) := by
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
noncomputable def ctaMlin (q : CoreCover P AH) : E7 →ₗ[ℝ] E7 :=
  e37.toLinearEquiv.toLinearMap ∘ₗ (((ctaLam P q.1.1).prodMap (P.gs • LinearMap.id : E4 →ₗ[ℝ] E4)) ∘ₗ
    e37.symm.toLinearEquiv.toLinearMap)

theorem ctaMlin_apply (q : CoreCover P AH) (u : E7) :
    ctaMlin P Y q u = e37 (ctaLam P q.1.1 (e37.symm u).1, P.gs • (e37.symm u).2) := rfl

theorem ctaMlin_inj (q : CoreCover P AH) : Function.Injective (ctaMlin P Y q) := by
  intro u v h
  have h' : (ctaLam P q.1.1 (e37.symm u).1, P.gs • (e37.symm u).2) =
      (ctaLam P q.1.1 (e37.symm v).1, P.gs • (e37.symm v).2) := e37.injective (by
    simpa only [ctaMlin_apply] using h)
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  have a1 := ctaLam_inj P q.1.1 h1
  have a2 := smul_right_injective _ P.gs_pos.ne' h2
  exact e37.symm.injective (Prod.ext a1 a2)

/-- The linear automorphism `M_q`: `φ_prod|_q = M_q^* φ_N|_q`. -/
noncomputable def ctaM (q : CoreCover P AH) : E7 ≃L[ℝ] E7 :=
  (LinearEquiv.ofInjectiveEndo _ (ctaMlin_inj P Y q)).toContinuousLinearEquiv

theorem ctaM_apply (q : CoreCover P AH) (u : E7) :
    ctaM P Y q u = e37 (ctaLam P q.1.1 (e37.symm u).1, P.gs • (e37.symm u).2) := rfl

theorem cta_lamN_apply (n a : E3) (i : Fin 3) :
    lamN P i n ![a] = ctaLam P n a i := by
  fin_cases i
  · simp only [lamN, dn, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      ctaLam_apply, smul_eq_mul]
    exact rfl
  · simp only [lamN, dn, ContinuousAlternatingMap.smul_apply, ctaLam_apply, smul_eq_mul]
    exact rfl
  · simp only [lamN, dn, ContinuousAlternatingMap.smul_apply, ctaLam_apply, smul_eq_mul]
    exact rfl

theorem cta_lam_apply (q : CoreCover P AH) (i : Fin 3) (u : E7) :
    lam P AH i q ![u] = ctaLam P q.1.1 (e37.symm u).1 i := by
  unfold lam
  rw [atPoint]
  have h := TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘(ℝ, E3)) (fun q : CoreCover P AH ↦ q.1.1)
    (lamN P i) q ![u]
  refine h.trans (Eq.trans ?_ (cta_lamN_apply P q.1.1 (e37.symm u).1 i))
  congr 1
  funext j
  fin_cases j
  exact cta_mfderiv_fst P Y q u

theorem cta_Wc_apply (q : CoreCover P AH) (i : Fin 3) (u v : E7) :
    Wc P AH i q ![u, v] = P.gs ^ 2 * (Y.ah.W i).val q.1.2 ![(e37.symm u).2, (e37.symm v).2] := by
  unfold Wc
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, atPoint]
  congr 1
  have h := TauCeti.mpullback_apply_pair (I := 𝓘₇) (I' := 𝓘₄) (fun q : CoreCover P AH ↦ q.1.2)
    (Y.ah.W i).val q u v
  refine h.trans ?_
  rw [cta_mfderiv_snd, cta_mfderiv_snd]

theorem cta_dx_pull (q : CoreCover P AH) (i : Fin 3) :
    pullAlt (ctaM P Y q : E7 →L[ℝ] E7) (atPoint (dxN Y i) q.1) = lam P AH i q := by
  ext v
  have hv : v = ![v 0] := by ext j; fin_cases j; rfl
  rw [hv, pullAlt_apply]
  have h3 : (fun j => (ctaM P Y q : E7 →L[ℝ] E7) (![v 0] j)) = ![ctaM P Y q (v 0)] := by
    funext j; fin_cases j; rfl
  rw [h3, dxN_apply, cta_lam_apply, ctaM_apply]
  simp

theorem cta_W_pull (q : CoreCover P AH) (i : Fin 3) :
    pullAlt (ctaM P Y q : E7 →L[ℝ] E7) (atPoint (WN Y i) q.1) = Wc P AH i q := by
  ext v
  have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  rw [hv, pullAlt_apply]
  have h3 : (fun j => (ctaM P Y q : E7 →L[ℝ] E7) (![v 0, v 1] j)) =
      ![ctaM P Y q (v 0), ctaM P Y q (v 1)] := by
    funext j; fin_cases j <;> rfl
  rw [h3, WN_apply, cta_Wc_apply, ctaM_apply, ctaM_apply]
  simp only [ContinuousLinearEquiv.symm_apply_apply, Prod.snd]
  have h := ContinuousMultilinearMap.map_smul_univ ((Y.ah.W i).val q.1.2).toContinuousMultilinearMap
    (fun _ : Fin 2 => P.gs) ![(e37.symm (v 0)).2, (e37.symm (v 1)).2]
  have e : (fun j : Fin 2 => P.gs • (![(e37.symm (v 0)).2, (e37.symm (v 1)).2] : Fin 2 → _) j) =
      ![P.gs • (e37.symm (v 0)).2, P.gs • (e37.symm (v 1)).2] := by
    funext j; fin_cases j <;> rfl
  have h2 : ((Y.ah.W i).val q.1.2) ![P.gs • (e37.symm (v 0)).2, P.gs • (e37.symm (v 1)).2] =
      (∏ _j : Fin 2, P.gs) • ((Y.ah.W i).val q.1.2) ![(e37.symm (v 0)).2, (e37.symm (v 1)).2] :=
    (congrArg ((Y.ah.W i).val q.1.2).toContinuousMultilinearMap e.symm).trans h
  rw [h2]
  simp [Fin.prod_univ_two]
  try ring

theorem cta_pullAlt_wedge {k l : ℕ} (B : E7 →L[ℝ] E7) (x : Alt k) (y : Alt l) :
    pullAlt B (ContinuousAlternatingMap.wedge x y : Alt (k + l)) =
      ContinuousAlternatingMap.wedge (pullAlt B x) (pullAlt B y) :=
  (ContinuousAlternatingMap.wedge_compContinuousLinearMap B x y).symm

theorem cta_wedge_assoc (a b c : Alt 1) :
    (ContinuousAlternatingMap.wedge a (ContinuousAlternatingMap.wedge b c : Alt 2) : Alt 3) =
      ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge a b : Alt 2) c := by
  ext v
  rw [wedge12_apply, wedge111_apply, ContinuousAlternatingMap.wedge_apply_one_one,
    ContinuousAlternatingMap.wedge_apply_one_one, ContinuousAlternatingMap.wedge_apply_one_one]

theorem cta_pullAlt_smul {m : ℕ} (B : E7 →L[ℝ] E7) (c : ℝ) (β : Alt m) :
    pullAlt B (c • β) = c • pullAlt B β := by
  ext v; rfl

theorem cta_phiProd_eq (q : CoreCover P AH) :
    phiProd P AH q = pullAlt (ctaM P Y q : E7 →L[ℝ] E7) (phiN Y q.1) := by
  have h0 : phiProd P AH q =
      (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (lam P AH 0 q) (lam P AH 1 q) : Alt 2)
        (lam P AH 2 q) : Alt 3) + ∑ i : Fin 3, (ContinuousAlternatingMap.wedge (lam P AH i q) (Wc P AH i q) : Alt 3) := by
    simp only [phiProd, w12, w11]
    rw [cta_wedge_assoc]
  rw [h0]
  simp only [Fin.sum_univ_three, phiN, Fin.sum_univ_three, pullAlt_add, cta_pullAlt_wedge, cta_dx_pull, cta_W_pull]
  rfl

theorem cta_psiProd_eq (q : CoreCover P AH) :
    psiProd P AH q = pullAlt (ctaM P Y q : E7 →L[ℝ] E7)
      ((1/2 : ℝ) • (ContinuousAlternatingMap.wedge (atPoint (WN Y 0) q.1) (atPoint (WN Y 0) q.1) : Alt 4) +
      (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 1) q.1)
        (atPoint (dxN Y 2) q.1)) (atPoint (WN Y 0) q.1) : Alt 4) +
      (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 2) q.1)
        (atPoint (dxN Y 0) q.1)) (atPoint (WN Y 1) q.1) : Alt 4) +
      (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 0) q.1)
        (atPoint (dxN Y 1) q.1)) (atPoint (WN Y 2) q.1) : Alt 4)) := by
  simp only [pullAlt_add, cta_pullAlt_smul, cta_pullAlt_wedge, cta_dx_pull, cta_W_pull]
  simp only [psiProd, w11]
  congr 1

end CoreThetaAux
end Approx
end EinsteinSmallDiameter
