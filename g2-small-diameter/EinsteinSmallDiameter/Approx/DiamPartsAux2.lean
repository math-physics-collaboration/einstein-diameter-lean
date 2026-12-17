import EinsteinSmallDiameter.Approx.DiamPartsAux
import EinsteinSmallDiameter.Existence.CoreProduct

/-!
# Helpers for `diam_core`, part 2: the metric of `φ_prod` on the `Y` factor

For `q = (n, y)` of the core cover, `φ_prod|_q = M_q^* φ_N|_{(n,y)}` with `M_q (a, w) = (Λ_n a, g_s w)`
(`dpa_phiProd_eq`), hence `φ_prod|_q` is positive and `g_prod(0, w) = g_s² |w|²_{g_Y}` (`dpa_prod_inner`,
through the adapted frame of `Existence/CoreFrame.lean`, `Y : CoreY` with `Y.ah = AH`).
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

theorem dpa_mfderiv_snd (q : CoreCover P AH) (u : E7) :
    mfderiv 𝓘₇ 𝓘₄ (fun q : CoreCover P AH ↦ q.1.2) q u = (e37.symm u).2 := by
  have h := (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (J := 𝓘₇) (I := 𝓘₄)
    (U := coreCoverOpens P AH) (f := (Prod.snd : E3 × Y.ah.Y → Y.ah.Y)) (x := q) u)
  exact h.trans (coreN_mfderiv_snd Y q.1 u)

/-- The differential of `q ↦ n(q)` as a map `E7 → E3`. -/
noncomputable def dpaD1 (q : CoreCover P AH) : E7 →L[ℝ] E3 :=
  mfderiv 𝓘₇ 𝓘(ℝ, E3) (fun q : CoreCover P AH ↦ q.1.1) q

theorem dpa_mfderiv_fst_prod (q : E3 × Y.ah.Y) (u : E7) :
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

theorem dpa_mfderiv_fst (q : CoreCover P AH) (u : E7) :
    dpaD1 P Y q u = (e37.symm u).1 :=
  (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (J := 𝓘₇) (I := 𝓘(ℝ, E3))
    (U := coreCoverOpens P AH) (f := (Prod.fst : E3 × Y.ah.Y → E3)) (x := q) u).trans
    (dpa_mfderiv_fst_prod Y q.1 u)


/-- The linear map `a ↦ (λ¹(a), λ²(a), λ³(a))` of the left-invariant coframe at `n`. -/
noncomputable def dpaLam (n : E3) : E3 →ₗ[ℝ] E3 where
  toFun a := WithLp.toLp 2 ![P.LT * (a 0 - n 1 * a 2), P.L2 * a 1, P.L3 * a 2]
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp <;> ring

theorem dpaLam_apply (n a : E3) (i : Fin 3) :
    dpaLam P n a i = ![P.LT * (a 0 - n 1 * a 2), P.L2 * a 1, P.L3 * a 2] i := rfl

theorem dpaLam_inj (n : E3) : Function.Injective (dpaLam P n) := by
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
noncomputable def dpaMlin (q : CoreCover P AH) : E7 →ₗ[ℝ] E7 :=
  e37.toLinearEquiv.toLinearMap ∘ₗ (((dpaLam P q.1.1).prodMap (P.gs • LinearMap.id : E4 →ₗ[ℝ] E4)) ∘ₗ
    e37.symm.toLinearEquiv.toLinearMap)

theorem dpaMlin_apply (q : CoreCover P AH) (u : E7) :
    dpaMlin P Y q u = e37 (dpaLam P q.1.1 (e37.symm u).1, P.gs • (e37.symm u).2) := rfl

theorem dpaMlin_inj (q : CoreCover P AH) : Function.Injective (dpaMlin P Y q) := by
  intro u v h
  have h' : (dpaLam P q.1.1 (e37.symm u).1, P.gs • (e37.symm u).2) =
      (dpaLam P q.1.1 (e37.symm v).1, P.gs • (e37.symm v).2) := e37.injective (by
    simpa only [dpaMlin_apply] using h)
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  have a1 := dpaLam_inj P q.1.1 h1
  have a2 := smul_right_injective _ P.gs_pos.ne' h2
  exact e37.symm.injective (Prod.ext a1 a2)

/-- The linear automorphism `M_q`: `φ_prod|_q = M_q^* φ_N|_q`. -/
noncomputable def dpaM (q : CoreCover P AH) : E7 ≃L[ℝ] E7 :=
  (LinearEquiv.ofInjectiveEndo _ (dpaMlin_inj P Y q)).toContinuousLinearEquiv

theorem dpaM_apply (q : CoreCover P AH) (u : E7) :
    dpaM P Y q u = e37 (dpaLam P q.1.1 (e37.symm u).1, P.gs • (e37.symm u).2) := rfl


theorem dpa_lamN_apply (n a : E3) (i : Fin 3) :
    lamN P i n ![a] = dpaLam P n a i := by
  fin_cases i
  · simp only [lamN, dn, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      dpaLam_apply, smul_eq_mul]
    exact rfl
  · simp only [lamN, dn, ContinuousAlternatingMap.smul_apply, dpaLam_apply, smul_eq_mul]
    exact rfl
  · simp only [lamN, dn, ContinuousAlternatingMap.smul_apply, dpaLam_apply, smul_eq_mul]
    exact rfl

theorem dpa_lam_apply (q : CoreCover P AH) (i : Fin 3) (u : E7) :
    lam P AH i q ![u] = dpaLam P q.1.1 (e37.symm u).1 i := by
  unfold lam
  rw [atPoint]
  have h := TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘(ℝ, E3)) (fun q : CoreCover P AH ↦ q.1.1)
    (lamN P i) q ![u]
  refine h.trans (Eq.trans ?_ (dpa_lamN_apply P q.1.1 (e37.symm u).1 i))
  congr 1
  funext j
  fin_cases j
  exact dpa_mfderiv_fst P Y q u


theorem dpa_Wc_apply (q : CoreCover P AH) (i : Fin 3) (u v : E7) :
    Wc P AH i q ![u, v] = P.gs ^ 2 * (Y.ah.W i).val q.1.2 ![(e37.symm u).2, (e37.symm v).2] := by
  unfold Wc
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, atPoint]
  congr 1
  have h := TauCeti.mpullback_apply_pair (I := 𝓘₇) (I' := 𝓘₄) (fun q : CoreCover P AH ↦ q.1.2)
    (Y.ah.W i).val q u v
  refine h.trans ?_
  rw [dpa_mfderiv_snd, dpa_mfderiv_snd]

theorem dpa_phiProd_eq (q : CoreCover P AH) :
    atPoint (phiProd P AH) q =
      pullAlt (dpaM P Y q : E7 →L[ℝ] E7) (atPoint (phiN Y) q.1) := by
  have hdx : ∀ (i : Fin 3) (w : E7), atPoint (dxN Y i) q.1 ![(dpaM P Y q : E7 →L[ℝ] E7) w] =
      lam P AH i q ![w] := by
    intro i w
    have hM : (dpaM P Y q : E7 →L[ℝ] E7) w = dpaM P Y q w := rfl
    rw [hM, dxN_apply, dpa_lam_apply, dpaM_apply]
    simp
  have hW : ∀ (i : Fin 3) (w z : E7), atPoint (WN Y i) q.1
      ![(dpaM P Y q : E7 →L[ℝ] E7) w, (dpaM P Y q : E7 →L[ℝ] E7) z] = Wc P AH i q ![w, z] := by
    intro i w z
    have hM : ∀ w, (dpaM P Y q : E7 →L[ℝ] E7) w = dpaM P Y q w := fun w => rfl
    rw [hM, hM, WN_apply, dpa_Wc_apply, dpaM_apply, dpaM_apply]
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
  have h3 : (fun i => (dpaM P Y q : E7 →L[ℝ] E7) (![v 0, v 1, v 2] i)) =
      ![(dpaM P Y q : E7 →L[ℝ] E7) (v 0), (dpaM P Y q : E7 →L[ℝ] E7) (v 1),
        (dpaM P Y q : E7 →L[ℝ] E7) (v 2)] := by
    funext i; fin_cases i <;> rfl
  rw [h3]
  unfold atPoint
  simp only [phiProd, phiN, Fin.sum_univ_three, ContinuousAlternatingMap.add_apply, w12, w11]
  rw [wedge111_apply]
  simp only [wedge12_apply, ContinuousAlternatingMap.wedge_apply_one_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hdx, hW]

open CoreFrame in
theorem dpa_xi_norm (p : E3 × Y.ah.Y) (w' : TangentSpace 𝓘₄ p.2) :
    ‖adaptedMap Y p (e37 (0, w'))‖ ^ 2 = ‖w'‖ ^ 2 := by
  refine (EuclideanSpace.norm_sq_eq _).trans ?_
  simp only [Fin.sum_univ_seven, adaptedMap_apply, adaptedFun, E7.ofFun, adaptedCoords, signN, permN]
  have hP := (adaptedBasis Y p.2).sum_sq_norm_inner_right w'
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at hP
  rw [← hP]
  simp [Matrix.cons_val, Fin.isValue]
  ring

open CoreFrame in
/-- The metric of `φ_prod` on a tangent vector of the `Y` factor: `g_prod(0,w) = g_s² |w|²_Y`, and `φ_prod` is positive. -/
theorem dpa_prod_inner (q : CoreCover P AH) (w : TangentSpace 𝓘₄ q.1.2) :
    IsPositive (atPoint (phiProd P AH) q) ∧
      Assembly.formInner (atPoint (phiProd P AH) q) (e37 (0, w)) (e37 (0, w)) =
        P.gs ^ 2 * ‖w‖ ^ 2 := by
  have h1 := dpa_phiProd_eq P Y q
  have h2 : atPoint (phiN Y) q.1 = pullAlt (adaptedMap Y q.1 : E7 →L[ℝ] E7) stdPhi :=
    phiN_eq_pullAlt_adaptedMap Y q.1
  have h3 : atPoint (phiProd P AH) q =
      pullAlt (((dpaM P Y q).trans (adaptedMap Y q.1) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [h1, h2, ← pullAlt_comp]
    rfl
  refine ⟨⟨_, h3⟩, ?_⟩
  rw [h3, Assembly.formInner_frame]
  have hA : ((dpaM P Y q).trans (adaptedMap Y q.1)) (e37 (0, w)) =
      adaptedMap Y q.1 (e37 (0, P.gs • w)) := by
    simp only [ContinuousLinearEquiv.trans_apply, dpaM_apply, ContinuousLinearEquiv.symm_apply_apply, map_zero]
    rfl
  rw [hA, real_inner_self_eq_norm_sq, dpa_xi_norm Y q.1 (P.gs • w), norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]

end ProdMetric

theorem dpa_prod_inner' (P : Params) (AH : AtiyahHitchinData) (Y : CoreY) (h : Y.ah = AH)
    (q : CoreCover P AH) (w : TangentSpace 𝓘₄ q.1.2) :
    IsPositive (atPoint (phiProd P AH) q) ∧
      Assembly.formInner (atPoint (phiProd P AH) q) (e37 (0, w)) (e37 (0, w)) =
        P.gs ^ 2 * ‖w‖ ^ 2 := by
  subst h
  exact dpa_prod_inner P Y q w

/-- **Speed bound on the core.** If `err ≤ δ` where `δ` is a constant of `exists_formInner_add_le`, then
at a point `q = (n,y)` of the core cover, for a tangent vector `(0,w)` of the `Y` factor,
`g_app(d coreMap (0,w)) ≤ 4 g_s² |w|²_{g_Y}`. -/
theorem dpb_speed {I : ConstructionInput} {L : L4Inputs I} {K : ℝ → ℝ} (S : ApproxSolution I L K)
    (Y : CoreY) (hY : Y.ah = I.AH) (δ : ℝ)
    (hδ : ∀ w η : Existence.Alt 3, IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ v : E7, Assembly.formInner (w + η) v v ≤ 2 ^ 2 * Assembly.formInner w v v)
    (herr : S.err ≤ δ) (F : Fam) (q : CoreCover I.P I.AH) (w : TangentSpace 𝓘₄ q.1.2) :
    Assembly.formInner (atPoint S.φ (L.coreMap F q)) (mfderiv 𝓘₇ 𝓘₇ (L.coreMap F) q (e37 (0, w)))
        (mfderiv 𝓘₇ 𝓘₇ (L.coreMap F) q (e37 (0, w))) ≤ 2 ^ 2 * (I.P.gs ^ 2 * ‖w‖ ^ 2) := by
  have hq : I.P.gs * I.AH.r q.1.2 ≤ 2 * Scales.rc I.P := by
    have h1 : I.P.gs * I.AH.r q.1.2 < I.P.r1 := q.2
    have h2 := I.P.r1_le
    simp only [Scales.rc]
    linarith
  have hclose := S.close F q hq
  obtain ⟨hpos, hin⟩ := dpa_prod_inner' I.P I.AH Y hY q w
  obtain ⟨hpos', hle⟩ := hδ _ _ hpos (hclose.trans herr)
  have hsum : atPoint (phiProd I.P I.AH) q +
      (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (L.coreMap F) S.φ) q - atPoint (phiProd I.P I.AH) q) =
      atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (L.coreMap F) S.φ) q := by abel
  rw [hsum] at hle
  have hdl := (L.coreMap_localDiffeo F) q
  let B : E7 ≃L[ℝ] E7 := hdl.mfderivToContinuousLinearEquiv (by simp)
  have hB : ∀ u, B u = mfderiv 𝓘₇ 𝓘₇ (L.coreMap F) q u := fun u => rfl
  have hpb : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (L.coreMap F) S.φ) q =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint S.φ (L.coreMap F q)) := by
    ext v
    have := TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₇) (L.coreMap F) S.φ q v
    refine this.trans ?_
    rfl
  have h1 := hle (e37 (0, w))
  have hp : IsPositive (atPoint S.φ (L.coreMap F q)) := S.positive _
  rw [hpb, Assembly.formInner_pullAlt hp B, hin] at h1
  exact h1

end Approx
end EinsteinSmallDiameter
