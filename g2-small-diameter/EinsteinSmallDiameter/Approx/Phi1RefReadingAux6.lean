import EinsteinSmallDiameter.Approx.Phi1RefReadingAux4
import EinsteinSmallDiameter.Approx.DiamPartsAux2

/-!
# Phi1RefReadingAux6: `φ_prod` is positive at every point of `ℝ³ × Y`, with its metric

`dpa_phiProd_eq` (`DiamPartsAux2`) is stated on `CoreCover`; the same computation is valid at every point `q = (n, y)` of
`ℝ³ × Y` for the extension `phiProdX`: `phiProdX q = (M_n ∘ Ξ_q)^* φ₀` with `M_n(a, w) = (Λ_n a, g_s w)` and `Ξ_q` the adapted
frame; `‖Ξ_q e37(a', w')‖² = |a'|² + |w'|²_Y`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem adapted_norm_sq (Y : CoreY) (p : E3 × Y.ah.Y) (a' : E3) (w' : TangentSpace 𝓘₄ p.2) :
    ‖adaptedMap Y p (e37 (a', w'))‖ ^ 2 = ‖a'‖ ^ 2 + ‖w'‖ ^ 2 := by
  refine (EuclideanSpace.norm_sq_eq _).trans ?_
  simp only [Fin.sum_univ_seven, adaptedMap_apply, adaptedFun, E7.ofFun, adaptedCoords, signN, permN]
  have hP := (adaptedBasis Y p.2).sum_sq_norm_inner_right w'
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at hP
  rw [← hP, EuclideanSpace.norm_sq_eq a']
  simp [Matrix.cons_val, Fin.isValue, Fin.sum_univ_three]
  ring

theorem lamX_apply (P : Params) (Y : CoreY) (q : E3 × Y.ah.Y) (i : Fin 3) (u : E7) :
    LamX P Y.ah i q ![u] = dpaLam P q.1 (e37.symm u).1 i := by
  unfold LamX
  have h := TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘(ℝ, E3)) (Prod.fst : E3 × Y.ah.Y → E3) (lamN P i) q ![u]
  refine h.trans (Eq.trans ?_ (dpa_lamN_apply P q.1 (e37.symm u).1 i))
  congr 1
  funext j
  fin_cases j
  exact dpa_mfderiv_fst_prod Y q u

theorem wcX_apply (P : Params) (Y : CoreY) (q : E3 × Y.ah.Y) (i : Fin 3) (u v : E7) :
    WcX P Y.ah i q ![u, v] = P.gs ^ 2 * (Y.ah.W i).val q.2 ![(e37.symm u).2, (e37.symm v).2] := by
  unfold WcX YFX
  rw [show ((P.gs ^ 2 • TauCeti.mpullback 𝓘₇ 𝓘₄ (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) (Y.ah.W i).val : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2) q)
    = P.gs ^ 2 • (TauCeti.mpullback 𝓘₇ 𝓘₄ (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) (Y.ah.W i).val q) from rfl]
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  congr 1
  have h := TauCeti.mpullback_apply_pair (I := 𝓘₇) (I' := 𝓘₄) (Prod.snd : E3 × Y.ah.Y → Y.ah.Y)
    (Y.ah.W i).val q u v
  rw [h, coreN_mfderiv_snd, coreN_mfderiv_snd]

/-- `M_n (a, w) = (Λ_n a, g_s w)` as a linear map of `ℝ⁷`. -/
noncomputable def dpaMXlin (P : Params) (n : E3) : E7 →ₗ[ℝ] E7 :=
  e37.toLinearEquiv.toLinearMap ∘ₗ (((dpaLam P n).prodMap (P.gs • LinearMap.id : E4 →ₗ[ℝ] E4)) ∘ₗ
    e37.symm.toLinearEquiv.toLinearMap)

theorem dpaMXlin_apply (P : Params) (n : E3) (u : E7) :
    dpaMXlin P n u = e37 (dpaLam P n (e37.symm u).1, P.gs • (e37.symm u).2) := rfl

theorem dpaMXlin_inj (P : Params) (n : E3) : Function.Injective (dpaMXlin P n) := by
  intro u v h
  have h' : (dpaLam P n (e37.symm u).1, P.gs • (e37.symm u).2) =
      (dpaLam P n (e37.symm v).1, P.gs • (e37.symm v).2) := e37.injective (by
    simpa only [dpaMXlin_apply] using h)
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  have a1 := dpaLam_inj P n h1
  have a2 := smul_right_injective _ P.gs_pos.ne' h2
  exact e37.symm.injective (Prod.ext a1 a2)

noncomputable def dpaMX (P : Params) (n : E3) : E7 ≃L[ℝ] E7 :=
  (LinearEquiv.ofInjectiveEndo _ (dpaMXlin_inj P n)).toContinuousLinearEquiv

theorem dpaMX_apply (P : Params) (n : E3) (u : E7) :
    dpaMX P n u = e37 (dpaLam P n (e37.symm u).1, P.gs • (e37.symm u).2) := rfl

theorem phiProdX_apply (P : Params) (AH : AtiyahHitchinData) (q : E3 × AH.Y) :
    atPoint (phiProdX P AH) q =
      w12 (atPoint (LamX P AH 0) q) (w11 (atPoint (LamX P AH 1) q) (atPoint (LamX P AH 2) q)) +
        ((w12 (atPoint (LamX P AH 0) q) (atPoint (WcX P AH 0) q) +
          w12 (atPoint (LamX P AH 1) q) (atPoint (WcX P AH 1) q)) +
          w12 (atPoint (LamX P AH 2) q) (atPoint (WcX P AH 2) q)) := by
  unfold phiProdX
  simp only [atPoint_add', rough_wedge_apply]
  rfl

theorem pullAlt_smul' {k : ℕ} (c : ℝ) (X : E7 →L[ℝ] E7) (om : Alt k) :
    pullAlt (c • X) om = c ^ k • pullAlt X om := by
  ext v
  simp only [pullAlt_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have h := ContinuousMultilinearMap.map_smul_univ om.toContinuousMultilinearMap (fun _ : Fin k => c)
    (fun i => X (v i))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- A form `B^*φ₀` with `‖Bv‖² ≥ μ‖v‖²` is positive with metric `≥ μ`. -/
theorem pos_metric_of_lower {B : E7 →L[ℝ] E7} {μ : ℝ} (hμ : 0 < μ) (h : ∀ v, μ * ‖v‖ ^ 2 ≤ ‖B v‖ ^ 2) :
    IsPositive (pullAlt B stdPhi) ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ ‖frame (pullAlt B stdPhi) v‖ ^ 2 := by
  have hinj : Function.Injective B := by
    intro u v huv
    by_contra hne
    have hne' : u - v ≠ 0 := sub_ne_zero.2 hne
    have h0 := h (u - v)
    rw [map_sub, huv, sub_self, norm_zero] at h0
    norm_num at h0
    have hpos : 0 < ‖u - v‖ := norm_pos_iff.2 hne'
    nlinarith [mul_pos hμ (pow_pos hpos 2)]
  set Be : E7 ≃L[ℝ] E7 := (LinearEquiv.ofInjectiveEndo B.toLinearMap hinj).toContinuousLinearEquiv with hBe
  have hBe' : (Be : E7 →L[ℝ] E7) = B := by ext v; rfl
  refine ⟨⟨Be, by rw [hBe']⟩, fun v ↦ ?_⟩
  have h1 := Assembly.formInner_frame Be v v
  rw [hBe', Assembly.formInner_apply] at h1
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have hBv : Be v = B v := congrArg (fun L : E7 →L[ℝ] E7 ↦ L v) hBe'
  rw [h1, hBv]
  exact h v

end Phi1RR2
end Approx
end EinsteinSmallDiameter
