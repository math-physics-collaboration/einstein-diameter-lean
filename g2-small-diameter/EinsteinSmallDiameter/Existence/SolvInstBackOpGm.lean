import EinsteinSmallDiameter.Existence.SolvInstBackOpDm
import EinsteinSmallDiameter.Existence.CoreStep1HarmPt
import EinsteinSmallDiameter.G2.HodgeItems
import EinsteinSmallDiameter.G2.StandardCross

/-!
# Backward operators: the model-level fact behind `gmap_garding`

`gm_inj_model`: for `Y ≠ 0`, `Y ∧ ι_Zφ₀ = 0` forces `Z = 0` (the symbol of `𝔤`, `Z ↦ ξ ∧ ι_Zφ`, is injective).
Proof by norms: `|Y ∧ a|² = |Y|²|a|² - |ι_Y a|²`, `|ι_Zφ₀|² = 3|Z|²`, `ι_Yι_Zφ₀ = (Z × Y)♭`.
-/

open scoped RealInnerProductSpace Manifold ContDiff
open TauCeti ContinuousAlternatingMap Bundle

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence

open G2 E7

theorem gm_inj_model (Y Z : E7) (hY : Y ≠ 0) (h : wedgeCovector Y 2 (phi0.curryLeft Z) = 0) :
    Z = 0 := by
  set a : Alt 2 := phi0.curryLeft Z with ha
  -- |a|² = 3 |Z|²
  have c1 : TauCeti.alternatingFormInner E7 2 a a = 3 * ‖Z‖ ^ 2 := by
    have h0 := inner_wedge_iota_phi0 Z (flat Z)
    have e : wedgeN (show 1 + 2 = 3 from rfl) (flat Z) a = wedgeCovector Z 2 a := by
      ext v
      rw [wedgeN_apply, wedgeCovector_eq_wedge]
    rw [e, dm_adj Z 2 a phi0] at h0
    simp only [curryLeftFlipL_apply_apply] at h0
    rw [h0, CoreStep1HarmPt.inner1_flat]
    simp [flat, real_inner_self_eq_norm_sq]
  -- ι_Y a = (Z × Y)♭
  have c2 : a.curryLeft Y = flat (cross Z Y) := by
    ext v
    have h0 := inner_cross Z Y (v 0)
    have hv : (Matrix.vecCons Z (Matrix.vecCons Y v) : Fin 3 → E7) = ![Z, Y, v 0] := by
      funext i; fin_cases i <;> rfl
    simp only [ha, ContinuousAlternatingMap.curryLeft_apply_apply, hv]
    rw [← h0]
    simp [flat]
  have c3 : TauCeti.alternatingFormInner E7 1 (a.curryLeft Y) (a.curryLeft Y) =
      ‖Z‖ ^ 2 * ‖Y‖ ^ 2 - ⟪Z, Y⟫ ^ 2 := by
    rw [c2, CoreStep1HarmPt.inner1_flat, ← norm_cross_sq]
    simp [flat]
  -- |Y ∧ a|² = 0
  have n0 : TauCeti.alternatingFormInner E7 3 (wedgeCovector Y 2 a) (wedgeCovector Y 2 a) = 0 := by
    rw [h]; simp
  have n1 := dm_adj Y 2 a (wedgeCovector Y 2 a)
  have cart := curryLeftFlipL_wedgeCovector_add Y Y 1 a
  simp only [curryLeftFlipL_apply_apply] at n1 cart
  have e1 : (wedgeCovector Y 2 a).curryLeft Y =
      ‖Y‖ ^ 2 • a - wedgeCovector Y 1 (a.curryLeft Y) := by
    rw [real_inner_self_eq_norm_sq] at cart
    rw [← cart]; abel
  rw [n0, e1] at n1
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at n1
  have n2 := dm_adj Y 1 (a.curryLeft Y) a
  simp only [curryLeftFlipL_apply_apply] at n2
  rw [TauCeti.alternatingFormInner_comm a (wedgeCovector Y 1 (a.curryLeft Y)), n2, c1, c3] at n1
  have hY2 : 0 < ‖Y‖ ^ 2 := by positivity
  have hZ2 : ‖Z‖ ^ 2 = 0 := by
    by_contra hne
    have hz : 0 < ‖Z‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have := mul_pos hY2 hz
    nlinarith [sq_nonneg ⟪Z, Y⟫]
  exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 hZ2)

/-- Injectivity of `v ↦ ξ ∧ ι_v w` for `w = A^*φ₀` (frame transport of `gm_inj_model`). -/
theorem gm_key_A (A : E7 ≃L[ℝ] E7) (ξ : E7 →L[ℝ] ℝ) (hξ : ξ ≠ 0) (v : E7)
    (h : (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ : (E7 →L[ℝ] Alt 2) →L[ℝ] Alt 3) (ξ.smulRight ((pullAlt (A : E7 →L[ℝ] E7) stdPhi).curryLeft v)) = 0) : v = 0 := by
  set Ac : E7 →L[ℝ] E7 := (A : E7 →L[ℝ] E7) with hAc
  set ξ₀ : E7 →L[ℝ] ℝ := ξ.comp (A.symm : E7 →L[ℝ] E7) with hξ₀
  set Z₀ : E7 := (InnerProductSpace.toDual ℝ E7).symm ξ₀ with hZ₀
  have hξZ : innerSL ℝ Z₀ = ξ₀ := (InnerProductSpace.toDual ℝ E7).apply_symm_apply ξ₀
  have hZne : Z₀ ≠ 0 := by
    intro h0
    apply hξ
    have : ξ₀ = 0 := by rw [← hξZ, h0]; simp
    ext w
    have := congrArg (fun f : E7 →L[ℝ] ℝ => f (Ac w)) this
    simpa [hξ₀, hAc] using this
  have hinj : ∀ {k : ℕ} (a b : Alt k), pullAlt Ac a = pullAlt Ac b → a = b := by
    intro k a b hab
    have := congrArg (pullAlt (A.symm : E7 →L[ℝ] E7)) hab
    rwa [pullAlt_symm_pullAlt, pullAlt_symm_pullAlt] at this
  set b : Alt 2 := phi0.curryLeft (Ac v) with hb
  have e0 : (pullAlt Ac stdPhi).curryLeft v = pullAlt Ac b := by
    rw [csn_curryLeft_pullAlt, stdPhi_eq_phi0]
  rw [e0] at h
  have e1 : (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ : (E7 →L[ℝ] Alt 2) →L[ℝ] Alt 3) (ξ.smulRight (pullAlt Ac b)) = pullAlt Ac ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ : (E7 →L[ℝ] Alt 2) →L[ℝ] Alt 3) (ξ₀.smulRight b)) := by
    rw [dm_smulRight_pull A ξ (pullAlt Ac b), pullAlt_symm_pullAlt]
    exact fac_alt_pull (n := 2) Ac _
  have h' : pullAlt Ac ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ : (E7 →L[ℝ] Alt 2) →L[ℝ] Alt 3) (ξ₀.smulRight b)) = pullAlt Ac 0 := by
    rw [← e1, h]
    ext w
    simp [pullAlt_apply]
  have h2 := hinj _ _ h'
  have h3 : wedgeCovector Z₀ 2 b = 0 := by
    rw [← h2, ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, ← hξZ,
      alternatizeUncurryFin_innerSL_smulRight]
  have h4 := gm_inj_model Z₀ (Ac v) hZne h3
  exact (A.map_eq_zero_iff).1 h4

theorem gm_key (w : Alt 3) (hw : IsPositive w) (ξ : E7 →L[ℝ] ℝ) (hξ : ξ ≠ 0) (v : E7)
    (h : (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ : (E7 →L[ℝ] Alt 2) →L[ℝ] Alt 3) (ξ.smulRight (w.curryLeft v)) = 0) : v = 0 := by
  have hspec := frame_spec hw
  refine gm_key_A (frame w) ξ hξ v ?_
  rw [← hspec]
  exact h

end Existence
end EinsteinSmallDiameter
