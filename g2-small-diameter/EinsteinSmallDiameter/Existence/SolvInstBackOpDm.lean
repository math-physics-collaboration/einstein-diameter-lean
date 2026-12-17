import EinsteinSmallDiameter.Existence.SolvInstBackOpBridge

/-!
# Backward operators: the model-level fact behind `dReg`

For `Z ∈ ℝ⁷`, `ξ = ⟪Z, ·⟫` and a 3-form `u` with `ξ ∧ u = 0`:
`⟪ι_Zφ₀, -⋆(ξ ∧ ⋆u)⟫ = -|Z|² ⟪u, φ₀⟫` (`dm_model`).  Hence on `ker (ξ∧)` the gauge component of
`𝒟` vanishes only if `π₁u = 0`, i.e. `𝖳u = u`, and injectivity of `𝒟` follows from that of `𝒟_𝖳`.
-/

open scoped RealInnerProductSpace Manifold ContDiff
open TauCeti ContinuousAlternatingMap Bundle

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence

open G2 E7

/-- `⟪ξ ∧ x, y⟫ = ⟪x, ι_Z y⟫` for forms, `ξ = ⟪Z, ·⟫`. -/
theorem dm_adj (Z : E7) (k : ℕ) (x : E7 [⋀^Fin k]→L[ℝ] ℝ) (y : E7 [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner E7 (k + 1) (wedgeCovector Z k x) y =
      TauCeti.alternatingFormInner E7 k x (curryLeftFlipL (n := k) Z y) := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv E7 k).surjective x
  obtain ⟨b, rfl⟩ := (alternatingFormEquiv E7 (k + 1)).surjective y
  rw [wedgeCovector_alternatingFormEquiv, curryLeftFlipL_alternatingFormEquiv,
    alternatingFormInner_alternatingFormEquiv, alternatingFormInner_alternatingFormEquiv]
  exact inner_wedgeLeft_eq_inner_koszulDifferential Z k a b

/-- `⋆(ξ ∧ ⋆u) = ι_Z u` on 3-forms. -/
theorem dm_star_wedge_star (Z : E7) (u : Alt 3) :
    o7.formHodgeStar five_add_two (wedgeCovector Z 4 (o7.formHodgeStar three_add_four u)) =
      u.curryLeft Z := by
  have := o7.curryLeftFlipL_eq_smul_formHodgeStar_wedgeCovector_formHodgeStar Z (k := 2) (l := 4)
    (by rw [finrank_E7.out]) (by rw [finrank_E7.out]) u
  simp only [curryLeftFlipL_apply_apply] at this
  rw [this, show ((-1 : ℝ) ^ (7 * 2)) = 1 by norm_num, one_smul]

theorem dm_model (Z : E7) (u : Alt 3) (h : wedgeCovector Z 3 u = 0) :
    altInner2 (phi0.curryLeft Z)
      (-(o7.formHodgeStar five_add_two (wedgeCovector Z 4 (o7.formHodgeStar three_add_four u)))) =
      -(‖Z‖ ^ 2 * altInner3 u phi0) := by
  rw [dm_star_wedge_star, csn_altInner2_eq, altInner3_eq_formInner, map_neg]
  congr 1
  have h1 := dm_adj Z 2 (phi0.curryLeft Z) u
  have h2 := curryLeftFlipL_wedgeCovector_add Z Z 2 phi0
  simp only [curryLeftFlipL_apply_apply] at h1 h2
  rw [← h1]
  have h3 : wedgeCovector Z 2 (phi0.curryLeft Z) = (‖Z‖ ^ 2) • phi0 - (wedgeCovector Z 3 phi0).curryLeft Z := by
    rw [real_inner_self_eq_norm_sq] at h2
    rw [← h2]; abel
  have h4 := dm_adj Z 3 u (wedgeCovector Z 3 phi0)
  rw [h, _root_.map_zero, LinearMap.zero_apply] at h4
  rw [h3]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  simp only [curryLeftFlipL_apply_apply] at h4
  have h5 : TauCeti.alternatingFormInner E7 3 (((wedgeCovector Z 3) phi0).curryLeft Z) u = 0 := by
    rw [TauCeti.alternatingFormInner_comm, ← h4]
  rw [h5, TauCeti.alternatingFormInner_comm phi0 u]
  ring


/-- `csymVec1` evaluated on a basis vector. -/
theorem dm_vec1_zero (c : Fin 7 → ℝ) (h : csymVec1 c = 0) (j : Fin 7) : c j = 0 := by
  have hv : ∀ u : Fin 1 → E7, csymVec1 c u = ∑ i, c i * E7.coord i (u 0) := by
    intro u
    simp only [csymVec1, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  have := congrArg (fun a : Alt 1 => a ![E7.e j]) h
  simp only [hv] at this
  simpa [E7.coord_e] using this

/-- Pull-back of the `ξ ⊗ u` tensor along the frame. -/
theorem dm_smulRight_pull (A : E7 ≃L[ℝ] E7) (ξ : E7 →L[ℝ] ℝ) {k : ℕ} (u : Alt k) :
    ξ.smulRight u = (csymCompCLM (A : E7 →L[ℝ] E7)).comp
      (((ξ.comp (A.symm : E7 →L[ℝ] E7)).smulRight (pullAlt (A.symm : E7 →L[ℝ] E7) u)).comp
        (A : E7 →L[ℝ] E7)) := by
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, csymCompCLM_apply,
    csym_pullAlt_smul, pullAlt_pullAlt_symm]
  simp

theorem dm_key_A (A : E7 ≃L[ℝ] E7) (ξ : E7 →L[ℝ] ℝ) (hξ : ξ ≠ 0) (u : Alt 3)
    (h1 : csymAlt3 (ξ.smulRight u) = 0)
    (h3 : csymVec1 (fun i => csymGc (pullAlt (A : E7 →L[ℝ] E7) stdPhi)
      (csymAlt4 (ξ.smulRight (starφ (pullAlt (A : E7 →L[ℝ] E7) stdPhi) three_add_four u))) 0 0 i) = 0) :
    opTφ (pullAlt (A : E7 →L[ℝ] E7) stdPhi) u = u := by
  set Ac : E7 →L[ℝ] E7 := (A : E7 →L[ℝ] E7) with hAc
  set u₀ : Alt 3 := pullAlt (A.symm : E7 →L[ℝ] E7) u with hu₀
  have hu : u = pullAlt Ac u₀ := (pullAlt_pullAlt_symm A u).symm
  set ξ₀ : E7 →L[ℝ] ℝ := ξ.comp (A.symm : E7 →L[ℝ] E7) with hξ₀
  set Z₀ : E7 := (InnerProductSpace.toDual ℝ E7).symm ξ₀ with hZ₀
  have hξZ : innerSL ℝ Z₀ = ξ₀ := (InnerProductSpace.toDual ℝ E7).apply_symm_apply ξ₀
  have hξ₀ne : Z₀ ≠ 0 := by
    intro h0
    apply hξ
    have : ξ₀ = 0 := by rw [← hξZ, h0]; simp
    ext v
    have := congrArg (fun f : E7 →L[ℝ] ℝ => f (Ac v)) this
    simpa [hξ₀, hAc] using this
  have hpos : IsPositive stdPhi := fac_stdPhi_pos
  have hinj : ∀ {k : ℕ} (a b : Alt k), pullAlt Ac a = pullAlt Ac b → a = b := by
    intro k a b hab
    have := congrArg (pullAlt (A.symm : E7 →L[ℝ] E7)) hab
    rwa [pullAlt_symm_pullAlt, pullAlt_symm_pullAlt] at this
  -- first component
  have e1 : csymAlt3 (ξ.smulRight u) = pullAlt Ac (csymAlt3 (ξ₀.smulRight u₀)) := by
    rw [dm_smulRight_pull A ξ u]
    exact fac_alt_pull (n := 3) Ac _
  have hw3 : wedgeCovector Z₀ 3 u₀ = 0 := by
    have h' : pullAlt Ac (csymAlt3 (ξ₀.smulRight u₀)) = pullAlt Ac 0 := by
      rw [← e1, h1]
      ext v
      simp [pullAlt_apply]
    have := hinj _ _ h'
    rw [← this, csymAlt3, ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, ← hξZ,
      alternatizeUncurryFin_innerSL_smulRight]
  -- star
  have es : starφ (pullAlt Ac stdPhi) three_add_four u =
      pullAlt Ac (o7.formHodgeStar three_add_four u₀) := by
    rw [hu, csn_starφ_pullAlt hpos A, sb_starφ]
  rw [es] at h3
  have e3 : csymAlt4 (ξ.smulRight (pullAlt Ac (o7.formHodgeStar three_add_four u₀))) =
      pullAlt Ac (wedgeCovector Z₀ 4 (o7.formHodgeStar three_add_four u₀)) := by
    rw [dm_smulRight_pull A ξ, pullAlt_symm_pullAlt]
    refine (fac_alt_pull (n := 4) Ac ((ξ.comp (A.symm : E7 →L[ℝ] E7)).smulRight
      (o7.formHodgeStar three_add_four u₀))).trans ?_
    congr 1
    rw [ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
      show ξ.comp (A.symm : E7 →L[ℝ] E7) = innerSL ℝ Z₀ from hξZ.symm,
      alternatizeUncurryFin_innerSL_smulRight]
  rw [e3] at h3
  set κ : Alt 2 := -(o7.formHodgeStar five_add_two (wedgeCovector Z₀ 4 (o7.formHodgeStar three_add_four u₀)))
    with hκ
  have hG : ∀ i, facEll stdPhi κ (Ac (E7.e i)) = 0 := by
    intro i
    have := dm_vec1_zero _ h3 i
    rw [fac_gc_pull hpos A] at this
    have e : -(csymS2 stdPhi (wedgeCovector Z₀ 4 (o7.formHodgeStar three_add_four u₀))) = κ := by
      rw [csymS2_apply, sb_starφ]
    rw [e] at this
    exact this
  have hall : ∀ Z, facEll stdPhi κ Z = 0 := by
    intro Z
    have hZ := E7.eq_sum_e (A.symm Z)
    have : Z = ∑ i, E7.coord i (A.symm Z) • Ac (E7.e i) := by
      conv_lhs => rw [← A.apply_symm_apply Z, hZ]
      simp [hAc, _root_.map_sum, map_smul]
    rw [this]
    simp only [_root_.map_sum, map_smul, hG, smul_zero, Finset.sum_const_zero]
  have hmain := hall Z₀
  have hmain' : altInner2 (phi0.curryLeft Z₀) κ = 0 := by
    have := hmain
    simp only [facEll, LinearMap.coe_mk, AddHom.coe_mk, sb_inner2φ] at this
    rwa [stdPhi_eq_phi0] at this
  rw [hκ, dm_model Z₀ u₀ hw3] at hmain'
  have hnorm : 0 < ‖Z₀‖ ^ 2 := by positivity
  have hlam : altInner3 u₀ phi0 = 0 := by
    have : ‖Z₀‖ ^ 2 * altInner3 u₀ phi0 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hnorm.ne'
    · exact h
  have hpi : pi1 u₀ = 0 := by simp [pi1, hlam]
  have hT : opT u₀ = u₀ := by simp [opT, hpi]
  conv_lhs => rw [hu]
  rw [csn_opTφ_pullAlt hpos A, sb_opTφ, hT]
  exact hu.symm


/-- General positive `w` (frame transport of `dm_key_A`). -/
theorem dm_key (w : Alt 3) (hw : IsPositive w) (ξ : E7 →L[ℝ] ℝ) (hξ : ξ ≠ 0) (u : Alt 3)
    (h1 : csymAlt3 (ξ.smulRight u) = 0)
    (h3 : csymVec1 (fun i => csymGc w (csymAlt4 (ξ.smulRight (starφ w three_add_four u))) 0 0 i) = 0) :
    opTφ w u = u := by
  have hspec := frame_spec hw
  have := dm_key_A (frame w) ξ hξ u h1 (by rw [← hspec]; exact h3)
  rwa [← hspec] at this

end Existence

namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum)

/-- **Injectivity of the stacked manifold symbol of `𝒟 = (P, dP, 𝔤*)`** (the hypothesis of `dLocalReg`):
`𝒟` and `𝒟_𝖳` differ by `𝖳`, which is the identity on the kernel of the first and third component. -/
theorem d_hinj (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ) (hξ : ξ ≠ 0)
    (u : FormBundle D.toSevenManifold 3 x) (h1 : dSymb D 3 x ξ u = 0)
    (h2 : (-D.τ₀) • dSymb D 4 x ξ (dThetaL D x u) = 0)
    (h3 : sdoG2 D x (dSymb D 4 x ξ (starL D x u)) = 0) : u = 0 := by
  have e1 := bridge_dSymb_eq D 3 x ξ u
  have e3 := bridge_dSymb_eq D 4 x ξ (starL D x u)
  have hS : starL D x u = starφ (D.φ x) three_add_four u := rfl
  have key := (bridge_sdoG2_eq D x (dSymb D 4 x ξ (starL D x u))).symm.trans h3
  have hT : opTL D x u = u := by
    show opTφ (D.φ x) u = u
    refine dm_key (D.φ x) (D.positive x) ξ hξ u (e1.symm.trans h1) ?_
    have e3' : csymAlt4 (ξ.smulRight (starL D x u)) = dSymb D 4 x ξ (starL D x u) := e3.symm
    rw [← hS]
    exact (congrArg (fun c : Alt 5 => csymVec1 (fun i => csymGc (D.φ x) c 0 0 i)) e3').trans key
  refine dt_hinj D x ξ hξ u h1 h2 ?_
  rw [hT]
  exact h3

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
