import EinsteinSmallDiameter.Existence.SolvInstPiTAux4

/-!
# `exists_PiT`, auxiliary file 5: the slice change `Π_𝖳 : X_𝒮 ≃ X_𝖳` and `H²` regularity of `W^𝖳_η`

`exists_PiT_main`.  For `η ∈ X_𝒮 = ker 𝔤*`: `W_η = Sol(ι η)` (weighted Lax-Milgram solution operator on the
closed range of `𝔤`), `W_η ∈ H²` by the order-2 theorem `GGR.gg_reg_gen` with `S = 𝖳`, `Π_𝖳 η = η - 𝔤W_η`.
Injectivity from `⟪η, 𝔤W⟫ = 0` on `ker 𝔤*`; surjectivity from the unweighted decomposition (`grpD_gdecomp`,
`gg_reg`) and uniqueness of the weighted projection.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace PiT

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open G2 E7 L2FormsAux SolvOpsAux

set_option maxRecDepth 200000 in
/-- Positivity of `⟨u, 𝖳u⟩` in the metric of a positive 3-form. -/
theorem ggrT_pos (D : G2Datum) (x : D.M) (u : FormBundle D.toSevenManifold 3 x) :
    0 ≤ innerKφ (D.φ x) u (opTL D x u) ∧ (innerKφ (D.φ x) u (opTL D x u) = 0 → u = 0) := by
  have h1 := ggrT_coer (D.φ x) u
  have h0 := innerKφ_nonneg (D.φ x) u
  have e : opTL D x u = opTφ (D.φ x) u := rfl
  rw [e]
  refine ⟨by linarith, fun h => ?_⟩
  by_contra hu
  have hp := L2FormsAux.innerKφ_pos (D.positive x) hu
  linarith

variable {D : G2Datum} (O : SolvOps D)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 200000 in
theorem exists_PiT_main :
    ∃ (Φ : XH O ≃L[ℝ] XTH O) (WT : XH O →L[ℝ] HVF D.toSevenManifold 2),
      ∀ x, XTH.val O (Φ x) = XH.val O x - O.gmap2 (WT x) := by
  obtain ⟨TL, hTL, hsymm, hcoer⟩ := ggrT_exists D
  obtain ⟨hker, hcl⟩ := grpD_T_props O
  obtain ⟨Sol, hSol⟩ := ggr_exists_solT (grpD_T O) hker hcl TL hsymm (2 / 9) (by norm_num) hcoer
  let ι3 : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 3 := (toL2 D 3 : _ →L[ℝ] L2F D 3).comp
    ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1))
  let ζL : XH O →L[ℝ] L2F D 3 := ι3.comp (XH.valL O)
  let W1 : XH O →L[ℝ] HVF D.toSevenManifold 1 := Sol.comp ζL
  have hW1 : ∀ x r, r ∈ (grpD_T O).range → ⟪TL (ζL x - grpD_T O (W1 x)), r⟫ = 0 :=
    fun x r hr => hSol (ζL x) r hr
  have hrange : ∀ (Z : (x : D.M) → TangentSpace 𝓘₇ x), SmoothVF D.toSevenManifold Z →
      smL D 3 (D.gaugeMap Z) ∈ (grpD_T O).range := fun Z hZ =>
    ⟨smV D.toSevenManifold 1 Z, grpD_T_smV O Z hZ⟩
  have hsmooth := fun (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) =>
    grpD_smooth_gaugeMap Z hZ
  -- regularity of `W1 x`
  have hreg : ∀ x, RegV 2 (W1 x) := by
    intro x
    refine GGR.gg_reg_gen O (opTL D) (smoothHom_form (D := D.toSevenManifold) (opTL D)
      (isSmoothForm_opTL D)) (fun y u => ggrT_pos D y u) (W1 x) (O.gaugeT (XH.val O x)) ?_
    intro Z hZ
    have e1 := hW1 x _ (hrange Z hZ)
    rw [map_sub, inner_sub_left, sub_eq_zero] at e1
    have e2 := gaugeT_adj_H1 O TL hTL (XH.val O x) Z hZ
    have e3 : ⟪toL2 D 3 (O.gmap (W1 x)), smL D 3 (fun y => opTL D y (D.gaugeMap Z y))⟫ =
        ⟪TL (grpD_T O (W1 x)), smL D 3 (D.gaugeMap Z)⟫ := by
      rw [hsymm, hTL _ (hsmooth Z hZ)]
      rfl
    rw [e3, ← e1]
    exact e2
  obtain ⟨WT, hWT⟩ := ggr_lift_H2 W1 hreg
  let ψ0 : XH O →L[ℝ] HF D.toSevenManifold 3 1 := XH.valL O - O.gmap2.comp WT
  have hincl : ∀ x, ι3 (ψ0 x) = ζL x - grpD_T O (W1 x) := by
    intro x
    show toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num)
      (XH.val O x - O.gmap2 (WT x))) = _
    rw [map_sub, map_sub, GrpE.incl_gmap2 O, hWT x]
    rfl
  have hK2 : ∀ x, O.gaugeT (ψ0 x) = 0 := by
    intro x
    have h0 : toL2 D 1 (O.gaugeT (ψ0 x)) = 0 := by
      refine grpD_eq_zero_of_flat _ (fun Z hZ => ?_)
      rw [← gaugeT_adj_H1 O TL hTL (ψ0 x) Z hZ]
      have := hW1 x _ (hrange Z hZ)
      rw [← hincl x] at this
      exact this
    exact (toL2 D 1).map_eq_zero_iff.1 h0
  let Φ0 : XH O →L[ℝ] XTH O := ψ0.codRestrict (XTS O) (fun x => LinearMap.mem_ker.2 (hK2 x))
  have hΦ0 : ∀ x, XTH.val O (Φ0 x) = ψ0 x := fun x => rfl
  have hgauge : ∀ x : XH O, O.gauge (XH.val O x) = 0 := fun x => LinearMap.mem_ker.1 (show ↥(XS O) from x).2
  -- injectivity
  have hinj : Function.Injective Φ0 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : ψ0 x = 0 := by
      have := congrArg (XTH.val O) hx
      exact this
    have h1 : XH.val O x = O.gmap2 (WT x) := sub_eq_zero.1 h0
    have h2 : ζL x = grpD_T O (W1 x) := by
      show toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O x)) = _
      rw [h1, GrpE.incl_gmap2 O, hWT x]
      rfl
    have h3 := orth_of_gauge_zero O (XH.val O x) (hgauge x) (W1 x)
    have h4 : toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O x)) =
        grpD_T O (W1 x) := h2
    rw [h4] at h3
    have h5 : grpD_T O (W1 x) = 0 := inner_self_eq_zero.1 h3
    have h6 : (formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1) (XH.val O x) = 0 :=
      (toL2 D 3).map_eq_zero_iff.1 (h4.trans h5)
    have h7 : XH.val O x = 0 :=
      (formSCP D.toSevenManifold 3).inclusion_injective (by norm_num : (0 : ℝ) ≤ 1)
        (by rw [h6, map_zero])
    exact Subtype.ext h7
  -- surjectivity
  have hsurj : Function.Surjective Φ0 := by
    intro y
    set ξ : HF D.toSevenManifold 3 1 := XTH.val O y with hξdef
    have hξ : O.gaugeT ξ = 0 := LinearMap.mem_ker.1 (show ↥(XTS O) from y).2
    obtain ⟨W, hW⟩ := grpD_gdecomp O (toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) ξ))
    have hWreg : RegV 2 W := by
      refine gg_reg O W (O.gauge ξ) (fun Z hZ => ?_)
      have := hW Z hZ
      rw [inner_sub_left, sub_eq_zero] at this
      rw [← this]
      exact GrpE.gauge_adj_H1 O ξ Z hZ
    obtain ⟨hle, V, hV⟩ := hWreg
    have hinclV : ∀ (V' : HVF D.toSevenManifold 2),
        (formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1) (O.gmap2 V') =
          O.gmap ((vecSCP D.toSevenManifold).inclusion (by norm_num : (1 : ℝ) ≤ 2) V') :=
      fun V' => GrpE.incl_gmap2 O V'
    let η : HF D.toSevenManifold 3 1 := ξ - O.gmap2 V
    have hηL : toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η) =
        toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) ξ) - grpD_T O W := by
      show toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (ξ - O.gmap2 V)) = _
      rw [map_sub, map_sub, hinclV V, hV]
      rfl
    have hη : O.gauge η = 0 := by
      have h0 : toL2 D 1 (O.gauge η) = 0 := by
        refine grpD_eq_zero_of_flat _ (fun Z hZ => ?_)
        rw [← GrpE.gauge_adj_H1 O η Z hZ, hηL]
        exact hW Z hZ
      exact (toL2 D 1).map_eq_zero_iff.1 h0
    let x : XH O := (⟨η, LinearMap.mem_ker.2 hη⟩ : ↥(XS O))
    have hζx : ζL x = toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) ξ) -
        grpD_T O W := hηL
    -- uniqueness of the weighted projection
    have hy2 : ∀ r ∈ (grpD_T O).range, ⟪TL (ζL x - (-grpD_T O W)), r⟫ = 0 := by
      rintro r ⟨Z', rfl⟩
      rw [hζx, sub_neg_eq_add, sub_add_cancel]
      exact orth_of_gaugeT_zero O TL hTL ξ hξ Z'
    have hu : grpD_T O (W1 x) + grpD_T O W ∈ (grpD_T O).range :=
      ⟨W1 x + W, by exact map_add (grpD_T O) _ _⟩
    have hz : ⟪TL (grpD_T O (W1 x) + grpD_T O W), grpD_T O (W1 x) + grpD_T O W⟫ = 0 := by
      have a1 := hy2 _ hu
      have a2 := hW1 x _ hu
      have e : TL (grpD_T O (W1 x) + grpD_T O W) =
          TL (ζL x - (-grpD_T O W)) - TL (ζL x - grpD_T O (W1 x)) := by
        rw [← map_sub]; congr 1; abel
      rw [e, inner_sub_left, a1, a2, sub_zero]
    have hu0 : grpD_T O (W1 x) + grpD_T O W = 0 := by
      have := hcoer (grpD_T O (W1 x) + grpD_T O W)
      rw [hz] at this
      have h2 : ‖grpD_T O (W1 x) + grpD_T O W‖ ^ 2 ≤ 0 := by linarith
      have h3 : ‖grpD_T O (W1 x) + grpD_T O W‖ ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)
    have hG : O.gmap (W1 x) = -O.gmap W := by
      apply (toL2 D 3).injective
      show grpD_T O (W1 x) = toL2 D 3 (-O.gmap W)
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hu0
    have hg2 : O.gmap2 (WT x) = -O.gmap2 V := by
      apply (formSCP D.toSevenManifold 3).inclusion_injective (by norm_num : (0 : ℝ) ≤ 1)
      rw [hinclV, hWT x, map_neg, hinclV, hV]
      exact hG
    refine ⟨x, Subtype.ext ?_⟩
    show ψ0 x = ξ
    show XH.val O x - O.gmap2 (WT x) = ξ
    rw [hg2]
    show ξ - O.gmap2 V - -O.gmap2 V = ξ
    abel
  refine ⟨ContinuousLinearEquiv.ofBijective Φ0 (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj), WT, fun x => rfl⟩

end PiT
end Existence
end EinsteinSmallDiameter
