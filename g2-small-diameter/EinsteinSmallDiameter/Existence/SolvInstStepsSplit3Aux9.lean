import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux7
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux1

/-!
# Helpers (9): the shared weak equation on `E`, and the core of `step3_reg`

* `rat44_adj`, `aZ`, `A2_adj_smooth`, `hatA2_adj`: the pointwise `g_φ`-adjoint of `A₂ = -ι_·T₁`-map applied to
  `Z♭` is the smooth 4-form `a_Z = ⋆_φ (ι_Z T₁)` (`wedge_curry_zero`, `topRatio_wedge_eq_inner3φ`);
* `hatA1`, `hatA2`: `L²_φ` extensions of the pointwise maps `sdoA1`, `sdoA2` (`exists_hatA`);
* `weakE_core`: for `(ζ, g)` with `g = dζ` weakly, `⟪⋆(g - τ₀Θ'ζ), 𝔤Z⟫ = ⟪Â₁ζ + Â₂g, Z♭⟫`;
* `reg_core`: the glue of `step3_reg` (uses `gg_reg`, `dRegW`, `d4_codiff`).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpE

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

theorem e_wedge_comm_even {k l : ℕ} (hkl : (-1 : ℝ) ^ (k * l) = 1) (a : Alt k) (b : Alt l)
    (v : Fin (k + l) → E7) :
    (ContinuousAlternatingMap.wedge a b) v =
      (ContinuousAlternatingMap.wedge b a) (v ∘ Fin.cast (Nat.add_comm l k)) := by
  have h := ContinuousAlternatingMap.wedge_comm a b v
  rw [hkl, one_smul] at h
  exact h

theorem e_cast_test (v : Fin 7 → E7) :
    ∀ W : Alt (3 + 4), W (v ∘ Fin.cast (Nat.add_comm 3 4)) = W v := fun _ => rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem e_wedge_comm43 (a : Alt 4) (b : Alt 3) :
    (ContinuousAlternatingMap.wedge (k := 4) (l := 3) a b : Alt 7) =
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) b a : Alt 7) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h := e_wedge_comm_even (k := 4) (l := 3) (by norm_num) a b v
  exact h.trans (e_cast_test v (ContinuousAlternatingMap.wedge (k := 3) (l := 4) b a))

set_option maxRecDepth 200000 in
theorem rat44_adj (w : Alt 3) (T β : Alt 4) (Z : E7) :
    ((-sdoRatA44 w T : Alt 4 →L[ℝ] Alt 1) β) (fun _ => Z) =
      innerKφ w β (starφ w three_add_four (T.curryLeft Z)) := by
  have h1 : ((-sdoRatA44 w T : Alt 4 →L[ℝ] Alt 1) β) (fun _ => Z) =
      -(sdoF44 w β T Z) := by
    have e0 : ((-sdoRatA44 w T : Alt 4 →L[ℝ] Alt 1) β) = -(sdoRatA44 w T β) := rfl
    rw [e0, ContinuousAlternatingMap.neg_apply, sdoRatA44_apply]
    rw [sdo_basisForm_apply _ (sdoF44_add_Z w β T)
      (sdoF44_smul_Z w β T)]
  rw [h1]
  have h2 : sdoF44 w β T Z =
      topRatio w (ContinuousAlternatingMap.wedge (β.curryLeft Z) T : Alt 7) := by
    unfold sdoF44
    rw [sdoCLL_apply]
    congr 1
  have h3 := SolvJetAux.wedge_curry_zero β T Z
  have h4 : topRatio w (ContinuousAlternatingMap.wedge (β.curryLeft Z) T : Alt 7) =
      -topRatio w (ContinuousAlternatingMap.wedge β (T.curryLeft Z) : Alt 7) := by
    have := congrArg (topRatio w) h3
    rw [sdo_topRatio_add] at this
    have h0 : topRatio w (0 : Alt 7) = 0 := by simp [topRatio]
    linarith
  have h5 : topRatio w (ContinuousAlternatingMap.wedge (k := 4) (l := 3) β (T.curryLeft Z) : Alt 7) =
      inner3φ w (T.curryLeft Z) (starφ w Models.four_add_three β) := by
    rw [e_wedge_comm43]
    exact SolvJetAux.topRatio_wedge_eq_inner3φ (four_add_three := Models.four_add_three) w _ _
  rw [h2, h4, neg_neg, h5, grpD_inner3_eq]
  have h6 := grpD_innerKφ_star w (k := 4) (l := 3) Models.four_add_three β
    (starφ w three_add_four (T.curryLeft Z))
  rw [grpD_star_star] at h6
  rw [← h6, L2FormsAux.innerKφ_comm]


section AZ
variable {D : G2Datum}

/-- The smooth 4-form `a_Z = ⋆_φ (ι_Z T₁)`: the pointwise `g_φ`-adjoint of `A₂` applied to `Z♭`. -/
noncomputable def aZ (D : G2Datum) (Z : (x : D.M) → TangentSpace 𝓘₇ x) :
    TauCeti.RoughForm 𝓘₇ D.M ℝ 4 :=
  fun x => starφ (D.φ x) three_add_four (atPoint (k := 3) (TauCeti.RoughForm.interior Z D.T₁) x)

theorem isSmooth_aZ (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (aZ D Z) :=
  SolvOpsAux.isSmoothForm_starLg D (a := 3) (b := 4) (by norm_num) _
    ((SolvOpsAux.sdo_T₁_smooth D).interior hZ)

set_option maxRecDepth 200000 in
/-- On smooth 4-forms `⟪A₂ g, Z♭⟫ = ⟪g, a_Z⟫` (in `L²_φ`). -/
theorem A2_adj_smooth (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z)
    (g : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (hg : TauCeti.IsSmoothForm 𝓘₇ ∞ g) :
    ⟪smL D 1 (fun x => SolvOpsAux.sdoA2 D x (g x)), smL D 1 (flatφ D.φ Z)⟫ = ⟪smL D 4 g, smL D 4 (aZ D Z)⟫ := by
  rw [grpD_inner_one_flat _ (SolvOpsAux.sdoA2_smooth D g hg) Z hZ, inner_smL D _ _ hg (isSmooth_aZ Z hZ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hv : (![Z z.ofWithMetric] : Fin 1 → E7) = fun _ => Z z.ofWithMetric := by
    funext i; fin_cases i; rfl
  have key := rat44_adj (D.φ z.ofWithMetric) (D.T₁ z.ofWithMetric)
    (atPoint (k := 4) g z.ofWithMetric) (Z z.ofWithMetric)
  show ((SolvOpsAux.sdoA2 D z.ofWithMetric (atPoint (k := 4) g z.ofWithMetric)) ![Z z.ofWithMetric]) = _
  exact (congrArg (fun v => (SolvOpsAux.sdoA2 D z.ofWithMetric (atPoint (k := 4) g z.ofWithMetric)) v)
    hv).trans key


/-- Density induction in `L²_φ(Λᵏ)`: a closed property of classes that holds on smooth classes holds
everywhere. -/
theorem l2_induction {k : ℕ} {P : L2F D k → Prop} (hP : IsClosed {u | P u})
    (h : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w → P (smL D k w))
    (u : L2F D k) : P u := by
  have hcl : IsClosed {x : HF D.toSevenManifold k 0 | P (toL2 D k x)} :=
    hP.preimage (toL2 D k).continuous
  have hall : ∀ x : HF D.toSevenManifold k 0, P (toL2 D k x) := fun x => by
    refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold k 0 x)
    rintro _ ⟨α, hα, rfl⟩
    exact h α hα
  have := hall ((toL2 D k).symm u)
  simpa using this

theorem smL_sub {k : ℕ} (A B : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hA : TauCeti.IsSmoothForm 𝓘₇ ∞ A) (hB : TauCeti.IsSmoothForm 𝓘₇ ∞ B) :
    smL D k (fun x => A x - B x) = smL D k A - smL D k B := by
  have h1 : (fun x => A x - B x) = fun x => A x + ((-1 : ℝ) • B) x := by
    funext x
    simp only [Pi.smul_apply, sub_eq_add_neg]
    exact congrArg (A x + ·) (neg_one_smul ℝ (B x)).symm
  have h2 : TauCeti.IsSmoothForm 𝓘₇ ∞ ((-1 : ℝ) • B) := hB.smul _
  have h3 := SolvOpsAux.smH_add D.toSevenManifold 0 A ((-1 : ℝ) • B) hA h2
  have h4 := SolvOpsAux.smH_smul D.toSevenManifold 0 (-1 : ℝ) B hB
  have h5 : smH D.toSevenManifold k 0 ((-1 : ℝ) • B) = (-1 : ℝ) • smH D.toSevenManifold k 0 B := h4
  show toL2 D k (smH D.toSevenManifold k 0 (fun x => A x - B x)) = _
  rw [h1]
  show toL2 D k (smH D.toSevenManifold k 0 (fun x => A x + ((-1 : ℝ) • B) x)) = _
  rw [h3, h5, map_add, map_smul]
  show _ = toL2 D k (smH D.toSevenManifold k 0 A) - toL2 D k (smH D.toSevenManifold k 0 B)
  simp [sub_eq_add_neg]

theorem smL_add {k : ℕ} (A B : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hA : TauCeti.IsSmoothForm 𝓘₇ ∞ A) (hB : TauCeti.IsSmoothForm 𝓘₇ ∞ B) :
    smL D k (fun x => A x + B x) = smL D k A + smL D k B := by
  show toL2 D k (smH D.toSevenManifold k 0 (fun x => A x + B x)) = _
  rw [SolvOpsAux.smH_add D.toSevenManifold 0 A B hA hB, map_add]

/-- The `L²_φ` extensions `Â₁ : L²(Λ³) → L²(Λ¹)`, `Â₂ : L²(Λ⁴) → L²(Λ¹)` of the pointwise bundle maps
`sdoA1`, `sdoA2` (`𝔞 = A₁ η + A₂ dη`). -/
theorem exists_hatA : ∃ (A1 : L2F D 3 →L[ℝ] L2F D 1) (A2 : L2F D 4 →L[ℝ] L2F D 1),
    (∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      A1 (smL D 3 w) = smL D 1 (fun x => SolvOpsAux.sdoA1 D x (w x))) ∧
    (∀ g : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ g →
      A2 (smL D 4 g) = smL D 1 (fun x => SolvOpsAux.sdoA2 D x (g x))) := by
  obtain ⟨T1, hT1⟩ := SolvOpsAux.exists_clm_form (D := D.toSevenManifold)
    (SolvOpsAux.isWeakOp_pt (SolvOpsAux.smoothHom_form (SolvOpsAux.sdoA1 D)
      (SolvOpsAux.sdoA1_smooth D))) (s := 0) (s' := 0) (by norm_num)
  obtain ⟨T2, hT2⟩ := SolvOpsAux.exists_clm_form (D := D.toSevenManifold)
    (SolvOpsAux.isWeakOp_pt (SolvOpsAux.smoothHom_form (SolvOpsAux.sdoA2 D)
      (SolvOpsAux.sdoA2_smooth D))) (s := 0) (s' := 0) (by norm_num)
  refine ⟨((toL2 D 1 : HF D.toSevenManifold 1 0 →L[ℝ] L2F D 1).comp T1).comp
      ((toL2 D 3).symm : L2F D 3 →L[ℝ] HF D.toSevenManifold 3 0),
    ((toL2 D 1 : HF D.toSevenManifold 1 0 →L[ℝ] L2F D 1).comp T2).comp
      ((toL2 D 4).symm : L2F D 4 →L[ℝ] HF D.toSevenManifold 4 0), fun w hw => ?_, fun g hg => ?_⟩
  · show toL2 D 1 (T1 ((toL2 D 3).symm (toL2 D 3 (smH D.toSevenManifold 3 0 w)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, hT1 w hw]
  · show toL2 D 1 (T2 ((toL2 D 4).symm (toL2 D 4 (smH D.toSevenManifold 4 0 g)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, hT2 g hg]

/-- `Â₁`. -/
noncomputable def hatA1 (D : G2Datum) : L2F D 3 →L[ℝ] L2F D 1 := (exists_hatA (D := D)).choose
/-- `Â₂`. -/
noncomputable def hatA2 (D : G2Datum) : L2F D 4 →L[ℝ] L2F D 1 := (exists_hatA (D := D)).choose_spec.choose

theorem hatA1_sm (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    hatA1 D (smL D 3 w) = smL D 1 (fun x => SolvOpsAux.sdoA1 D x (w x)) :=
  (exists_hatA (D := D)).choose_spec.choose_spec.1 w hw

theorem hatA2_sm (g : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (hg : TauCeti.IsSmoothForm 𝓘₇ ∞ g) :
    hatA2 D (smL D 4 g) = smL D 1 (fun x => SolvOpsAux.sdoA2 D x (g x)) :=
  (exists_hatA (D := D)).choose_spec.choose_spec.2 g hg

/-- `⟪Â₂ g, Z♭⟫ = ⟪g, a_Z⟫` on all of `L²`. -/
theorem hatA2_adj (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z)
    (g : L2F D 4) :
    ⟪hatA2 D g, smL D 1 (flatφ D.φ Z)⟫ = ⟪g, smL D 4 (aZ D Z)⟫ := by
  refine l2_induction (P := fun g => ⟪hatA2 D g, smL D 1 (flatφ D.φ Z)⟫ = ⟪g, smL D 4 (aZ D Z)⟫)
    (isClosed_eq (((hatA2 D).continuous).inner continuous_const)
      (continuous_id.inner continuous_const)) (fun w hw => ?_) g
  show ⟪hatA2 D (smL D 4 w), _⟫ = _
  rw [hatA2_sm w hw]
  exact A2_adj_smooth Z hZ w hw


theorem isSmooth_sub {k : ℕ} (A B : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hA : TauCeti.IsSmoothForm 𝓘₇ ∞ A) (hB : TauCeti.IsSmoothForm 𝓘₇ ∞ B) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => A x - B x : TauCeti.RoughForm 𝓘₇ D.M ℝ k) := by
  have h1 : (fun x => A x - B x : TauCeti.RoughForm 𝓘₇ D.M ℝ k) = fun x => A x + ((-1 : ℝ) • B) x := by
    funext x
    simp only [Pi.smul_apply, sub_eq_add_neg]
    exact congrArg (A x + ·) (neg_one_smul ℝ (B x)).symm
  rw [h1]
  exact hA.add (hB.smul _)

/-- The smooth identity `⟪⋆Pw, 𝔤Z⟫ = ⟪𝔞(w), Z♭⟫` (the core of `grpD_key_P`). -/
theorem key_P_smooth (S : L2F D 4 →L[ℝ] L2F D 3)
    (hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)))
    (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w)
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    ⟪S (smL D 4 (D.P w)), smL D 3 (D.gaugeMap Z)⟫ =
      ⟪smL D 1 (aForm D w), smL D 1 (flatφ D.φ Z)⟫ := by
  have hP := isSmoothForm_P w hw
  rw [grpD_inner_star_gauge S hS _ hP Z hZ, grpD_inner_one_flat _ (grpD_smooth_aForm w hw) Z hZ]
  have h1 := integral_noether D (D.P w) hP Z hZ
  rw [noether_P D w hw] at h1
  have h2 : (∫ z, (((D.τ₀⁻¹ • aForm D w) z.ofWithMetric) ![Z z.ofWithMetric]) ∂Models.normVol D) =
      D.τ₀⁻¹ * ∫ z, (aForm D w z.ofWithMetric) ![Z z.ofWithMetric] ∂Models.normVol D := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    rfl
  rw [h2] at h1
  exact (mul_left_cancel₀ (inv_ne_zero D.τ₀_ne) h1).symm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **The shared weak equation** (on `E`). If `g = dζ` weakly (`ζ ∈ L²(Λ³)`,
`g ∈ L²(Λ⁴)`), then for every smooth `Z`:
`⟪⋆(g - τ₀Θ'ζ), 𝔤Z⟫ = ⟪Â₁ζ + Â₂g, Z♭⟫`. -/
theorem weakE_core (ζ : L2F D 3) (g : L2F D 4)
    (hE : ∀ χ χ', IsCodiffK D 3 χ χ' → ⟪g, smL D 4 χ⟫ = ⟪ζ, smL D 3 χ'⟫)
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    ⟪starL2F D (g - D.τ₀ • thetaL2F D ζ), smL D 3 (D.gaugeMap Z)⟫ =
      ⟪hatA1 D ζ + hatA2 D g, smL D 1 (flatφ D.φ Z)⟫ := by
  have hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      starL2F D (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)) :=
    (exists_starL2F D).choose_spec.1
  have hSn : ∀ u, ‖starL2F D u‖ = ‖u‖ := (exists_starL2F D).choose_spec.2
  have hSi : ∀ u v, ⟪starL2F D u, starL2F D v⟫ = ⟪u, v⟫ := by
    intro u v
    let Si : L2F D 4 →ₗᵢ[ℝ] L2F D 3 := { (starL2F D).toLinearMap with norm_map' := hSn }
    exact Si.inner_map_map u v
  set u : L2F D 3 := smL D 3 (D.gaugeMap Z) with hu
  set Zb : L2F D 1 := smL D 1 (flatφ D.φ Z) with hZb
  let χ0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 := fun x => starφ (D.φ x) three_add_four (D.gaugeMap Z x)
  have hχ0 : TauCeti.IsSmoothForm 𝓘₇ ∞ χ0 :=
    SolvOpsAux.isSmoothForm_starLg D (a := 3) (b := 4) (by norm_num) _ (grpD_smooth_gaugeMap Z hZ)
  have hSχ0 : starL2F D (smL D 4 χ0) = u := by
    rw [hS _ hχ0]
    exact congrArg (smL D 3) (funext fun x => grpD_star_star (D.φ x) (D.gaugeMap Z x))
  have F1 : ∀ v, ⟪starL2F D v, u⟫ = ⟪v, smL D 4 χ0⟫ := by
    intro v; rw [← hSχ0, hSi]
  have haz := isSmooth_aZ Z hZ
  let χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 := fun x => χ0 x - aZ D Z x
  have hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ := isSmooth_sub _ _ hχ0 haz
  obtain ⟨χ', hχ'sm, hχ'⟩ := exists_codiff_aux D χ hχ
  have hgχ := hE χ χ' ⟨hχ, hχ'sm, hχ'⟩
  have hχχ : smL D 4 χ0 = smL D 4 χ + smL D 4 (aZ D Z) := by
    rw [show smL D 4 χ = smL D 4 χ0 - smL D 4 (aZ D Z) from smL_sub _ _ hχ0 haz]; abel
  have hC : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      ⟪smL D 3 w, smL D 3 χ'⟫ = D.τ₀ * ⟪starL2F D (thetaL2F D (smL D 3 w)), u⟫ +
        ⟪hatA1 D (smL D 3 w), Zb⟫ := by
    intro w hw
    have hdw := SolvOpsAux.isSmoothForm_mextDeriv' (D := D.toSevenManifold) hw
    have e1 := hχ' w hw
    rw [← e1, show smL D 4 χ = smL D 4 χ0 - smL D 4 (aZ D Z) from smL_sub _ _ hχ0 haz, inner_sub_right,
      ← hatA2_adj Z hZ, ← F1]
    have hA2d : hatA2 D (smL D 4 (TauCeti.mextDeriv w)) =
        smL D 1 (fun x => SolvOpsAux.sdoA2 D x (TauCeti.mextDeriv w x)) := hatA2_sm _ hdw
    have haf : smL D 1 (aForm D w) = hatA1 D (smL D 3 w) + hatA2 D (smL D 4 (TauCeti.mextDeriv w)) := by
      have hs1 := SolvOpsAux.sdoA1_smooth D w hw
      have hs2 := SolvOpsAux.sdoA2_smooth D _ hdw
      have h1 := smL_add (D := D) _ _ hs1 hs2
      have e : aForm D w = fun x => (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from
          fun x => SolvOpsAux.sdoA1 D x (w x)) x +
          (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from
          fun x => SolvOpsAux.sdoA2 D x (TauCeti.mextDeriv w x)) x :=
        funext fun x => SolvOpsAux.sdo_aForm_eq D w x
      rw [e, h1, hA2d, hatA1_sm w hw]
    have hk := key_P_smooth (starL2F D) hS w hw Z hZ
    rw [haf] at hk
    have hdecomp := P_add_theta_smooth w hw
    have hS_dw : starL2F D (smL D 4 (TauCeti.mextDeriv w)) =
        starL2F D (smL D 4 (D.P w)) + D.τ₀ • starL2F D (thetaL2F D (smL D 3 w)) := by
      rw [← hdecomp, map_add, map_smul]
    rw [hS_dw, inner_add_left, real_inner_smul_left, hk, inner_add_left]
    ring
  have hext : ∀ ζ' : L2F D 3, ⟪ζ', smL D 3 χ'⟫ = D.τ₀ * ⟪starL2F D (thetaL2F D ζ'), u⟫ +
      ⟪hatA1 D ζ', Zb⟫ := by
    intro ζ'
    refine l2_induction (P := fun ζ' => ⟪ζ', smL D 3 χ'⟫ = D.τ₀ * ⟪starL2F D (thetaL2F D ζ'), u⟫ +
      ⟪hatA1 D ζ', Zb⟫) ?_ (fun w hw => hC w hw) ζ'
    exact isClosed_eq (continuous_id.inner continuous_const)
      ((continuous_const.mul (((starL2F D).continuous.comp (thetaL2F D).continuous).inner
        continuous_const)).add ((hatA1 D).continuous.inner continuous_const))
  rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left, F1 g, hχχ, inner_add_right, hgχ,
    hext ζ, ← hatA2_adj Z hZ, inner_add_left]
  ring

end AZ

section Reg
variable {D : G2Datum} (O : SolvOps D)

set_option maxRecDepth 200000 in
/-- **Core of `step3_reg`.** If `ζ ∈ 𝒮²`, `g = dζ` weakly, and `Π ⋆(g - τ₀Θ'ζ) = ⋆f` for some `f` with
`df = g'` (an element of `𝒴`), then `ζ` is the class of an `H¹` form `η` with `𝔤*η = 0`. -/
theorem reg_core (ζ : L2F D 3) (g : L2F D 4) (hζS : ζ ∈ Sig D)
    (hE : ∀ χ χ', IsCodiffK D 3 χ χ' → ⟪g, smL D 4 χ⟫ = ⟪ζ, smL D 3 χ'⟫)
    (f : HF D.toSevenManifold 4 0) (g' : HF D.toSevenManifold 5 0) (hfg : O.d4 f = incl5 g')
    (hPi : ((Sig D).orthogonalProjectionOnto (starL2F D (g - D.τ₀ • thetaL2F D ζ)) : L2F D 3) =
      starL2F D (toL2 D 4 f)) :
    ∃ η : HF D.toSevenManifold 3 1, O.gauge η = 0 ∧
      toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η) = ζ := by
  have hSn : ∀ u, ‖starL2F D u‖ = ‖u‖ := (exists_starL2F D).choose_spec.2
  set x0 : L2F D 3 := starL2F D (g - D.τ₀ • thetaL2F D ζ) with hx0
  obtain ⟨W, hW⟩ := exists_gdecomp O x0
  have hweak : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ =
        ⟪toL2 D 1 ((toL2 D 1).symm (hatA1 D ζ + hatA2 D g)), smL D 1 (flatφ D.φ Z)⟫ := by
    intro Z hZ
    have h1 : ⟪x0 - toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ = 0 := hW Z hZ
    rw [inner_sub_left, sub_eq_zero] at h1
    rw [ContinuousLinearEquiv.apply_symm_apply, ← h1]
    exact weakE_core ζ g hE Z hZ
  obtain ⟨h12, W₂, hW₂⟩ := gg_reg O W _ hweak
  set ρ : L2F D 3 := toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num)
    (O.gmap2 W₂)) with hρ
  have hρo : ρ ∈ (Sig D)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    exact orth_gmap2 O W₂ v hv
  have hρW : ρ = toL2 D 3 (O.gmap W) := by
    rw [hρ, incl_gmap2, hW₂]
  have hσ : x0 - ρ ∈ Sig D := by rw [hρW]; exact hW
  have hsplit : x0 = (x0 - ρ) + ρ := by abel
  have hPi' : ((Sig D).orthogonalProjectionOnto x0 : L2F D 3) = x0 - ρ := by
    have h2 : (Sig D).orthogonalProjectionOnto x0 = ⟨x0 - ρ, hσ⟩ := by
      conv_lhs => rw [hsplit]
      rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Sig D) ⟨_, hσ⟩,
        (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 hρo, add_zero]
    rw [h2]
  -- the `H¹` 4-form `h = ⋆𝔤W₂`
  set h : HF D.toSevenManifold 4 1 := O.star31 (O.gmap2 W₂) with hh
  have hSh : starL2F D (toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) h)) = ρ :=
    star_star_H1 O _
  have hx0f : x0 = starL2F D (toL2 D 4 f) + ρ := by
    have := hPi'.symm.trans hPi
    rw [sub_eq_iff_eq_add] at this
    exact this
  have hgsum : g - D.τ₀ • thetaL2F D ζ = toL2 D 4 f +
      toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) h) := by
    let Si : L2F D 4 →ₗᵢ[ℝ] L2F D 3 := { (starL2F D).toLinearMap with norm_map' := hSn }
    refine Si.injective ?_
    show starL2F D _ = starL2F D _
    rw [map_add, hSh, ← hx0f]
  -- regularity via `dRegW`
  have hd41 := (exists_d41 O).choose_spec h
  have hreg := dRegW D (thetaL2F D) (fun w hw => (exists_thetaL2F D).choose_spec w hw) ζ g
    (toL2 D 5 (g' + d41 O h)) hE (fun χ χ' hC => by
      rw [hgsum, inner_add_left, map_add, inner_add_left]
      rw [d4_codiff O f g' hfg χ χ' hC,
        d4_codiff O ((formSCP D.toSevenManifold 4).inclusion (by norm_num) h) (d41 O h) hd41 χ χ' hC])
    (fun Z hZ => hζS Z hZ)
  obtain ⟨hle, η, hη⟩ := hreg
  refine ⟨η, ?_, ?_⟩
  · have h0 : toL2 D 1 (O.gauge η) = 0 := by
      refine grpD_eq_zero_of_flat _ (fun Z hZ => ?_)
      rw [← gauge_adj_H1 O η Z hZ, hη]
      simpa using hζS Z hZ
    exact (toL2 D 1).injective (h0.trans (map_zero _).symm)
  · rw [hη]; simp

end Reg

end GrpE
end Existence
end EinsteinSmallDiameter
