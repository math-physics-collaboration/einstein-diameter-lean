import EinsteinSmallDiameter.Existence.PackageSpaces
import EinsteinSmallDiameter.Existence.SolvInstOps
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxA2
import EinsteinSmallDiameter.Existence.SpacesIntegralsAux
import EinsteinSmallDiameter.Existence.CoreStep1Aux3
import EinsteinSmallDiameter.Existence.ChartSystemSymbolAux1
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.SpacesLeavesAux

/-!
# WP-S6: smoothness of the pointwise coefficients of the operators of `SolvInstOpsParts.lean`

Helper file of the derivations (`SolvInstOpsAux6.lean`, ...); it does not use the generic lemmas of
`SolvInstOpsAux.lean`/`SolvInstOpsAux2.lean`. Names `sdo_*`, `sdo*`.

* `sdo_isSmoothForm_comp_natural3`: triple version of `chna_isSmoothForm_comp_natural`;
* `sdo_isSmoothForm_basisForm`: the `1`-form `x ↦ basisForm (F (φ x) (a x) (b x))` of a pointwise
  function `F`, linear in the evaluation vector `Z`, natural under `GL(7)`, smooth in the forms, is
  smooth;
* `sdo_contDiffOn_topRatio`: `(w, t) ↦ topRatio w t` is smooth on positive `w`;
* the ratio forms `Z ↦ topRatio_w(ι_Z a ∧ b)` (`sdoF35`, `sdoF44`) and the gauge pieces (`sdoFG1`, `sdoFG2`),
  with their bundle maps (`sdoRatB35`, `sdoRatA35`, ..., `sdoGaugeL1`, `sdoGaugeL2`).
-/

open scoped ContDiff Manifold Topology
open Bundle Filter Set

namespace EinsteinSmallDiameter
namespace Existence
open G2 CoreStep1Aux3

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-! ### Generic: the 1-form of a linear function -/

/-- `basisForm` of a linear function is that function. -/
theorem sdo_basisForm_apply (f : E7 → ℝ) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsm : ∀ (c : ℝ) x, f (c • x) = c * f x) (v : Fin 1 → E7) : basisForm f v = f (v 0) := by
  let fl : E7 →ₗ[ℝ] ℝ := ⟨⟨f, hadd⟩, hsm⟩
  have h1 : f (v 0) = fl (v 0) := rfl
  rw [h1]
  conv_rhs => rw [E7.eq_sum_e (v 0)]
  rw [map_sum]
  simp only [basisForm, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = E7.coord i (v 0) * f (E7.e i)
  simp [ContinuousAlternatingMap.ofSubsingleton_apply_apply, mul_comm]

theorem sdo_basisForm_add (f g : E7 → ℝ) : basisForm (fun Z => f Z + g Z) = basisForm f + basisForm g := by
  simp only [basisForm, add_smul, Finset.sum_add_distrib]

theorem sdo_basisForm_smul (c : ℝ) (f : E7 → ℝ) : basisForm (fun Z => c * f Z) = c • basisForm f := by
  simp only [basisForm, Finset.smul_sum, smul_smul]

theorem sdo_basisForm_neg (f : E7 → ℝ) : basisForm (fun Z => - f Z) = - basisForm f := by
  ext v
  simp [basisForm, Finset.sum_neg_distrib]

/-- Triple version of `chna_isSmoothForm_comp_natural`. -/
theorem sdo_isSmoothForm_comp_natural3 {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] [T2Space M] {k₁ k₂ m : ℕ}
    (G : Alt 3 → Alt k₁ → Alt k₂ → Alt m) (U : Set (Alt 3 × Alt k₁ × Alt k₂)) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt k₁ × Alt k₂ => G p.1 p.2.1 p.2.2) U)
    (hUB : ∀ p ∈ U, ∀ B : E7 ≃L[ℝ] E7,
      (pullAlt (B : E7 →L[ℝ] E7) p.1, pullAlt (B : E7 →L[ℝ] E7) p.2.1,
        pullAlt (B : E7 →L[ℝ] E7) p.2.2) ∈ U)
    (hnat : ∀ p ∈ U, ∀ B : E7 ≃L[ℝ] E7,
      G (pullAlt (B : E7 →L[ℝ] E7) p.1) (pullAlt (B : E7 →L[ℝ] E7) p.2.1)
          (pullAlt (B : E7 →L[ℝ] E7) p.2.2) =
        pullAlt (B : E7 →L[ℝ] E7) (G p.1 p.2.1 p.2.2))
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (η : TauCeti.RoughForm 𝓘₇ M ℝ k₁) (κ : TauCeti.RoughForm 𝓘₇ M ℝ k₂)
    (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hκ : TauCeti.IsSmoothForm 𝓘₇ ∞ κ)
    (hp : ∀ x, (atPoint (k := 3) φ x, atPoint (k := k₁) η x, atPoint (k := k₂) κ x) ∈ U) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (ofPt fun x => G (atPoint (k := 3) φ x) (atPoint (k := k₁) η x) (atPoint (k := k₂) κ x)) := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  set e := trivializationAt E7 (TangentSpace 𝓘₇) x with he
  have hbase : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)
  have hφ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hφ) x
  have hη' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hη) x
  have hκ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hκ) x
  set rφ : M → Alt 3 := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (φ y) with hrφ
  set rη : M → Alt k₁ := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (η y) with hrη
  set rκ : M → Alt k₂ := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (κ y) with hrκ
  have hrφs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3) ∞ rφ x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hφ' w
  have hrηs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt k₁) ∞ rη x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hη' w
  have hrκs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt k₂) ∞ rκ x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hκ' w
  have hpair : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3 × Alt k₁ × Alt k₂) ∞ (fun y => (rφ y, rη y, rκ y)) x :=
    hrφs.prodMk_space (hrηs.prodMk_space hrκs)
  let Bf : ∀ y, y ∈ e.baseSet → (E7 ≃L[ℝ] E7) := fun y hy => (e.continuousLinearEquivAt ℝ y hy).symm
  have hBf : ∀ y (hy : y ∈ e.baseSet), ((Bf y hy : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      e.symmL ℝ y := fun y hy => Trivialization.symm_continuousLinearEquivAt_eq' e hy
  have hmem : ∀ y (hy : y ∈ e.baseSet), (rφ y, rη y, rκ y) ∈ U := fun y hy => by
    have := hUB _ (hp y) (Bf y hy)
    rw [hBf y hy] at this
    exact this
  have hGat : ContDiffAt ℝ ∞ (fun p : Alt 3 × Alt k₁ × Alt k₂ => G p.1 p.2.1 p.2.2) (rφ x, rη x, rκ x) :=
    hG.contDiffAt (hU.mem_nhds (hmem x (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)))
  have hcomp := hGat.contMDiffAt.comp x hpair
  rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply] at hcomp
  refine (hcomp v).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with y hy
  have := hnat _ (hp y) (Bf y hy)
  rw [hBf y hy] at this
  simp only [Function.comp]
  exact (congrArg (fun a : Alt m => a v) this).symm


/-- Smoothness of the `1`-form `Z ↦ F(φ x, a x, b x)(Z)` for a pointwise function `F`
which is linear in `Z`, natural, and smooth in the three form arguments. -/
theorem sdo_isSmoothForm_basisForm {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] [T2Space M] {k₁ k₂ : ℕ} (F : Alt 3 → Alt k₁ → Alt k₂ → E7 → ℝ)
    (hadd : ∀ w a b Z Z', F w a b (Z + Z') = F w a b Z + F w a b Z')
    (hsm : ∀ w a b (c : ℝ) Z, F w a b (c • Z) = c * F w a b Z)
    (hnat : ∀ w, IsPositive w → ∀ a b (B : E7 ≃L[ℝ] E7) Z,
      F (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) a) (pullAlt (B : E7 →L[ℝ] E7) b) Z =
        F w a b (B Z))
    (hsmooth : ∀ i, ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt k₁ × Alt k₂ => F p.1 p.2.1 p.2.2 (E7.e i))
      {p | IsPositive p.1})
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (a : TauCeti.RoughForm 𝓘₇ M ℝ k₁)
    (b : TauCeti.RoughForm 𝓘₇ M ℝ k₂) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (ha : TauCeti.IsSmoothForm 𝓘₇ ∞ a) (hb : TauCeti.IsSmoothForm 𝓘₇ ∞ b)
    (hp : ∀ x, IsPositive (atPoint (k := 3) φ x)) :
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ M ℝ 1 from
        fun x => basisForm (F (φ x) (a x) (b x))) := by
  have hUo : IsOpen {p : Alt 3 × Alt k₁ × Alt k₂ | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have h := sdo_isSmoothForm_comp_natural3 (fun w a b => basisForm (F w a b)) _ hUo
    (by
      have : ∀ p : Alt 3 × Alt k₁ × Alt k₂, basisForm (F p.1 p.2.1 p.2.2) =
          ∑ i, F p.1 p.2.1 p.2.2 (E7.e i) •
            ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i) := fun p => rfl
      simp only [this]
      exact ContDiffOn.sum fun i _ => (hsmooth i).smul contDiffOn_const)
    (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => by
      ext v
      show basisForm (F _ _ _) v = (pullAlt (B : E7 →L[ℝ] E7) (basisForm (F p.1 p.2.1 p.2.2))) v
      rw [pullAlt_apply]
      rw [sdo_basisForm_apply _ (fun Z Z' => hadd _ _ _ Z Z') (fun c Z => hsm _ _ _ c Z),
        sdo_basisForm_apply _ (fun Z Z' => hadd _ _ _ Z Z') (fun c Z => hsm _ _ _ c Z)]
      exact hnat _ hp _ _ B _)
    φ a b hφ ha hb (fun x => hp x)
  exact h


theorem sdo_top_eq_det (top : Alt 7) (v : Fin 7 → E7) :
    top v = top (fun i => E7.e i) * G2.eb.toBasis.det v := by
  have h1 := (top.toAlternatingMap).eq_smul_basis_det G2.eb.toBasis
  have := congrArg (fun g => g v) h1
  have e : ∀ i, G2.eb.toBasis i = E7.e i := by intro i; simp [G2.eb_apply]
  have e1 : (fun i => E7.e i) = (fun i => G2.eb.toBasis i) := by funext i; rw [e]
  rw [e1]
  simpa using this

theorem sdo_e_li : LinearIndependent ℝ (fun i : Fin 7 => E7.e i) := by
  have := G2.eb.toBasis.linearIndependent
  convert this using 1
  funext i; simp [G2.eb_apply]

/-- `topRatio` computed on the standard basis. -/
theorem sdo_topRatio_eq (w : Alt 3) (t : Alt 7) :
    topRatio w t = t (fun i => E7.e i) / volφ w (fun i => E7.e i) := by
  unfold topRatio
  set S : E7 ≃L[ℝ] E7 := (frame w).symm
  have hli : LinearIndependent ℝ (fun i => S (E7.e i)) :=
    sdo_e_li.map' (S : E7 →ₗ[ℝ] E7) (LinearMap.ker_eq_bot.mpr S.injective)
  have hd : G2.eb.toBasis.det (fun i => S (E7.e i)) ≠ 0 := by
    intro h0
    have := volφ_ne_zero_of_li (w := w) hli
    rw [sdo_top_eq_det (volφ w), h0, mul_zero] at this
    exact this rfl
  rw [sdo_top_eq_det t (fun i => S (E7.e i)), sdo_top_eq_det (volφ w) (fun i => S (E7.e i))]
  rw [mul_div_mul_right _ _ hd]

/-- The top form with value `1` on the standard basis. -/
noncomputable def sdoT0 : Alt 7 := AlternatingMap.toContinuousAlternatingMap G2.eb.toBasis.det

theorem sdoT0_apply (v : Fin 7 → E7) : sdoT0 v = G2.eb.toBasis.det v := rfl

theorem sdo_topRatio_eq_mul (w : Alt 3) (t : Alt 7) :
    topRatio w t = t (fun i => E7.e i) * topRatio w sdoT0 := by
  unfold topRatio
  rw [sdo_top_eq_det t, sdoT0_apply, mul_div_assoc]

theorem sdo_contDiffOn_r (t : Alt 7) :
    ContDiffOn ℝ ∞ (fun w : Alt 3 => topRatio w t) {w | IsPositive w} := by
  refine csym_smooth_of_frame (X := ℝ) _ (fun a : E7 →L[ℝ] E7 =>
    -(t (fun i => (Ring.inverse a) (E7.e i)))) (fun A => ?_) (fun A => ?_)
  · have hinv := csym_contDiffAt_ringInv A
    have hf : ContDiffAt ℝ ∞ (fun a : E7 →L[ℝ] E7 => fun i : Fin 7 => (Ring.inverse a) (E7.e i))
        (A : E7 →L[ℝ] E7) := contDiffAt_pi.2 fun i => hinv.clm_apply contDiffAt_const
    exact (t.toContinuousMultilinearMap.contDiff.contDiffAt.comp _ hf).neg
  · rw [sia_topRatio_frame]
    simp [ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]

theorem sdo_contDiffOn_topRatio :
    ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 7 => topRatio p.1 p.2) {p | IsPositive p.1} := by
  have h1 : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 7 => p.2 (fun i => E7.e i)) {p | IsPositive p.1} :=
    ((ContinuousAlternatingMap.apply ℝ E7 ℝ (fun i => E7.e i)).contDiff.comp contDiff_snd).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 7 => topRatio p.1 sdoT0) {p | IsPositive p.1} :=
    (sdo_contDiffOn_r sdoT0).comp contDiff_fst.contDiffOn (fun p hp => hp)
  refine (h1.mul h2).congr fun p _ => ?_
  exact sdo_topRatio_eq_mul p.1 p.2


/-- `x ↦ topRatio (f x) (g x)` is smooth on `s` for smooth `f`, `g` with positive `f`
(avoids the product `Alt 3 × Alt 7`, whose instances make the unifier slow). -/
theorem sdo_contDiffOn_topRatioG {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f : X → Alt 3} {g : X → Alt 7} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hpos : ∀ x ∈ s, IsPositive (f x)) :
    ContDiffOn ℝ ∞ (fun x => topRatio (f x) (g x)) s := by
  have h1 : ContDiffOn ℝ ∞ (fun x => g x (fun i => E7.e i)) s :=
    (ContinuousAlternatingMap.apply ℝ E7 ℝ (fun i => E7.e i)).contDiff.comp_contDiffOn hg
  have h2 : ContDiffOn ℝ ∞ (fun x => topRatio (f x) sdoT0) s :=
    (sdo_contDiffOn_r sdoT0).comp hf (fun x hx => hpos x hx)
  exact (h1.mul h2).congr (fun x _ => sdo_topRatio_eq_mul _ _)

theorem sdo_pullAlt_curryLeft {k : ℕ} (B : E7 →L[ℝ] E7) (f : Alt (k + 1)) (Z : E7) :
    (pullAlt B f).curryLeft Z = pullAlt B (f.curryLeft (B Z)) := by
  ext v
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, pullAlt_apply]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem sdo_pullAlt_wedge {k l : ℕ} (B : E7 →L[ℝ] E7) (x : Alt k) (y : Alt l) :
    pullAlt B (ContinuousAlternatingMap.wedge x y : Alt (k + l)) =
      ContinuousAlternatingMap.wedge (pullAlt B x) (pullAlt B y) :=
  (ContinuousAlternatingMap.wedge_compContinuousLinearMap B x y).symm

theorem sdo_topRatio_add (w : Alt 3) (s t : Alt 7) : topRatio w (s + t) = topRatio w s + topRatio w t := by
  unfold topRatio; rw [ContinuousAlternatingMap.add_apply, add_div]

theorem sdo_topRatio_smul (w : Alt 3) (c : ℝ) (t : Alt 7) : topRatio w (c • t) = c * topRatio w t := by
  unfold topRatio; rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_div_assoc]


theorem sdo_topRatio_neg (w : Alt 3) (t : Alt 7) : topRatio w (-t) = -topRatio w t := by
  unfold topRatio; rw [ContinuousAlternatingMap.neg_apply, neg_div]

theorem sdo_topRatio_sub (w : Alt 3) (s t : Alt 7) : topRatio w (s - t) = topRatio w s - topRatio w t := by
  unfold topRatio; rw [ContinuousAlternatingMap.sub_apply, sub_div]




/-- `a ↦ (Z ↦ ι_Z a)` as a continuous linear map `Λ^(k+1) → (ℝ⁷ →L Λᵏ)`. -/
noncomputable def sdoCLL (k : ℕ) : Alt (k + 1) →L[ℝ] (E7 →L[ℝ] Alt k) :=
  (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E7) (F := ℝ) (n := k)).toContinuousLinearMap

theorem sdoCLL_apply (k : ℕ) (a : Alt (k + 1)) (Z : E7) :
    sdoCLL k a Z = a.curryLeft Z := rfl

theorem sdoCLL_pull (k : ℕ) (B : E7 →L[ℝ] E7) (a : Alt (k + 1)) (Z : E7) :
    sdoCLL k (pullAlt B a) Z = pullAlt B (sdoCLL k a (B Z)) := sdo_pullAlt_curryLeft B a Z


/-! ### The ratio `1`-forms `Z ↦ topRatio_w (ι_Z a ∧ b)`, degrees `(3, 5)` -/

/-- The identity as a continuous linear map `Λ^(2+5) → Λ⁷`. It isolates the single definitional
conversion `2 + 5 = 7` (the kernel is slow when this conversion occurs inside equations). -/
noncomputable def sdoCast35 : Alt (2 + 5) →L[ℝ] Alt 7 := ContinuousLinearMap.id ℝ _

/-- The wedge of `Λ2` and `Λ5`, as a `7`-form. -/
noncomputable def sdoW35 (a : Alt 2) (b : Alt 5) : Alt 7 :=
  sdoCast35 (ContinuousAlternatingMap.wedge a b)

theorem sdoW35_add_left (a a' : Alt 2) (b : Alt 5) :
    sdoW35 (a + a') b = sdoW35 a b + sdoW35 a' b := by
  unfold sdoW35
  rw [ContinuousAlternatingMap.wedge_add_left, map_add]

theorem sdoW35_smul_left (c : ℝ) (a : Alt 2) (b : Alt 5) :
    sdoW35 (c • a) b = c • sdoW35 a b := by
  unfold sdoW35
  rw [ContinuousAlternatingMap.wedge_smul_left, map_smul]

theorem sdoW35_add_right (a : Alt 2) (b b' : Alt 5) :
    sdoW35 a (b + b') = sdoW35 a b + sdoW35 a b' := by
  unfold sdoW35
  rw [ContinuousAlternatingMap.wedge_add_right, map_add]

theorem sdoW35_smul_right (c : ℝ) (a : Alt 2) (b : Alt 5) :
    sdoW35 a (c • b) = c • sdoW35 a b := by
  unfold sdoW35
  rw [ContinuousAlternatingMap.wedge_smul_right, map_smul]

theorem sdoW35_pull (B : E7 →L[ℝ] E7) (a : Alt 2) (b : Alt 5) :
    pullAlt B (sdoW35 a b) = sdoW35 (pullAlt B a) (pullAlt B b) := by
  unfold sdoW35
  rw [← sdo_pullAlt_wedge]
  rfl

theorem sdoW35_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Alt 2} {g : X → Alt 5} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => sdoW35 (f x) (g x)) := by
  have h : ContDiff ℝ ∞ (fun x => ContinuousAlternatingMap.wedge (f x) (g x)) := hf.wedge hg
  exact sdoCast35.contDiff.comp h

/-- `Z ↦ topRatio_w((ι_Z a) ∧ b)`, `a ∈ Λ3`, `b ∈ Λ5`. -/
noncomputable def sdoF35 (w : Alt 3) (a : Alt 3) (b : Alt 5) (Z : E7) : ℝ :=
  topRatio w (sdoW35 (sdoCLL 2 a Z) b)

theorem sdoF35_add_Z (w : Alt 3) (a : Alt 3) (b : Alt 5) (Z Z' : E7) :
    sdoF35 w a b (Z + Z') = sdoF35 w a b Z + sdoF35 w a b Z' := by
  have h1 : sdoCLL 2 a (Z + Z') = sdoCLL 2 a Z + sdoCLL 2 a Z' := map_add _ _ _
  unfold sdoF35
  rw [h1, sdoW35_add_left]
  exact sdo_topRatio_add w _ _

theorem sdoF35_smul_Z (w : Alt 3) (a : Alt 3) (b : Alt 5) (c : ℝ) (Z : E7) :
    sdoF35 w a b (c • Z) = c * sdoF35 w a b Z := by
  have h1 : sdoCLL 2 a (c • Z) = c • sdoCLL 2 a Z := map_smul _ _ _
  unfold sdoF35
  rw [h1, sdoW35_smul_left]
  exact sdo_topRatio_smul w c _

theorem sdoF35_nat {w : Alt 3} (hw : IsPositive w) (a : Alt 3) (b : Alt 5) (B : E7 ≃L[ℝ] E7) (Z : E7) :
    sdoF35 (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) a) (pullAlt (B : E7 →L[ℝ] E7) b) Z =
      sdoF35 w a b (B Z) := by
  unfold sdoF35
  rw [sdoCLL_pull, ← sdoW35_pull]
  exact sia_topRatio_natural hw B _

theorem sdoF35_smooth (i : Fin 7) :
    ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 × Alt 5 => sdoF35 p.1 p.2.1 p.2.2 (E7.e i))
      {p | IsPositive p.1} := by
  have hcl : ContDiff ℝ ∞ (fun a : Alt 3 => sdoCLL 2 a (E7.e i)) :=
    (sdoCLL 2).contDiff.clm_apply contDiff_const
  have hw : ContDiff ℝ ∞ (fun p : Alt 3 × Alt 3 × Alt 5 =>
      sdoW35 (sdoCLL 2 p.2.1 (E7.e i)) p.2.2) :=
    sdoW35_contDiff (hcl.comp (contDiff_fst.comp contDiff_snd)) (contDiff_snd.comp contDiff_snd)
  exact sdo_contDiffOn_topRatioG (f := fun p : Alt 3 × Alt 3 × Alt 5 => p.1)
    (g := fun p : Alt 3 × Alt 3 × Alt 5 => sdoW35 (sdoCLL 2 p.2.1 (E7.e i)) p.2.2)
    contDiff_fst.contDiffOn hw.contDiffOn (fun p hp => hp)

/-- The `b`-variable bundle map `b ↦ basisForm (Z ↦ topRatio_w(ι_Z a ∧ b))`, `Λ5 → Λ¹`. -/
noncomputable def sdoRatB35 (w : Alt 3) (a : Alt 3) : Alt 5 →L[ℝ] Alt 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b => basisForm (sdoF35 w a b)
      map_add' := fun b b' => by
        show basisForm (sdoF35 w a (b + b')) = basisForm (sdoF35 w a b) + basisForm (sdoF35 w a b')
        have hfun : sdoF35 w a (b + b') = fun Z => sdoF35 w a b Z + sdoF35 w a b' Z := by
          funext Z
          unfold sdoF35
          rw [sdoW35_add_right]
          exact sdo_topRatio_add w _ _
        rw [hfun, sdo_basisForm_add]
      map_smul' := fun c b => by
        show basisForm (sdoF35 w a (c • b)) = c • basisForm (sdoF35 w a b)
        have hfun : sdoF35 w a (c • b) = fun Z => c * sdoF35 w a b Z := by
          funext Z
          unfold sdoF35
          rw [sdoW35_smul_right]
          exact sdo_topRatio_smul w c _
        rw [hfun, sdo_basisForm_smul] }

/-- The `a`-variable bundle map `a ↦ basisForm (Z ↦ topRatio_w(ι_Z a ∧ b))`, `Λ3 → Λ¹`. -/
noncomputable def sdoRatA35 (w : Alt 3) (b : Alt 5) : Alt 3 →L[ℝ] Alt 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => basisForm (fun Z => sdoF35 w a b Z)
      map_add' := fun a a' => by
        show basisForm (sdoF35 w (a + a') b) = basisForm (sdoF35 w a b) + basisForm (sdoF35 w a' b)
        have hfun : sdoF35 w (a + a') b = fun Z => sdoF35 w a b Z + sdoF35 w a' b Z := by
          funext Z
          unfold sdoF35
          rw [map_add, ContinuousLinearMap.add_apply, sdoW35_add_left]
          exact sdo_topRatio_add w _ _
        rw [hfun, sdo_basisForm_add]
      map_smul' := fun c a => by
        show basisForm (sdoF35 w (c • a) b) = c • basisForm (sdoF35 w a b)
        have hfun : sdoF35 w (c • a) b = fun Z => c * sdoF35 w a b Z := by
          funext Z
          unfold sdoF35
          rw [map_smul, ContinuousLinearMap.smul_apply, sdoW35_smul_left]
          exact sdo_topRatio_smul w c _
        rw [hfun, sdo_basisForm_smul] }

theorem sdoRatB35_apply (w : Alt 3) (a : Alt 3) (b : Alt 5) :
    sdoRatB35 w a b = basisForm (sdoF35 w a b) := rfl

theorem sdoRatA35_apply (w : Alt 3) (a : Alt 3) (b : Alt 5) :
    sdoRatA35 w b a = basisForm (sdoF35 w a b) := rfl

/-! ### The ratio `1`-forms `Z ↦ topRatio_w (ι_Z a ∧ b)`, degrees `(4, 4)` -/

/-- The identity as a continuous linear map `Λ^(3+4) → Λ⁷`. It isolates the single definitional
conversion `3 + 4 = 7` (the kernel is slow when this conversion occurs inside equations). -/
noncomputable def sdoCast44 : Alt (3 + 4) →L[ℝ] Alt 7 := ContinuousLinearMap.id ℝ _

/-- The wedge of `Λ3` and `Λ4`, as a `7`-form. -/
noncomputable def sdoW44 (a : Alt 3) (b : Alt 4) : Alt 7 :=
  sdoCast44 (ContinuousAlternatingMap.wedge a b)

theorem sdoW44_add_left (a a' : Alt 3) (b : Alt 4) :
    sdoW44 (a + a') b = sdoW44 a b + sdoW44 a' b := by
  unfold sdoW44
  rw [ContinuousAlternatingMap.wedge_add_left, map_add]

theorem sdoW44_smul_left (c : ℝ) (a : Alt 3) (b : Alt 4) :
    sdoW44 (c • a) b = c • sdoW44 a b := by
  unfold sdoW44
  rw [ContinuousAlternatingMap.wedge_smul_left, map_smul]

theorem sdoW44_add_right (a : Alt 3) (b b' : Alt 4) :
    sdoW44 a (b + b') = sdoW44 a b + sdoW44 a b' := by
  unfold sdoW44
  rw [ContinuousAlternatingMap.wedge_add_right, map_add]

theorem sdoW44_smul_right (c : ℝ) (a : Alt 3) (b : Alt 4) :
    sdoW44 a (c • b) = c • sdoW44 a b := by
  unfold sdoW44
  rw [ContinuousAlternatingMap.wedge_smul_right, map_smul]

theorem sdoW44_pull (B : E7 →L[ℝ] E7) (a : Alt 3) (b : Alt 4) :
    pullAlt B (sdoW44 a b) = sdoW44 (pullAlt B a) (pullAlt B b) := by
  unfold sdoW44
  rw [← sdo_pullAlt_wedge]
  rfl

theorem sdoW44_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Alt 3} {g : X → Alt 4} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => sdoW44 (f x) (g x)) := by
  have h : ContDiff ℝ ∞ (fun x => ContinuousAlternatingMap.wedge (f x) (g x)) := hf.wedge hg
  exact sdoCast44.contDiff.comp h

/-- `Z ↦ topRatio_w((ι_Z a) ∧ b)`, `a ∈ Λ4`, `b ∈ Λ4`. -/
noncomputable def sdoF44 (w : Alt 3) (a : Alt 4) (b : Alt 4) (Z : E7) : ℝ :=
  topRatio w (sdoW44 (sdoCLL 3 a Z) b)

theorem sdoF44_add_Z (w : Alt 3) (a : Alt 4) (b : Alt 4) (Z Z' : E7) :
    sdoF44 w a b (Z + Z') = sdoF44 w a b Z + sdoF44 w a b Z' := by
  have h1 : sdoCLL 3 a (Z + Z') = sdoCLL 3 a Z + sdoCLL 3 a Z' := map_add _ _ _
  unfold sdoF44
  rw [h1, sdoW44_add_left]
  exact sdo_topRatio_add w _ _

theorem sdoF44_smul_Z (w : Alt 3) (a : Alt 4) (b : Alt 4) (c : ℝ) (Z : E7) :
    sdoF44 w a b (c • Z) = c * sdoF44 w a b Z := by
  have h1 : sdoCLL 3 a (c • Z) = c • sdoCLL 3 a Z := map_smul _ _ _
  unfold sdoF44
  rw [h1, sdoW44_smul_left]
  exact sdo_topRatio_smul w c _

theorem sdoF44_nat {w : Alt 3} (hw : IsPositive w) (a : Alt 4) (b : Alt 4) (B : E7 ≃L[ℝ] E7) (Z : E7) :
    sdoF44 (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) a) (pullAlt (B : E7 →L[ℝ] E7) b) Z =
      sdoF44 w a b (B Z) := by
  unfold sdoF44
  rw [sdoCLL_pull, ← sdoW44_pull]
  exact sia_topRatio_natural hw B _

theorem sdoF44_smooth (i : Fin 7) :
    ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 4 × Alt 4 => sdoF44 p.1 p.2.1 p.2.2 (E7.e i))
      {p | IsPositive p.1} := by
  have hcl : ContDiff ℝ ∞ (fun a : Alt 4 => sdoCLL 3 a (E7.e i)) :=
    (sdoCLL 3).contDiff.clm_apply contDiff_const
  have hw : ContDiff ℝ ∞ (fun p : Alt 3 × Alt 4 × Alt 4 =>
      sdoW44 (sdoCLL 3 p.2.1 (E7.e i)) p.2.2) :=
    sdoW44_contDiff (hcl.comp (contDiff_fst.comp contDiff_snd)) (contDiff_snd.comp contDiff_snd)
  exact sdo_contDiffOn_topRatioG (f := fun p : Alt 3 × Alt 4 × Alt 4 => p.1)
    (g := fun p : Alt 3 × Alt 4 × Alt 4 => sdoW44 (sdoCLL 3 p.2.1 (E7.e i)) p.2.2)
    contDiff_fst.contDiffOn hw.contDiffOn (fun p hp => hp)

/-- The `b`-variable bundle map `b ↦ basisForm (Z ↦ topRatio_w(ι_Z a ∧ b))`, `Λ4 → Λ¹`. -/
noncomputable def sdoRatB44 (w : Alt 3) (a : Alt 4) : Alt 4 →L[ℝ] Alt 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b => basisForm (sdoF44 w a b)
      map_add' := fun b b' => by
        show basisForm (sdoF44 w a (b + b')) = basisForm (sdoF44 w a b) + basisForm (sdoF44 w a b')
        have hfun : sdoF44 w a (b + b') = fun Z => sdoF44 w a b Z + sdoF44 w a b' Z := by
          funext Z
          unfold sdoF44
          rw [sdoW44_add_right]
          exact sdo_topRatio_add w _ _
        rw [hfun, sdo_basisForm_add]
      map_smul' := fun c b => by
        show basisForm (sdoF44 w a (c • b)) = c • basisForm (sdoF44 w a b)
        have hfun : sdoF44 w a (c • b) = fun Z => c * sdoF44 w a b Z := by
          funext Z
          unfold sdoF44
          rw [sdoW44_smul_right]
          exact sdo_topRatio_smul w c _
        rw [hfun, sdo_basisForm_smul] }

/-- The `a`-variable bundle map `a ↦ basisForm (Z ↦ topRatio_w(ι_Z a ∧ b))`, `Λ4 → Λ¹`. -/
noncomputable def sdoRatA44 (w : Alt 3) (b : Alt 4) : Alt 4 →L[ℝ] Alt 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => basisForm (fun Z => sdoF44 w a b Z)
      map_add' := fun a a' => by
        show basisForm (sdoF44 w (a + a') b) = basisForm (sdoF44 w a b) + basisForm (sdoF44 w a' b)
        have hfun : sdoF44 w (a + a') b = fun Z => sdoF44 w a b Z + sdoF44 w a' b Z := by
          funext Z
          unfold sdoF44
          rw [map_add, ContinuousLinearMap.add_apply, sdoW44_add_left]
          exact sdo_topRatio_add w _ _
        rw [hfun, sdo_basisForm_add]
      map_smul' := fun c a => by
        show basisForm (sdoF44 w (c • a) b) = c • basisForm (sdoF44 w a b)
        have hfun : sdoF44 w (c • a) b = fun Z => c * sdoF44 w a b Z := by
          funext Z
          unfold sdoF44
          rw [map_smul, ContinuousLinearMap.smul_apply, sdoW44_smul_left]
          exact sdo_topRatio_smul w c _
        rw [hfun, sdo_basisForm_smul] }

theorem sdoRatB44_apply (w : Alt 3) (a : Alt 4) (b : Alt 4) :
    sdoRatB44 w a b = basisForm (sdoF44 w a b) := rfl

theorem sdoRatA44_apply (w : Alt 3) (a : Alt 4) (b : Alt 4) :
    sdoRatA44 w b a = basisForm (sdoF44 w a b) := rfl

/-! ### The gauge pieces -/

/-- `Z ↦ ⟨ι_Z d, ζ⟩_w` (`d ∈ Λ⁴`, `ζ ∈ Λ³`): the zero-order part of `𝔤*`. -/
noncomputable def sdoFG1 (w : Alt 3) (d : Alt 4) (ζ : Alt 3) (Z : E7) : ℝ :=
  inner3φ w (d.curryLeft Z) ζ

theorem sdoFG1_add_Z (w : Alt 3) (d : Alt 4) (ζ : Alt 3) (Z Z' : E7) :
    sdoFG1 w d ζ (Z + Z') = sdoFG1 w d ζ Z + sdoFG1 w d ζ Z' := by
  unfold sdoFG1
  rw [map_add]
  exact csn_inner3φ_add_left w _ _ _

theorem sdoFG1_smul_Z (w : Alt 3) (d : Alt 4) (ζ : Alt 3) (c : ℝ) (Z : E7) :
    sdoFG1 w d ζ (c • Z) = c * sdoFG1 w d ζ Z := by
  unfold sdoFG1
  rw [map_smul]
  exact csn_inner3φ_smul_left w _ _ c

theorem sdoFG1_nat {w : Alt 3} (hw : IsPositive w) (d : Alt 4) (ζ : Alt 3) (B : E7 ≃L[ℝ] E7) (Z : E7) :
    sdoFG1 (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) d) (pullAlt (B : E7 →L[ℝ] E7) ζ) Z =
      sdoFG1 w d ζ (B Z) := by
  unfold sdoFG1
  rw [sdo_pullAlt_curryLeft]
  exact csn_inner3φ_pullAlt hw B _ _

theorem sdoFG1_smooth (i : Fin 7) :
    ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 4 × Alt 3 => sdoFG1 p.1 p.2.1 p.2.2 (E7.e i))
      {p | IsPositive p.1} := by
  have hcl : ContDiff ℝ ∞ (fun a : Alt 4 => a.curryLeft (E7.e i)) :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E7) (F := ℝ) (n := 3)
      ).toContinuousLinearMap.contDiff.clm_apply contDiff_const
  exact csym_contDiffOn_inner3 (s := {p : Alt 3 × Alt 4 × Alt 3 | IsPositive p.1})
    (w' := fun p => p.1) contDiff_fst.contDiffOn (fun p hp => hp)
    (hcl.comp (contDiff_fst.comp contDiff_snd)).contDiffOn
    (contDiff_snd.comp contDiff_snd).contDiffOn

/-- The `ζ`-variable bundle map `ζ ↦ basisForm (Z ↦ ⟨ι_Z d, ζ⟩_w)`, `Λ³ → Λ¹`. -/
noncomputable def sdoGaugeL1 (w : Alt 3) (d : Alt 4) : Alt 3 →L[ℝ] Alt 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ζ => basisForm (sdoFG1 w d ζ)
      map_add' := fun ζ ζ' => by
        rw [← sdo_basisForm_add]
        congr 1; funext Z
        unfold sdoFG1
        exact slv_inner3φ_add w _ _ _
      map_smul' := fun c ζ => by
        rw [RingHom.id_apply, ← sdo_basisForm_smul]
        congr 1; funext Z
        unfold sdoFG1
        exact slv_inner3φ_smul w c _ _ }

theorem sdoGaugeL1_apply (w : Alt 3) (d : Alt 4) (ζ : Alt 3) :
    sdoGaugeL1 w d ζ = basisForm (sdoFG1 w d ζ) := rfl

/-- `Z ↦ ⟨ι_Z a, -⋆c⟩_w` (`a ∈ Λ³` (this is `φ`), `c ∈ Λ⁵`): the first-order part of `𝔤*`. -/
noncomputable def sdoFG2 (w : Alt 3) (a : Alt 3) (c : Alt 5) (Z : E7) : ℝ :=
  inner2φ w (a.curryLeft Z) (-(starφ w five_add_two c))

theorem sdoFG2_add_Z (w : Alt 3) (a : Alt 3) (c : Alt 5) (Z Z' : E7) :
    sdoFG2 w a c (Z + Z') = sdoFG2 w a c Z + sdoFG2 w a c Z' := by
  unfold sdoFG2
  rw [map_add]
  exact csn_inner2φ_add_left w _ _ _

theorem sdoFG2_smul_Z (w : Alt 3) (a : Alt 3) (c : Alt 5) (r : ℝ) (Z : E7) :
    sdoFG2 w a c (r • Z) = r * sdoFG2 w a c Z := by
  unfold sdoFG2
  rw [map_smul]
  exact csn_inner2φ_smul_left w _ _ r

theorem sdoFG2_nat {w : Alt 3} (hw : IsPositive w) (a : Alt 3) (c : Alt 5) (B : E7 ≃L[ℝ] E7) (Z : E7) :
    sdoFG2 (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) a) (pullAlt (B : E7 →L[ℝ] E7) c) Z =
      sdoFG2 w a c (B Z) := by
  unfold sdoFG2
  rw [sdo_pullAlt_curryLeft, csn_starφ_pullAlt hw B five_add_two c, ← csn_pullAlt_neg]
  exact csn_inner2φ_pullAlt hw B _ _

theorem sdoFG2_smooth (i : Fin 7) :
    ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 × Alt 5 => sdoFG2 p.1 p.2.1 p.2.2 (E7.e i))
      {p | IsPositive p.1} := by
  have hcl : ContDiff ℝ ∞ (fun a : Alt 3 => a.curryLeft (E7.e i)) :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E7) (F := ℝ) (n := 2)
      ).toContinuousLinearMap.contDiff.clm_apply contDiff_const
  have hst : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 × Alt 5 => starφ p.1 five_add_two p.2.2)
      {p | IsPositive p.1} := by
    have := (chna_contDiffOn_starφ_pair (k := 5) (l := 2) five_add_two).comp
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
      (s := {p : Alt 3 × Alt 3 × Alt 5 | IsPositive p.1}) (fun p hp => ⟨hp, trivial⟩)
    exact this
  exact csym_contDiffOn_inner2 (s := {p : Alt 3 × Alt 3 × Alt 5 | IsPositive p.1})
    (w' := fun p => p.1) contDiff_fst.contDiffOn (fun p hp => hp)
    (hcl.comp (contDiff_fst.comp contDiff_snd)).contDiffOn hst.neg

/-- The `c`-variable bundle map `c ↦ basisForm (Z ↦ ⟨ι_Z a, -⋆c⟩_w)`, `Λ⁵ → Λ¹`. -/
noncomputable def sdoGaugeL2 (w : Alt 3) (a : Alt 3) : Alt 5 →L[ℝ] Alt 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => basisForm (sdoFG2 w a c)
      map_add' := fun c c' => by
        rw [← sdo_basisForm_add]
        congr 1; funext Z
        unfold sdoFG2
        rw [slv_starφ_add, neg_add]
        exact slv_inner2φ_add w _ _ _
      map_smul' := fun r c => by
        rw [RingHom.id_apply, ← sdo_basisForm_smul]
        congr 1; funext Z
        unfold sdoFG2
        rw [slv_starφ_smul]
        have hn : -(r • starφ w five_add_two c) = r • (-starφ w five_add_two c) := by ext v; simp
        rw [hn]
        exact slv_inner2φ_smul w r _ _ }

theorem sdoGaugeL2_apply (w : Alt 3) (a : Alt 3) (c : Alt 5) :
    sdoGaugeL2 w a c = basisForm (sdoFG2 w a c) := rfl

/-! #### Raw wedges (as they occur in `noetherForm`, `aForm`) versus the cast wedges of `Aux5` -/

theorem sdoW35_raw_apply (a : Alt 2) (b : Alt 5) (v : Fin 7 → E7) :
    (ContinuousAlternatingMap.wedge a b : Alt 7) v = sdoW35 a b v := rfl

theorem sdoW44_raw_apply (a : Alt 3) (b : Alt 4) (v : Fin 7 → E7) :
    (ContinuousAlternatingMap.wedge a b : Alt 7) v = sdoW44 a b v := rfl

theorem sdo_topRatio_raw_negadd (w : Alt 3) (a : Alt 2) (b : Alt 5) (c : Alt 3) (d : Alt 4) :
    topRatio w (-(ContinuousAlternatingMap.wedge a b : Alt 7) + (ContinuousAlternatingMap.wedge c d : Alt 7)) =
      -(topRatio w (sdoW35 a b)) + topRatio w (sdoW44 c d) := by
  unfold topRatio
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply, add_div, neg_div,
    sdoW35_raw_apply, sdoW44_raw_apply]

theorem sdo_topRatio_raw_negsmulsub (w : Alt 3) (τ : ℝ) (a : Alt 2) (b : Alt 5) (c : Alt 3) (d : Alt 4) :
    topRatio w (-(τ • ContinuousAlternatingMap.wedge a b : Alt 7) - (ContinuousAlternatingMap.wedge c d : Alt 7)) =
      -(τ * topRatio w (sdoW35 a b)) - topRatio w (sdoW44 c d) := by
  unfold topRatio
  rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, sub_div, neg_div, smul_eq_mul, mul_div_assoc,
    sdoW35_raw_apply, sdoW44_raw_apply]

theorem sdo_noether_pt (τ : ℝ) (w a : Alt 3) (dd : Alt 4) (df : Alt 5) (f : Alt 4) :
    τ⁻¹ • basisForm (fun Z => topRatio w (-(ContinuousAlternatingMap.wedge (a.curryLeft Z) df : Alt 7) +
      (ContinuousAlternatingMap.wedge (dd.curryLeft Z) f : Alt 7))) =
    τ⁻¹ • sdoRatB44 w dd f + (-τ⁻¹) • sdoRatB35 w a df := by
  have hfun : (fun Z => topRatio w (-(ContinuousAlternatingMap.wedge (a.curryLeft Z) df : Alt 7) +
      (ContinuousAlternatingMap.wedge (dd.curryLeft Z) f : Alt 7))) =
      fun Z => -(sdoF35 w a df Z) + sdoF44 w dd f Z := by
    funext Z
    rw [sdo_topRatio_raw_negadd]
    simp only [sdoF35, sdoF44, sdoCLL_apply]
  rw [hfun, sdo_basisForm_add, sdo_basisForm_neg]
  ext v
  simp [sdoRatB44_apply, sdoRatB35_apply]
  ring

theorem sdo_a_pt (τ : ℝ) (w : Alt 3) (η : Alt 3) (b5 : Alt 5) (dη : Alt 4) (T : Alt 4) :
    basisForm (fun Z => topRatio w
      (-(τ • ContinuousAlternatingMap.wedge (η.curryLeft Z) b5 : Alt 7) -
      (ContinuousAlternatingMap.wedge (dη.curryLeft Z) T : Alt 7))) =
    (-τ) • sdoRatA35 w b5 η + -(sdoRatA44 w T dη) := by
  have hfun : (fun Z => topRatio w
      (-(τ • ContinuousAlternatingMap.wedge (η.curryLeft Z) b5 : Alt 7) -
      (ContinuousAlternatingMap.wedge (dη.curryLeft Z) T : Alt 7))) =
      fun Z => (-τ) * sdoF35 w η b5 Z + -(sdoF44 w dη T Z) := by
    funext Z
    rw [sdo_topRatio_raw_negsmulsub]
    simp only [sdoF35, sdoF44, sdoCLL_apply]
    ring
  rw [hfun, sdo_basisForm_add, sdo_basisForm_smul, sdo_basisForm_neg]
  ext v
  simp [sdoRatA35_apply, sdoRatA44_apply]



/-! ### `μ` and `d ∘ P` (identities in the `E7` vocabulary, without the `CoordinateSpace 7` instances) -/

/-- `μ_φ(V, u) = d(ι_V ψ) + d(u φ)` (`d` additive on `C¹` forms). -/
theorem sdo_muGen_eq (D : G2Datum) (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (ha : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior V D.ψ))
    (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) :
    muGen D.φ V u = fun x => TauCeti.mextDeriv (TauCeti.RoughForm.interior V D.ψ) x +
      TauCeti.mextDeriv (fun y => u y • atPoint (k := 3) D.φ y) x := by
  have hb : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun y => u y • atPoint (k := 3) D.φ y) :=
    D.smooth.fun_smul hu
  have h1 : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.interior V D.ψ) := ha.of_le (by simp)
  have h2 : TauCeti.IsSmoothForm 𝓘₇ 1 (fun y => u y • atPoint (k := 3) D.φ y) := hb.of_le (by simp)
  exact TauCeti.IsSmoothForm.mextDeriv_add h1 h2

/-- `Θ'_φ` maps smooth 3-forms to smooth 4-forms (copy of `isSmoothForm_dThetaL`). -/
theorem sdo_isSmoothForm_dTheta (D : G2Datum) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 4 from fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact isSmoothForm_comp_natural (fun a b => (fderiv ℝ Theta a b : Alt 4)) _ hUo
    csn_contDiffOn_fderivTheta (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => fderiv_Theta_pullAlt hp B p.2) D.φ w D.smooth hw (fun x => D.positive x)

theorem sdo_sub_smul_eq (a b : Alt 4) (c : ℝ) : a - c • b = a + (-c) • b := by
  ext v; simp [sub_eq_add_neg]

/-- `d(P_φ η) = -τ₀ d(Θ'_φ η)` for smooth `η` (`d² = 0`). -/
theorem sdo_dP_eq (D : G2Datum) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.mextDeriv (D.P w) = fun x => (-D.τ₀) • TauCeti.mextDeriv
      (fun y => (fderiv ℝ Theta (D.φ y) (w y) : Alt 4)) x := by
  let A : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 := TauCeti.mextDeriv w
  let B : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 := fun y => (fderiv ℝ Theta (D.φ y) (w y) : Alt 4)
  have hT : TauCeti.IsSmoothForm 𝓘₇ ∞ B := sdo_isSmoothForm_dTheta D w hw
  have hA1 : TauCeti.IsSmoothForm 𝓘₇ 1 A := TauCeti.isSmoothForm_mextDeriv (p := ∞) (n := 1) hw (by simp)
  have hB1 : TauCeti.IsSmoothForm 𝓘₇ 1 ((-D.τ₀) • B) := (hT.smul (-D.τ₀)).of_le (by simp)
  have e : D.P w = A + (-D.τ₀) • B := by
    funext x
    exact sdo_sub_smul_eq _ _ _
  have h0 : TauCeti.mextDeriv A = 0 := by
    have := TauCeti.mextDeriv_mextDeriv w (hw.of_le (by simp))
    exact this
  rw [e, TauCeti.IsSmoothForm.mextDeriv_add hA1 hB1, TauCeti.mextDeriv_smul, h0, zero_add]
  rfl

end Existence
end EinsteinSmallDiameter
