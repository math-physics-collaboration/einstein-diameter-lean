import EinsteinSmallDiameter.Existence.ChartSystemAuxNat
import EinsteinSmallDiameter.Existence.PackageFieldsAux
import EinsteinSmallDiameter.Existence.GaugeOperators
import EinsteinSmallDiameter.Existence.CoreMultiplierDefs
import EinsteinSmallDiameter.Existence.Data

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `(A, β) ↦ A^*β` is smooth jointly. -/
theorem slv_contDiff_pullAlt2 {k : ℕ} :
    ContDiff ℝ ∞ (fun p : (E7 →L[ℝ] E7) × Alt k => pullAlt p.1 p.2) := by
  let b := Module.finBasis ℝ (Alt k)
  have h : ∀ p : (E7 →L[ℝ] E7) × Alt k,
      pullAlt p.1 p.2 = ∑ i, (b.coord i p.2) • pullAlt p.1 (b i) := by
    intro p
    ext v
    conv_lhs => rw [← b.sum_repr p.2]
    simp only [pullAlt_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
  have h' : (fun p : (E7 →L[ℝ] E7) × Alt k => pullAlt p.1 p.2) =
      fun p => ∑ i, (b.coord i p.2) • pullAlt p.1 (b i) := funext h
  rw [h']
  refine ContDiff.sum fun i _ => ?_
  exact (((LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp contDiff_snd).smul
    ((contDiff_pullAlt (b i)).comp contDiff_fst))

theorem slv_opT_add (a b : Alt 3) : opT (a + b) = opT a + opT b := by
  unfold opT; rw [pi1_add]; module

theorem slv_opT_smul (c : ℝ) (a : Alt 3) : opT (c • a) = c • opT a := by
  unfold opT; rw [pi1_smul]; module

noncomputable def slvOpTLin : Alt 3 →ₗ[ℝ] Alt 3 where
  toFun := opT
  map_add' := slv_opT_add
  map_smul' := slv_opT_smul

theorem slv_contDiffOn_tr {k l : ℕ} (L : Alt k →ₗ[ℝ] Alt l)
    (hL : ∀ U : E7 ≃L[ℝ] E7, pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0 → ∀ x,
      pullAlt (U : E7 →L[ℝ] E7) (L x) = L (pullAlt (U : E7 →L[ℝ] E7) x)) :
    ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt k => csnTr p.1 L p.2) {p | IsPositive p.1} := by
  intro p hp
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame hp
  let Lc := LinearMap.toContinuousLinearMap L
  obtain ⟨A₀, hA₀, -⟩ := hFw p.1 (mem_of_mem_nhds hU)
  have hinv : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E7 →L[ℝ] E7) → (E7 →L[ℝ] E7)) (F p.1) := by
    rw [← hA₀]
    exact contDiffAt_map_inverse A₀
  have hU1 : U ∈ 𝓝 p.1 := hU
  have hF1 : ContDiffAt ℝ ∞ (fun q : Alt 3 × Alt k => F q.1) p :=
    (hF.contDiffAt hU1).comp p contDiffAt_fst
  have hI1 : ContDiffAt ℝ ∞ (fun q : Alt 3 × Alt k => ContinuousLinearMap.inverse (F q.1)) p :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) p hinv hF1
  have h2 : ContDiffAt ℝ ∞ (fun q : Alt 3 × Alt k =>
      pullAlt (ContinuousLinearMap.inverse (F q.1)) q.2) p :=
    (slv_contDiff_pullAlt2.contDiffAt).comp p (hI1.prodMk contDiffAt_snd)
  have h3 : ContDiffAt ℝ ∞ (fun q : Alt 3 × Alt k =>
      pullAlt (F q.1) (Lc (pullAlt (ContinuousLinearMap.inverse (F q.1)) q.2))) p :=
    (slv_contDiff_pullAlt2.contDiffAt).comp p (hF1.prodMk (Lc.contDiff.contDiffAt.comp p h2))
  refine (h3.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hev : ∀ᶠ q : Alt 3 × Alt k in 𝓝 p, q.1 ∈ U :=
    (continuous_fst.continuousAt.preimage_mem_nhds hU1)
  filter_upwards [hev] with q hq
  obtain ⟨A, hA, hAw⟩ := hFw q.1 hq
  have e1 : ContinuousLinearMap.inverse (F q.1) = ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    rw [← hA]; exact ContinuousLinearMap.inverse_equiv A
  have e2 : csnTr q.1 L q.2 =
      pullAlt (A : E7 →L[ℝ] E7) (L (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) q.2)) := by
    rw [hAw]
    exact csn_tr_eq L hL A q.2
  show csnTr q.1 L q.2 = pullAlt (F q.1) (Lc (pullAlt (ContinuousLinearMap.inverse (F q.1)) q.2))
  rw [e2, e1, ← hA]
  rfl

/-- Lemma N: a `GL(7)`-natural smooth pointwise operation preserves `C¹` forms. -/
theorem slv_isSmoothForm_natural {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] [T2Space M] {k l : ℕ}
    (G : Alt 3 → Alt k → Alt l)
    (hG : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt k => G p.1 p.2) {p | IsPositive p.1})
    (hnat : ∀ w, IsPositive w → ∀ (B : E7 ≃L[ℝ] E7) (β : Alt k),
      G (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) β) =
        pullAlt (B : E7 →L[ℝ] E7) (G w β))
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ 1 φ)
    (hφp : ∀ x, IsPositive (φ x))
    (β : TauCeti.RoughForm 𝓘₇ M ℝ k) (hβ : TauCeti.IsSmoothForm 𝓘₇ 1 β) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (ofPt fun x => G (atPoint (k := 3) φ x) (atPoint (k := k) β x)) := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  set e := trivializationAt E7 (TangentSpace 𝓘₇) x with he
  have hbase : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)
  have hφ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hφ) x
  have hβ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hβ) x
  set rφ : M → Alt 3 := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (φ y) with hrφ
  set rβ : M → Alt k := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (β y) with hrβ
  have hrφs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3) 1 rφ x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hφ' w
  have hrβs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt k) 1 rβ x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hβ' w
  have hpair : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3 × Alt k) 1 (fun y => (rφ y, rβ y)) x :=
    hrφs.prodMk_space hrβs
  let Bf : ∀ y, y ∈ e.baseSet → (E7 ≃L[ℝ] E7) := fun y hy => (e.continuousLinearEquivAt ℝ y hy).symm
  have hBf : ∀ y (hy : y ∈ e.baseSet), ((Bf y hy : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      e.symmL ℝ y := fun y hy => Trivialization.symm_continuousLinearEquivAt_eq' e hy
  have hmem : ∀ y (hy : y ∈ e.baseSet), IsPositive (rφ y) := fun y hy => by
    have := isPositive_pullAlt (hφp y) (Bf y hy)
    rw [hBf y hy] at this
    exact this
  have hUo : IsOpen {p : Alt 3 × Alt k | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have hGat : ContDiffAt ℝ 1 (fun p : Alt 3 × Alt k => G p.1 p.2) (rφ x, rβ x) :=
    (hG.contDiffAt (hUo.mem_nhds
      (hmem x (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)))).of_le (by simp)
  have hcomp := hGat.contMDiffAt.comp x hpair
  rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply] at hcomp
  refine (hcomp v).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with y hy
  have := hnat _ (hφp y) (Bf y hy) (β y)
  rw [hBf y hy] at this
  simp only [Function.comp]
  exact (congrArg (fun a : Alt l => a v) this).symm

theorem slv_pullAlt_smul {k : ℕ} (B : E7 →L[ℝ] E7) (c : ℝ) (a : Alt k) :
    pullAlt B (c • a) = c • pullAlt B a := by ext v; rfl

theorem slv_starφ_add {k l : ℕ} (w : Alt 3) (hkl : k + l = Module.finrank ℝ E7) (a b : Alt k) :
    starφ w hkl (a + b) = starφ w hkl a + starφ w hkl b := by
  unfold starφ; rw [pullAlt_add, map_add, pullAlt_add]

theorem slv_starφ_smul {k l : ℕ} (w : Alt 3) (hkl : k + l = Module.finrank ℝ E7) (c : ℝ)
    (a : Alt k) : starφ w hkl (c • a) = c • starφ w hkl a := by
  unfold starφ; rw [slv_pullAlt_smul, map_smul, slv_pullAlt_smul]

theorem slv_opTφ_add (w : Alt 3) (a b : Alt 3) : opTφ w (a + b) = opTφ w a + opTφ w b := by
  unfold opTφ transport3; rw [pullAlt_add, slv_opT_add, pullAlt_add]

theorem slv_opTφ_smul (w : Alt 3) (c : ℝ) (a : Alt 3) : opTφ w (c • a) = c • opTφ w a := by
  unfold opTφ transport3; rw [slv_pullAlt_smul, slv_opT_smul, slv_pullAlt_smul]

theorem slv_contDiffOn_starφ {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) :
    ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt k => starφ p.1 hkl p.2) {p | IsPositive p.1} :=
  slv_contDiffOn_tr (o7.formHodgeStar hkl).toLinearMap
    (fun U hU x => csn_star0_stab U hU hkl x)

theorem slv_contDiffOn_opTφ :
    ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 => opTφ p.1 p.2) {p | IsPositive p.1} :=
  slv_contDiffOn_tr slvOpTLin (fun U hU x => csn_opT_stab U hU x)

theorem slv_contDiffOn_starOpT :
    ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 => starφ p.1 three_add_four (opTφ p.1 p.2))
      {p | IsPositive p.1} :=
  by
  have h1 := slv_contDiffOn_starφ (k := 3) three_add_four
  have h2 : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 => (p.1, opTφ p.1 p.2)) {p | IsPositive p.1} :=
    contDiffOn_fst.prodMk slv_contDiffOn_opTφ
  have hm : Set.MapsTo (fun p : Alt 3 × Alt 3 => (p.1, opTφ p.1 p.2)) {p | IsPositive p.1}
      {p : Alt 3 × Alt 3 | IsPositive p.1} := fun p hp => hp
  have h3 := ContDiffOn.comp h1 h2 hm
  exact h3

theorem slv_nat_starOpT (w : Alt 3) (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) (β : Alt 3) :
    starφ (pullAlt (B : E7 →L[ℝ] E7) w) three_add_four
        (opTφ (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) β)) =
      pullAlt (B : E7 →L[ℝ] E7) (starφ w three_add_four (opTφ w β)) := by
  rw [csn_opTφ_pullAlt hw B, csn_starφ_pullAlt hw B]

theorem slv_nat_starφ {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (w : Alt 3)
    (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) (β : Alt k) :
    starφ (pullAlt (B : E7 →L[ℝ] E7) w) hkl (pullAlt (B : E7 →L[ℝ] E7) β) =
      pullAlt (B : E7 →L[ℝ] E7) (starφ w hkl β) :=
  csn_starφ_pullAlt hw B hkl β


theorem slv_altInner2_add_right (a b c : Alt 2) :
    altInner2 a (b + c) = altInner2 a b + altInner2 a c := by
  unfold altInner2
  rw [← mul_add]; congr 1
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousAlternatingMap.add_apply]; ring

theorem slv_altInner2_smul_right (c : ℝ) (a b : Alt 2) :
    altInner2 a (c • b) = c * altInner2 a b := by
  unfold altInner2
  rw [mul_left_comm]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring

theorem slv_altInner3_add_right (a b c : Alt 3) :
    altInner3 a (b + c) = altInner3 a b + altInner3 a c := by
  unfold altInner3
  rw [← mul_add]; congr 1
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ContinuousAlternatingMap.add_apply]; ring

theorem slv_altInner3_smul_right (c : ℝ) (a b : Alt 3) :
    altInner3 a (c • b) = c * altInner3 a b := by
  unfold altInner3
  rw [mul_left_comm]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring

theorem slv_inner2φ_add (w : Alt 3) (a b c : Alt 2) :
    inner2φ w a (b + c) = inner2φ w a b + inner2φ w a c := by
  unfold inner2φ; rw [pullAlt_add, slv_altInner2_add_right]

theorem slv_inner2φ_smul (w : Alt 3) (c : ℝ) (a b : Alt 2) :
    inner2φ w a (c • b) = c * inner2φ w a b := by
  unfold inner2φ; rw [slv_pullAlt_smul, slv_altInner2_smul_right]

theorem slv_inner3φ_add (w : Alt 3) (a b c : Alt 3) :
    inner3φ w a (b + c) = inner3φ w a b + inner3φ w a c := by
  unfold inner3φ; rw [pullAlt_add, slv_altInner3_add_right]

theorem slv_inner3φ_smul (w : Alt 3) (c : ℝ) (a b : Alt 3) :
    inner3φ w a (c • b) = c * inner3φ w a b := by
  unfold inner3φ; rw [slv_pullAlt_smul, slv_altInner3_smul_right]


section G2
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

/-- `y ↦ ∗_φ 𝖳_φ ξ (y)`, the 4-form whose derivative enters the gauge functional. -/
noncomputable def slvStarT (φ ξ : TauCeti.RoughForm 𝓘₇ M ℝ 3) : TauCeti.RoughForm 𝓘₇ M ℝ 4 :=
  fun y => starφ (φ y) three_add_four (opTφ (φ y) (ξ y))

/-- `y ↦ ∗_φ α(y)` for a 1-form `α`. -/
noncomputable def slvStar1 (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (α : TauCeti.RoughForm 𝓘₇ M ℝ 1) :
    TauCeti.RoughForm 𝓘₇ M ℝ 6 :=
  fun y => starφ (φ y) one_add_six (α y)

theorem slvStarT_add (φ η ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) :
    slvStarT φ (η + ζ) = slvStarT φ η + slvStarT φ ζ := by
  funext y
  show starφ (atPoint (k := 3) φ y) three_add_four
      (opTφ (atPoint (k := 3) φ y) (atPoint (k := 3) η y + atPoint (k := 3) ζ y)) =
    starφ (atPoint (k := 3) φ y) three_add_four (opTφ (atPoint (k := 3) φ y) (atPoint (k := 3) η y)) +
    starφ (atPoint (k := 3) φ y) three_add_four (opTφ (atPoint (k := 3) φ y) (atPoint (k := 3) ζ y))
  rw [slv_opTφ_add, slv_starφ_add]

theorem slvStarT_smul (φ ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (c : ℝ) :
    slvStarT φ (c • ζ) = c • slvStarT φ ζ := by
  funext y
  show starφ (atPoint (k := 3) φ y) three_add_four
      (opTφ (atPoint (k := 3) φ y) (c • atPoint (k := 3) ζ y)) =
    c • starφ (atPoint (k := 3) φ y) three_add_four (opTφ (atPoint (k := 3) φ y) (atPoint (k := 3) ζ y))
  rw [slv_opTφ_smul, slv_starφ_smul]

theorem slvStar1_add (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (a b : TauCeti.RoughForm 𝓘₇ M ℝ 1) :
    slvStar1 φ (a + b) = slvStar1 φ a + slvStar1 φ b := by
  funext y
  show starφ (atPoint (k := 3) φ y) one_add_six (atPoint (k := 1) a y + atPoint (k := 1) b y) =
    starφ (atPoint (k := 3) φ y) one_add_six (atPoint (k := 1) a y) +
    starφ (atPoint (k := 3) φ y) one_add_six (atPoint (k := 1) b y)
  rw [slv_starφ_add]

theorem slvStar1_smul (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (c : ℝ) (a : TauCeti.RoughForm 𝓘₇ M ℝ 1) :
    slvStar1 φ (c • a) = c • slvStar1 φ a := by
  funext y
  show starφ (atPoint (k := 3) φ y) one_add_six (c • atPoint (k := 1) a y) =
    c • starφ (atPoint (k := 3) φ y) one_add_six (atPoint (k := 1) a y)
  rw [slv_starφ_smul]

/-- The pointwise algebra of the gauge functional. -/
noncomputable def slvGaugeAlg (w : Alt 3) (Z : E7) (c : Alt 5) (d : Alt 4) (b : Alt 3) : ℝ :=
  inner2φ w (w.curryLeft Z) (-(starφ w five_add_two c)) +
    inner3φ w (d.curryLeft Z) (opTφ w b)

theorem slv_gaugeFun_eq (φ ξ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (x : M) (Z : E7) :
    gaugeFun φ (fun y => opTφ (φ y) (ξ y)) x Z =
      slvGaugeAlg (atPoint (k := 3) φ x) Z (atPoint (k := 5) (TauCeti.mextDeriv (slvStarT φ ξ)) x)
        (atPoint (k := 4) (TauCeti.mextDeriv φ) x) (atPoint (k := 3) ξ x) := rfl

theorem slv_inner2φ_neg (w : Alt 3) (a b : Alt 2) : inner2φ w a (-b) = -inner2φ w a b := by
  have h0 : inner2φ w a 0 = 0 := by
    have := slv_inner2φ_add w a 0 0
    rw [add_zero] at this; linarith
  have := slv_inner2φ_add w a (-b) b
  rw [neg_add_cancel, h0] at this; linarith

theorem slvGaugeAlg_add (w : Alt 3) (Z : E7) (c₁ c₂ : Alt 5) (d : Alt 4) (b₁ b₂ : Alt 3) :
    slvGaugeAlg w Z (c₁ + c₂) d (b₁ + b₂) = slvGaugeAlg w Z c₁ d b₁ + slvGaugeAlg w Z c₂ d b₂ := by
  unfold slvGaugeAlg
  rw [slv_starφ_add, neg_add, slv_inner2φ_add, slv_opTφ_add, slv_inner3φ_add]; ring

theorem slvGaugeAlg_smul (w : Alt 3) (Z : E7) (t : ℝ) (c : Alt 5) (d : Alt 4) (b : Alt 3) :
    slvGaugeAlg w Z (t • c) d (t • b) = t * slvGaugeAlg w Z c d b := by
  unfold slvGaugeAlg
  have hneg : -(t • starφ w five_add_two c) = t • (-starφ w five_add_two c) := by
    ext v; simp
  rw [slv_starφ_smul, hneg, slv_inner2φ_smul, slv_opTφ_smul, slv_inner3φ_smul]; ring

end G2

noncomputable def slvCod1 (w : Alt 3) (c : Alt 7) : ℝ := -(starφ w seven_add_zero c) ![]

theorem slvCod1_add (w : Alt 3) (c d : Alt 7) : slvCod1 w (c + d) = slvCod1 w c + slvCod1 w d := by
  unfold slvCod1
  rw [slv_starφ_add]
  simp only [ContinuousAlternatingMap.add_apply]; ring

theorem slvCod1_smul (w : Alt 3) (t : ℝ) (c : Alt 7) : slvCod1 w (t • c) = t * slvCod1 w c := by
  unfold slvCod1
  rw [slv_starφ_smul]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring


end Existence
end EinsteinSmallDiameter
