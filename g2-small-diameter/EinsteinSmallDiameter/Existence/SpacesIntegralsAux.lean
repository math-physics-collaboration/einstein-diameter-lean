import EinsteinSmallDiameter.Existence.SpacesBuild
import EinsteinSmallDiameter.Models.Hypotheses

/-!
# Helpers for `SpacesIntegrals.lean`: the integrand of `π_K`

Frame-independent formula for `topRatio`, its bound by `formNorm`s, naturality, and continuity of
natural scalar operations on a positive `C⁰` structure and `C⁰` forms (all names `sia_*`/`siaW*`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory Bundle

namespace EinsteinSmallDiameter
namespace Existence
open Models Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

open scoped RealInnerProductSpace

theorem sia_top_comp_det (top : Alt 7) (S : E7 ≃L[ℝ] E7)
    (hS : LinearMap.det (S : E7 →ₗ[ℝ] E7) = 1) :
    top (fun i => S (E7.e i)) = top (fun i => E7.e i) := by
  have h1 := (top.toAlternatingMap).eq_smul_basis_det G2.eb.toBasis
  have key : ∀ v : Fin 7 → E7, top v = top (fun i => G2.eb.toBasis i) * G2.eb.toBasis.det v := by
    intro v
    have := congrArg (fun g => g v) h1
    simpa using this
  have e : ∀ i, G2.eb.toBasis i = E7.e i := by intro i; simp [G2.eb_apply]
  have e1 : (fun i => E7.e i) = (fun i => G2.eb.toBasis i) := by
    funext i; rw [e]
  have e2 : (fun i => S (E7.e i)) = (S : E7 →ₗ[ℝ] E7) ∘ fun i => G2.eb.toBasis i := by
    funext i; simp [e]
  rw [e2, key, Module.Basis.det_comp, hS, one_mul, Module.Basis.det_self, mul_one, e1]

theorem sia_vol_e : (G2.o7.volumeForm : AlternatingMap ℝ E7 ℝ (Fin 7)) (fun i => E7.e i) = -1 := by
  have := G2.vol_o7_e
  convert this using 2
  funext i; fin_cases i <;> rfl

theorem sia_topRatio_frame (A : E7 ≃L[ℝ] E7) (top : Alt 7) :
    topRatio (pullAlt (A : E7 →L[ℝ] E7) stdPhi) top = -top (fun i => A.symm (E7.e i)) := by
  set w := pullAlt (A : E7 →L[ℝ] E7) stdPhi with hw
  set B := frame w with hBdef
  have hB : w = pullAlt (B : E7 →L[ℝ] E7) stdPhi := frame_spec ⟨A, rfl⟩
  have hden : volφ w (fun i => B.symm (E7.e i)) = -1 := by
    have h : volφ w (fun i => B.symm (E7.e i)) =
        (G2.o7.volumeForm : AlternatingMap ℝ E7 ℝ (Fin 7)) (fun i => B (B.symm (E7.e i))) := by
      unfold volφ pullAlt
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rfl
    rw [h]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact sia_vol_e
  unfold topRatio
  rw [← hBdef, hden, div_neg, div_one]
  congr 1
  rw [stdPhi_eq_phi0] at hw hB
  have hC := pullAlt_phi0_trans_symm (hw.symm.trans hB : pullAlt (A : E7 →L[ℝ] E7) G2.phi0 = pullAlt (B : E7 →L[ℝ] E7) G2.phi0)
  have hg := gram_det _ hC
  have hdet := det_eq_one _ hg
  set C := A.symm.trans B with hCdef
  have hdet' : LinearMap.det ((C.symm : E7 ≃L[ℝ] E7) : E7 →ₗ[ℝ] E7) = 1 := by
    have h1 := LinearMap.det_comp ((C.symm : E7 ≃L[ℝ] E7) : E7 →ₗ[ℝ] E7) (C : E7 →ₗ[ℝ] E7)
    have h2 : ((C.symm : E7 ≃L[ℝ] E7) : E7 →ₗ[ℝ] E7).comp (C : E7 →ₗ[ℝ] E7) = LinearMap.id := by
      ext v; simp
    rw [h2, LinearMap.det_id, hdet, mul_one] at h1
    exact h1.symm
  have key := sia_top_comp_det (top.compContinuousLinearMap (A.symm : E7 →L[ℝ] E7)) C.symm hdet'
  have e3 : ∀ i, B.symm (E7.e i) = A.symm (C.symm (E7.e i)) := by
    intro i
    simp [hCdef]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
    Function.comp_def] at key
  simp only [e3]
  exact key


theorem sia_norm_e (i : Fin 7) : ‖E7.e i‖ = 1 := by
  rw [← G2.eb_apply]; exact G2.eb.norm_eq_one i

theorem sia_wedge_pullAlt (L : E7 →L[ℝ] E7) (a : Alt 3) (b : Alt 4) :
    ContinuousAlternatingMap.wedge (pullAlt L a) (pullAlt L b) =
      pullAlt L (ContinuousAlternatingMap.wedge a b) :=
  ContinuousAlternatingMap.wedge_compContinuousLinearMap L a b

theorem sia_wedge_pullAlt_apply (L : E7 →L[ℝ] E7) (a : Alt 3) (b : Alt 4) (v : Fin 7 → E7) :
    ContinuousAlternatingMap.wedge (pullAlt L a) (pullAlt L b) v =
      ContinuousAlternatingMap.wedge a b (fun i => L (v i)) := by
  rw [sia_wedge_pullAlt, pullAlt_apply]

/-- The wedge of a 3-form and a 4-form, as a 7-form. -/
noncomputable def siaW (a : Alt 3) (b : Alt 4) :=
  ContinuousAlternatingMap.wedge a b

theorem siaW_pullAlt (L : E7 →L[ℝ] E7) (a : Alt 3) (b : Alt 4) :
    siaW (pullAlt L a) (pullAlt L b) = pullAlt L (siaW a b) :=
  ContinuousAlternatingMap.wedge_compContinuousLinearMap L a b

theorem siaW_norm_le (a : Alt 3) (b : Alt 4) : ‖siaW a b‖ ≤ 35 * (‖a‖ * ‖b‖) := by
  have h2 := ContinuousAlternatingMap.norm_wedge_le a b
  have h3 : ((3 + 4).choose 3 : ℝ) = 35 := by norm_num [Nat.choose]
  rw [h3, mul_assoc] at h2
  exact h2

theorem sia_abs_le_pullAlt (top : Alt 7) (L : E7 →L[ℝ] E7) :
    |top (fun i => L (E7.e i))| ≤ ‖pullAlt L top‖ := by
  have h1 := ContinuousAlternatingMap.le_opNorm (pullAlt L top) (fun i => E7.e i)
  simp only [sia_norm_e, Finset.prod_const_one, mul_one, Real.norm_eq_abs, pullAlt_apply] at h1
  exact h1

theorem sia_topRatio_abs_le (A : E7 ≃L[ℝ] E7) (top : Alt 7) :
    |topRatio (pullAlt (A : E7 →L[ℝ] E7) stdPhi) top| ≤
      ‖pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) top‖ := by
  rw [sia_topRatio_frame, abs_neg]
  have k5 := sia_abs_le_pullAlt top ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
  simp only [ContinuousLinearEquiv.coe_coe] at k5
  exact k5

theorem sia_topRatio_wedge_le {w : Alt 3} (hw : IsPositive w) (κ' : Alt 3) (t : Alt 4) :
    |topRatio w (siaW κ' t)| ≤ 35 * (formNorm w κ' * formNorm w t) := by
  obtain ⟨A, rfl⟩ := hw
  rw [formNorm_eq, formNorm_eq]
  refine (sia_topRatio_abs_le A _).trans ?_
  rw [← siaW_pullAlt]
  exact siaW_norm_le _ _

theorem sia_topRatio_natural {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) (top : Alt 7) :
    topRatio (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) top) = topRatio w top := by
  obtain ⟨A, rfl⟩ := hw
  have e1 : pullAlt (B : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi) =
      pullAlt ((B.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [← pullAlt_comp]; rfl
  rw [e1, sia_topRatio_frame, sia_topRatio_frame]
  simp [pullAlt, Function.comp_def]

theorem sia_formNorm_natural {k : ℕ} {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) (η : Alt k) :
    formNorm (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) η) = formNorm w η := by
  obtain ⟨A, rfl⟩ := hw
  have e1 : pullAlt (B : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi) =
      pullAlt ((B.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [← pullAlt_comp]; rfl
  rw [e1, formNorm_eq, formNorm_eq, ← pullAlt_comp]
  congr 2
  ext v; simp


/-- Continuity of a `GL(7)`-natural scalar pointwise operation on a positive `C⁰` structure and
two `C⁰` forms. -/
theorem sia_continuous_natural {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] [T2Space M] {k₁ k₂ : ℕ}
    (G : Alt 3 → Alt k₁ → Alt k₂ → ℝ)
    (hG : ContinuousOn (fun p : Alt 3 × Alt k₁ × Alt k₂ => G p.1 p.2.1 p.2.2) {p | IsPositive p.1})
    (hnat : ∀ w, IsPositive w → ∀ (B : E7 ≃L[ℝ] E7) (β₁ : Alt k₁) (β₂ : Alt k₂),
      G (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) β₁) (pullAlt (B : E7 →L[ℝ] E7) β₂) =
        G w β₁ β₂)
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ 0 φ)
    (hφp : ∀ x, IsPositive (φ x))
    (β₁ : TauCeti.RoughForm 𝓘₇ M ℝ k₁) (hβ₁ : TauCeti.IsSmoothForm 𝓘₇ 0 β₁)
    (β₂ : TauCeti.RoughForm 𝓘₇ M ℝ k₂) (hβ₂ : TauCeti.IsSmoothForm 𝓘₇ 0 β₂) :
    Continuous (fun x => G (φ x) (β₁ x) (β₂ x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  set e := trivializationAt E7 (TangentSpace 𝓘₇) x with he
  have hbase : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)
  have key : ∀ {k : ℕ} (β : TauCeti.RoughForm 𝓘₇ M ℝ k), TauCeti.IsSmoothForm 𝓘₇ 0 β →
      ContinuousAt (fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (β y)) x := by
    intro k β hβ
    have hβ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hβ) x
    have : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt k) 0 (fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (β y)) x := by
      rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
      intro w; exact hβ' w
    exact this.continuousAt
  let Bf : ∀ y, y ∈ e.baseSet → (E7 ≃L[ℝ] E7) := fun y hy => (e.continuousLinearEquivAt ℝ y hy).symm
  have hBf : ∀ y (hy : y ∈ e.baseSet), ((Bf y hy : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      e.symmL ℝ y := fun y hy => Trivialization.symm_continuousLinearEquivAt_eq' e hy
  have hmem : IsPositive (pullAlt (e.symmL ℝ x : E7 →L[ℝ] E7) (φ x)) := by
    have hx := FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x
    have := isPositive_pullAlt (hφp x) (Bf x hx)
    rw [hBf x hx] at this
    exact this
  have hcont := (key φ hφ).prodMk ((key β₁ hβ₁).prodMk (key β₂ hβ₂))
  have hGat : ContinuousAt (fun p : Alt 3 × Alt k₁ × Alt k₂ => G p.1 p.2.1 p.2.2)
      (pullAlt (e.symmL ℝ x : E7 →L[ℝ] E7) (φ x), pullAlt (e.symmL ℝ x : E7 →L[ℝ] E7) (β₁ x),
        pullAlt (e.symmL ℝ x : E7 →L[ℝ] E7) (β₂ x)) :=
    hG.continuousAt (isOpen_setOf_isPositive.preimage continuous_fst |>.mem_nhds hmem)
  have hcomp := ContinuousAt.comp (f := fun y => (pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (φ y),
      pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (β₁ y), pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (β₂ y)))
    (g := fun p : Alt 3 × Alt k₁ × Alt k₂ => G p.1 p.2.1 p.2.2) hGat hcont
  refine hcomp.congr ?_
  filter_upwards [hbase] with y hy
  have := hnat _ (hφp y) (Bf y hy) (β₁ y) (β₂ y)
  rw [hBf y hy] at this
  simp only [Function.comp]
  exact this

theorem siaW_eq_CLM (a : Alt 3) (b : Alt 4) :
    siaW a b = ContinuousAlternatingMap.pairedWedgeCLM (E := E7) (F₁ := ℝ) (F₂ := ℝ) (F₃ := ℝ)
      (k := 3) (l := 4) (ContinuousLinearMap.mul ℝ ℝ) a b := by
  unfold siaW
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedgeCLM_apply]

theorem siaW_continuous : Continuous (fun q : Alt 3 × Alt 4 => siaW q.1 q.2) := by
  have h := (ContinuousAlternatingMap.pairedWedgeCLM (E := E7) (F₁ := ℝ) (F₂ := ℝ) (F₃ := ℝ)
      (k := 3) (l := 4) (ContinuousLinearMap.mul ℝ ℝ)).continuous₂
  refine h.congr fun q => ?_
  exact (siaW_eq_CLM q.1 q.2).symm

theorem sia_continuous_evalk {k : ℕ} (v : Fin k → E7) :
    Continuous (fun F : E7 [⋀^Fin k]→L[ℝ] ℝ => F v) :=
  (ContinuousAlternatingMap.apply ℝ E7 ℝ v).continuous

theorem sia_topRatio_pullAlt34 (A : E7 ≃L[ℝ] E7) (top : E7 [⋀^Fin (3 + 4)]→L[ℝ] ℝ) :
    topRatio (pullAlt (A : E7 →L[ℝ] E7) stdPhi) top =
      -(pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) top) (fun i : Fin (3 + 4) => E7.e i) := by
  rw [sia_topRatio_frame, pullAlt_apply]
  simp only [ContinuousLinearEquiv.coe_coe]

theorem sia_continuous_eval7 (v : Fin 7 → E7) : Continuous (fun F : Alt 7 => F v) :=
  (ContinuousAlternatingMap.apply ℝ E7 ℝ v).continuous

theorem sia_topRatio_pullAlt (A : E7 ≃L[ℝ] E7) (top : Alt 7) :
    topRatio (pullAlt (A : E7 →L[ℝ] E7) stdPhi) top =
      -(pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) top) (fun i => E7.e i) := by
  rw [sia_topRatio_frame, pullAlt_apply]
  simp only [ContinuousLinearEquiv.coe_coe]

/-- Local continuity of a frame-expressed quantity. -/
theorem sia_localFrame {k₁ k₂ : ℕ} (Ψ : (E7 →L[ℝ] E7) → Alt k₁ → Alt k₂ → ℝ)
    (hΨ : Continuous (fun p : (E7 →L[ℝ] E7) × Alt k₁ × Alt k₂ => Ψ p.1 p.2.1 p.2.2))
    (G : Alt 3 → Alt k₁ → Alt k₂ → ℝ)
    (hG : ∀ (A : E7 ≃L[ℝ] E7) (a : Alt k₁) (b : Alt k₂),
      G (pullAlt (A : E7 →L[ℝ] E7) stdPhi) a b = Ψ ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) a b) :
    ContinuousOn (fun p : Alt 3 × Alt k₁ × Alt k₂ => G p.1 p.2.1 p.2.2) {p | IsPositive p.1} := by
  intro p hp
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame hp
  obtain ⟨A₀, hA₀, -⟩ := hFw p.1 (mem_of_mem_nhds hU)
  have hinv : ContinuousAt (ContinuousLinearMap.inverse : (E7 →L[ℝ] E7) → (E7 →L[ℝ] E7)) (F p.1) := by
    rw [← hA₀]
    exact (contDiffAt_map_inverse (n := 0) A₀).continuousAt
  have hF1 : ContinuousAt (fun q : Alt 3 × Alt k₁ × Alt k₂ => F q.1) p :=
    (hF.continuousOn.continuousAt hU).comp continuousAt_fst
  have hI1 : ContinuousAt (fun q : Alt 3 × Alt k₁ × Alt k₂ => ContinuousLinearMap.inverse (F q.1)) p :=
    ContinuousAt.comp (g := ContinuousLinearMap.inverse) (f := fun q : Alt 3 × Alt k₁ × Alt k₂ => F q.1) hinv hF1
  have h3 : ContinuousAt (fun q : Alt 3 × Alt k₁ × Alt k₂ =>
      Ψ (ContinuousLinearMap.inverse (F q.1)) q.2.1 q.2.2) p :=
    hΨ.continuousAt.comp (f := fun q : Alt 3 × Alt k₁ × Alt k₂ =>
      (ContinuousLinearMap.inverse (F q.1), q.2.1, q.2.2)) (hI1.prodMk
        (continuousAt_snd.fst.prodMk continuousAt_snd.snd))
  refine (h3.congr ?_).continuousWithinAt
  have hev : ∀ᶠ q : Alt 3 × Alt k₁ × Alt k₂ in 𝓝 p, q.1 ∈ U :=
    continuous_fst.continuousAt.preimage_mem_nhds hU
  filter_upwards [hev] with q hq
  obtain ⟨A, hA, hAw⟩ := hFw q.1 hq
  have e1 : ContinuousLinearMap.inverse (F q.1) = ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    rw [← hA]; exact ContinuousLinearMap.inverse_equiv A
  show Ψ _ _ _ = G _ _ _
  rw [e1, hAw, hG]

theorem sia_continuousOn_G :
    ContinuousOn (fun p : Alt 3 × Alt 3 × Alt 4 => topRatio p.1 (siaW p.2.1 p.2.2))
      {p | IsPositive p.1} := by
  refine sia_localFrame (fun L a b => -(pullAlt L (siaW a b)) (fun i : Fin (3 + 4) => E7.e i)) ?_
    (fun w a b => topRatio w (siaW a b)) ?_
  · have hs : Continuous (fun p : (E7 →L[ℝ] E7) × Alt 3 × Alt 4 => siaW p.2.1 p.2.2) :=
      siaW_continuous.comp continuous_snd
    have h0 : Continuous (fun p : (E7 →L[ℝ] E7) × Alt 3 × Alt 4 => (p.1, siaW p.2.1 p.2.2)) :=
      continuous_fst.prodMk hs
    have h1 := (slv_contDiff_pullAlt2 (k := 3 + 4)).continuous.comp h0
    have h2 : Continuous (fun p : (E7 →L[ℝ] E7) × Alt 3 × Alt 4 =>
        (pullAlt p.1 (siaW p.2.1 p.2.2)) (fun i : Fin (3 + 4) => E7.e i)) :=
      (sia_continuous_evalk (fun i : Fin (3 + 4) => E7.e i)).comp h1
    exact h2.neg
  · intro A a b
    exact sia_topRatio_pullAlt34 A (siaW a b)

theorem sia_continuousOn_formNorm {k : ℕ} :
    ContinuousOn (fun p : Alt 3 × Alt k × Alt k => formNorm p.1 p.2.1) {p | IsPositive p.1} := by
  refine sia_localFrame (fun L a _ => ‖pullAlt L a‖) ?_ (fun w a _ => formNorm w a) ?_
  · exact (slv_contDiff_pullAlt2.continuous.comp (continuous_fst.prodMk (continuous_snd.fst))).norm
  · intro A a b
    rw [formNorm_eq]


namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

/-- **`C⁰` form from continuous chart readings.** -/
theorem sia_isSmoothForm_zero_of_chartReading (hc₀ : 0 < c₀) {k : ℕ}
    (η : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (h : ∀ x, ∃ r > 0, ContinuousOn (chartReading (A.chart x) η) (ball 0 r)) :
    TauCeti.IsSmoothForm 𝓘₇ 0 η := by
  rw [TauCeti.isSmoothForm_def]
  intro x
  obtain ⟨r, hr, hcd⟩ := h x
  have hloc : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (A.chart x) 0 := by
    obtain ⟨e, he⟩ := A.isInvertible x 0 (mem_ball_self hc₀)
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := univ) (A.smooth x).contMDiffOn
      isOpen_univ (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) (e := e) he
  have h0 : A.chart x 0 = x := A.chart_zero x
  rw [← h0]
  refine (hloc.contMDiffAt_mpullback_form_iff (m := 0) (by simp)).mp ?_
  refine TauCeti.contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ (A.chart x) η = chartReading (A.chart x) η := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  rw [hmp]
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading (A.chart x) η) 0 = chartReading (A.chart x) η := by
    funext z; exact model_inChartAt_k (chartReading (A.chart x) η) 0 z
  rw [this]
  exact ((contDiffOn_zero.2 hcd).contDiffAt (ball_mem_nhds _ hr)).contDiffWithinAt

/-- A form of finite `C^{0,α}` weighted norm is a `C⁰` form. -/
theorem sia_isSmoothForm_zero (hc₀ : 0 < c₀) (hα : 0 < α) {k : ℕ} (δ m : ℝ)
    (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hu : A.weightedNorm 0 δ m u ≠ ⊤) :
    TauCeti.IsSmoothForm 𝓘₇ 0 u :=
  A.sia_isSmoothForm_zero_of_chartReading hc₀ u fun x =>
    ⟨c₀, hc₀, A.continuousOn_chartReading hα δ m u hu x⟩

end ScaleAtlas

theorem sia_topRatio_siaW_add (w x : Alt 3) (f g : Alt 4) :
    topRatio w (siaW x f + siaW x g) = topRatio w (siaW x f) + topRatio w (siaW x g) := by
  unfold topRatio
  rw [ContinuousAlternatingMap.add_apply, add_div]

theorem sia_wedge_add_right_gen {k l : ℕ} (a : E7 [⋀^Fin k]→L[ℝ] ℝ) (b c : E7 [⋀^Fin l]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.wedge a (b + c) =
      ContinuousAlternatingMap.wedge a b + ContinuousAlternatingMap.wedge a c := by
  rw [← ContinuousAlternatingMap.wedge_add_right]

theorem siaW_add_right (a : Alt 3) (b c : Alt 4) : siaW a (b + c) = siaW a b + siaW a c :=
  sia_wedge_add_right_gen a b c

/-- The integrand of `π_K`: `x ↦ topRatio φ(x) (κ'(x) ∧ f(x))`. -/
noncomputable def siaI (D : G2Datum) (κ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (x : D.M) : ℝ :=
  topRatio (D.φ x) (siaW (atPoint κ' x) (atPoint (k := 4) f x))

theorem siaI_continuous (D : G2Datum) (κ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hκ : TauCeti.IsSmoothForm 𝓘₇ 0 κ') (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : TauCeti.IsSmoothForm 𝓘₇ 0 f) : Continuous (siaI D κ' f) := by
  have h := sia_continuous_natural (M := D.M) (fun w a b => topRatio w (siaW a b))
    sia_continuousOn_G ?_ D.φ (D.smooth.of_le (by simp)) D.positive κ' hκ f hf
  · exact h
  · intro w hw B a b
    rw [siaW_pullAlt]
    exact sia_topRatio_natural hw B _

theorem siaI_add (D : G2Datum) (κ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (f g : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (x : D.M) :
    siaI D κ' (f + g) x = siaI D κ' f x + siaI D κ' g x := by
  unfold siaI
  have : atPoint (k := 4) (f + g) x = atPoint (k := 4) f x + atPoint (k := 4) g x := by
    ext v; rfl
  rw [this, siaW_add_right]
  exact sia_topRatio_siaW_add _ _ _ _

namespace G2Datum

variable (D : G2Datum)

/-- Lower bound of the inverse weight (exponent `m = 0`). -/
theorem inv_w_ge (δ : ℝ) (x : D.M) :
    min 1 ((D.gs / D.Lb) ^ (-δ)) ≤ (D.w δ x)⁻¹ := by
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hρ := D.ρ_pos x
  have h1 : D.ρ x / D.Lb ≤ 1 := (div_le_one hLb).2 (D.ρ_le_Lb x)
  have h2 : D.gs / D.Lb ≤ D.ρ x / D.Lb := div_le_div_of_nonneg_right (D.gs_le_ρ x) hLb.le
  have h3 : 0 < D.gs / D.Lb := div_pos D.gs_pos hLb
  unfold G2Datum.w
  rw [← Real.rpow_neg (div_pos hρ hLb).le]
  rcases le_total 0 δ with hδ | hδ
  · exact (min_le_left _ _).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hρ hLb) h1 (by linarith))
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow h3.le h2 (by linarith))

/-- Positivity of the lower bound of the inverse weight. -/
theorem inv_w_pos (δ : ℝ) : 0 < min 1 ((D.gs / D.Lb) ^ (-δ)) := by
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  exact lt_min one_pos (Real.rpow_pos_of_pos (div_pos D.gs_pos hLb) _)

end G2Datum

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

theorem sia_formNorm_le (hc₀ : 0 < c₀) (δ : ℝ) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : A.weightedNorm 0 δ 1 f ≠ ⊤) (z : D.M) :
    formNorm (D.φ z) (atPoint (k := 4) f z) ≤
      (C₀ ^ ((4 : ℝ) / 2) / (min 1 ((D.gs / D.Lb) ^ (-δ)) * D.gs)) *
        (A.weightedNorm 0 δ 1 f).toReal := by
  set c := min 1 ((D.gs / D.Lb) ^ (-δ)) with hc
  have hcpos : 0 < c := G2Datum.inv_w_pos D δ
  have hgs := D.gs_pos
  have h1 := A.formNorm_le_chartReading hc₀ f z
  have h2 := A.weight_mul_enorm_le hc₀ 0 δ 1 f z 0 (mem_ball_self hc₀)
  set N := A.weightedNorm 0 δ 1 f with hN
  set s : ℝ := ‖A.scaledReading f z 0‖ with hs
  have hw : ENNReal.ofReal (c * D.gs) ≤ ScaleAtlas.weight D δ 1 z := by
    unfold ScaleAtlas.weight
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_one]
    have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
    exact mul_le_mul (G2Datum.inv_w_ge D δ z) (D.gs_le_ρ z) hgs.le
      (inv_nonneg.2 (Real.rpow_nonneg (div_nonneg (D.ρ_pos z).le hLb.le) _))
  have h3 : ENNReal.ofReal (c * D.gs) * ENNReal.ofReal s ≤ N := by
    refine le_trans (mul_le_mul' hw ?_) h2
    rw [← ofReal_norm]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hf,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h3
  have hC : 0 < C₀ := A.C₀_pos hc₀ z
  have h4 : formNorm (D.φ z) (atPoint (k := 4) f z) ≤ C₀ ^ ((4 : ℝ) / 2) * s := by
    have h1' := h1
    simp only [Nat.cast_ofNat] at h1'
    exact h1'
  refine h4.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : s ≤ N.toReal / (c * D.gs) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hC' : 0 ≤ C₀ ^ ((4 : ℝ) / 2) := Real.rpow_nonneg hC.le _
  calc C₀ ^ ((4 : ℝ) / 2) * s * (c * D.gs) = C₀ ^ ((4 : ℝ) / 2) * (s * (c * D.gs)) := by ring
    _ ≤ C₀ ^ ((4 : ℝ) / 2) * N.toReal := by
        apply mul_le_mul_of_nonneg_left _ hC'
        linarith
    _ = _ := by ring

end ScaleAtlas

theorem sia_norm_le_sum (v : EuclideanSpace ℝ (Fin 7)) : ‖v‖ ≤ ∑ a, |v a| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun a _ => abs_nonneg _, ?_⟩
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun a => |v a|)
    (fun a _ => abs_nonneg _)
  simpa [Real.norm_eq_abs, sq_abs] using this

theorem sia_formNorm_bdd (D : G2Datum) (κ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hκ : TauCeti.IsSmoothForm 𝓘₇ 0 κ') : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, formNorm (D.φ z) (atPoint κ' z) ≤ B := by
  have hcont : Continuous (fun x : D.M => formNorm (D.φ x) (κ' x)) := by
    have h := sia_continuous_natural (M := D.M) (k₁ := 3) (k₂ := 3)
      (fun w a _ => formNorm w a) (sia_continuousOn_formNorm (k := 3)) ?_ D.φ
      (D.smooth.of_le (by simp)) D.positive κ' hκ κ' hκ
    · exact h
    · intro w hw B a b
      exact sia_formNorm_natural hw B a
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  have := hC z (mem_univ z)
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

end Existence
end EinsteinSmallDiameter
