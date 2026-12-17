import EinsteinSmallDiameter.Existence.BlowupFlat
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.SpacesLeavesAux
import EinsteinSmallDiameter.Existence.ThetaSmooth

/-!
# Helpers of `BlowupEquation.lean` (2): continuity of the pointwise algebra of `𝒟_𝖳`

`be_dT_tendsto`: `dTComponents (fn n) (gn n) y → dTComponents f0 g0 y` when the values and first
derivatives at `y` converge and `f0 y` is positive; `be_adm_point`: a point off `L` is eventually an
admissible centre, with `dist(y, L_n)` bounded above and below.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Local continuity of a frame-expressed quantity. -/
theorem be_localFrame {k₁ k₂ : ℕ} (Ψ : (E7 →L[ℝ] E7) → Alt k₁ → Alt k₂ → ℝ)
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

theorem be_continuous_evalk {k : ℕ} (v : Fin k → E7) :
    Continuous (fun F : E7 [⋀^Fin k]→L[ℝ] ℝ => F v) :=
  (ContinuousAlternatingMap.apply ℝ E7 ℝ v).continuous

theorem be_alt_continuous (n : ℕ) :
    Continuous (fun f : E7 →L[ℝ] Alt n =>
      (ContinuousAlternatingMap.alternatizeUncurryFin f : Alt (n + 1))) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ (n := n)).continuous.congr
    (fun f => ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply f)

theorem be_continuous_altInner3 : Continuous (fun p : Alt 3 × Alt 3 => altInner3 p.1 p.2) := by
  have h : ∀ i j k : Fin 7, Continuous (fun p : Alt 3 × Alt 3 =>
      p.1 ![E7.e i, E7.e j, E7.e k] * p.2 ![E7.e i, E7.e j, E7.e k]) := fun i j k =>
    ((be_continuous_evalk _).comp continuous_fst).mul ((be_continuous_evalk _).comp continuous_snd)
  have hs : Continuous (fun p : Alt 3 × Alt 3 => ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
      p.1 ![E7.e i, E7.e j, E7.e k] * p.2 ![E7.e i, E7.e j, E7.e k]) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => h i j k
  have h6 := (continuous_const (y := (1 / 6 : ℝ))).mul hs
  unfold altInner3
  exact h6

theorem be_continuous_altInner2 : Continuous (fun p : Alt 2 × Alt 2 => altInner2 p.1 p.2) := by
  have h : ∀ i j : Fin 7, Continuous (fun p : Alt 2 × Alt 2 =>
      p.1 ![E7.e i, E7.e j] * p.2 ![E7.e i, E7.e j]) := fun i j =>
    ((be_continuous_evalk _).comp continuous_fst).mul ((be_continuous_evalk _).comp continuous_snd)
  have hs : Continuous (fun p : Alt 2 × Alt 2 => ∑ i : Fin 7, ∑ j : Fin 7,
      p.1 ![E7.e i, E7.e j] * p.2 ![E7.e i, E7.e j]) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => h i j
  have h2 := (continuous_const (y := (1 / 2 : ℝ))).mul hs
  unfold altInner2
  exact h2

theorem be_continuousOn_inner3 :
    ContinuousOn (fun p : Alt 3 × Alt 3 × Alt 3 => inner3φ p.1 p.2.1 p.2.2) {p | IsPositive p.1} := by
  refine be_localFrame (fun L a b => altInner3 (pullAlt L a) (pullAlt L b)) ?_
    (fun w a b => inner3φ w a b) ?_
  · have hp : Continuous (fun q : (E7 →L[ℝ] Alt 3 → Alt 3) => q) := continuous_id
    have h1 : Continuous (fun p : (E7 →L[ℝ] E7) × Alt 3 × Alt 3 => pullAlt p.1 p.2.1) :=
      (slv_contDiff_pullAlt2 (k := 3)).continuous.comp (continuous_fst.prodMk (continuous_snd.fst))
    have h2 : Continuous (fun p : (E7 →L[ℝ] E7) × Alt 3 × Alt 3 => pullAlt p.1 p.2.2) :=
      (slv_contDiff_pullAlt2 (k := 3)).continuous.comp (continuous_fst.prodMk (continuous_snd.snd))
    have h3 := be_continuous_altInner3.comp (h1.prodMk h2)
    exact h3
  · intro A a b
    have h3 : ∀ w a b, inner3φ w a b = csnIn w altInner3 a b := fun _ _ _ => rfl
    beta_reduce
    rw [h3]
    exact csn_in_eq altInner3 (fun U hU x y => csn_altInner3_stab U hU x y) A a b

theorem be_continuousOn_inner2 :
    ContinuousOn (fun p : Alt 3 × Alt 2 × Alt 2 => inner2φ p.1 p.2.1 p.2.2) {p | IsPositive p.1} := by
  refine be_localFrame (fun L a b => altInner2 (pullAlt L a) (pullAlt L b)) ?_
    (fun w a b => inner2φ w a b) ?_
  · have hp : Continuous (fun q : (E7 →L[ℝ] Alt 3 → Alt 3) => q) := continuous_id
    have h1 : Continuous (fun p : (E7 →L[ℝ] E7) × Alt 2 × Alt 2 => pullAlt p.1 p.2.1) :=
      (slv_contDiff_pullAlt2 (k := 2)).continuous.comp (continuous_fst.prodMk (continuous_snd.fst))
    have h2 : Continuous (fun p : (E7 →L[ℝ] E7) × Alt 2 × Alt 2 => pullAlt p.1 p.2.2) :=
      (slv_contDiff_pullAlt2 (k := 2)).continuous.comp (continuous_fst.prodMk (continuous_snd.snd))
    have h3 := be_continuous_altInner2.comp (h1.prodMk h2)
    exact h3
  · intro A a b
    have h3 : ∀ w a b, inner2φ w a b = csnIn w altInner2 a b := fun _ _ _ => rfl
    beta_reduce
    rw [h3]
    exact csn_in_eq altInner2 (fun U hU x y => csn_altInner2_stab U hU x y) A a b

theorem be_continuous_curryLeft {n : ℕ} (Z : E7) :
    Continuous (fun w : Alt (n + 1) => (w.curryLeft Z : Alt n)) :=
  (ContinuousLinearMap.apply ℝ (Alt n) Z).continuous.comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E7) (F := ℝ) (n := n)).continuous

abbrev BeX := Alt 3 × Alt 5 × Alt 4 × Alt 3

set_option maxHeartbeats 800000 in
theorem be_continuousOn_star52 :
    ContinuousOn (fun p : Alt 3 × Alt 5 => starφ p.1 five_add_two p.2) {p : Alt 3 × Alt 5 | IsPositive p.1} :=
  (slv_contDiffOn_starφ (k := 5) (l := 2) five_add_two).continuousOn

theorem be_continuousOn_gaugeAlg (Z : E7) :
    ContinuousOn (fun p : BeX => slvGaugeAlg p.1 Z p.2.1 p.2.2.1 p.2.2.2) {p : BeX | IsPositive p.1} := by
  have hst : ContinuousOn (fun p : BeX => starφ p.1 five_add_two p.2.1) {p : BeX | IsPositive p.1} := by
    have h1 : ContinuousOn (fun p : BeX => (p.1, p.2.1)) {p : BeX | IsPositive p.1} :=
      (continuous_fst.prodMk continuous_snd.fst).continuousOn
    have hm : Set.MapsTo (fun p : BeX => (p.1, p.2.1)) {p : BeX | IsPositive p.1}
        {p : Alt 3 × Alt 5 | IsPositive p.1} := fun p hp => hp
    have := be_continuousOn_star52.comp h1 hm
    exact this
  have ho : ContinuousOn (fun p : BeX => opTφ p.1 p.2.2.2) {p : BeX | IsPositive p.1} := by
    have h1 : ContinuousOn (fun p : BeX => (p.1, p.2.2.2)) {p : BeX | IsPositive p.1} :=
      (continuous_fst.prodMk continuous_snd.snd.snd).continuousOn
    have hm : Set.MapsTo (fun p : BeX => (p.1, p.2.2.2)) {p : BeX | IsPositive p.1}
        {p : Alt 3 × Alt 3 | IsPositive p.1} := fun p hp => hp
    have := slv_contDiffOn_opTφ.continuousOn.comp h1 hm
    exact this
  have hc2 : Continuous (fun p : BeX => p.1.curryLeft Z) :=
    (be_continuous_curryLeft (n := 2) Z).comp continuous_fst
  have hc3 : Continuous (fun p : BeX => p.2.2.1.curryLeft Z) :=
    (be_continuous_curryLeft (n := 3) Z).comp continuous_snd.snd.fst
  have g1 : ContinuousOn (fun p : BeX => (p.1, p.1.curryLeft Z, -(starφ p.1 five_add_two p.2.1)))
      {p : BeX | IsPositive p.1} :=
    continuousOn_fst.prodMk (hc2.continuousOn.prodMk hst.neg)
  have g2 : ContinuousOn (fun p : BeX => (p.1, p.2.2.1.curryLeft Z, opTφ p.1 p.2.2.2))
      {p : BeX | IsPositive p.1} :=
    continuousOn_fst.prodMk (hc3.continuousOn.prodMk ho)
  have m1 : Set.MapsTo (fun p : BeX => (p.1, p.1.curryLeft Z, -(starφ p.1 five_add_two p.2.1)))
      {p : BeX | IsPositive p.1} {q : Alt 3 × Alt 2 × Alt 2 | IsPositive q.1} := fun p hp => hp
  have m2 : Set.MapsTo (fun p : BeX => (p.1, p.2.2.1.curryLeft Z, opTφ p.1 p.2.2.2))
      {p : BeX | IsPositive p.1} {q : Alt 3 × Alt 3 × Alt 3 | IsPositive q.1} := fun p hp => hp
  have t1 := be_continuousOn_inner2.comp g1 m1
  have t2 := be_continuousOn_inner3.comp g2 m2
  exact t1.add t2

theorem be_prod_eq (a b : E7 →L[ℝ] Alt 3) :
    a.prod b = (ContinuousLinearMap.inl ℝ (Alt 3) (Alt 3)).comp a +
      (ContinuousLinearMap.inr ℝ (Alt 3) (Alt 3)).comp b := by
  ext x <;> simp

theorem be_extDeriv_comp_eq {m : ℕ} (F : Alt 3 × Alt 3 → Alt m) {f g : E7 → Alt 3} {y : E7}
    (hF : DifferentiableAt ℝ F (f y, g y)) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    extDeriv (fun q => F (f q, g q)) y =
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ F (f y, g y)).comp ((fderiv ℝ f y).prod (fderiv ℝ g y))) := by
  unfold extDeriv
  congr 1
  exact (hF.hasFDerivAt.comp y (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).fderiv

theorem be_extDeriv_comp_tendsto {m : ℕ} (F : Alt 3 × Alt 3 → Alt m)
    {f0 g0 : E7 → Alt 3} {y : E7} (hF : ContDiffAt ℝ 1 F (f0 y, g0 y))
    (hf0 : DifferentiableAt ℝ f0 y) (hg0 : DifferentiableAt ℝ g0 y)
    {fn gn : ℕ → E7 → Alt 3}
    (hfn : ∀ᶠ n in atTop, DifferentiableAt ℝ (fn n) y)
    (hgn : ∀ᶠ n in atTop, DifferentiableAt ℝ (gn n) y)
    (h1 : Tendsto (fun n => fn n y) atTop (𝓝 (f0 y)))
    (h2 : Tendsto (fun n => gn n y) atTop (𝓝 (g0 y)))
    (h3 : Tendsto (fun n => fderiv ℝ (fn n) y) atTop (𝓝 (fderiv ℝ f0 y)))
    (h4 : Tendsto (fun n => fderiv ℝ (gn n) y) atTop (𝓝 (fderiv ℝ g0 y))) :
    Tendsto (fun n => extDeriv (fun q => F (fn n q, gn n q)) y) atTop
      (𝓝 (extDeriv (fun q => F (f0 q, g0 q)) y)) := by
  have hp : Tendsto (fun n => (fn n y, gn n y)) atTop (𝓝 (f0 y, g0 y)) := h1.prodMk_nhds h2
  have hev : ∀ᶠ n in atTop, DifferentiableAt ℝ F (fn n y, gn n y) :=
    hp.eventually ((hF.eventually (by simp)).mono fun z hz =>
      hz.differentiableAt (by simp))
  have hFd : DifferentiableAt ℝ F (f0 y, g0 y) := hF.differentiableAt (by simp)
  have hDF : ContinuousAt (fderiv ℝ F) (f0 y, g0 y) :=
    (hF.fderiv_right (m := 0) (by simp)).continuousAt
  have hDF' : Tendsto (fun n => fderiv ℝ F (fn n y, gn n y)) atTop (𝓝 (fderiv ℝ F (f0 y, g0 y))) :=
    hDF.tendsto.comp hp
  have hcomp : Continuous (fun q : ((Alt 3 × Alt 3) →L[ℝ] Alt m) × (E7 →L[ℝ] Alt 3) × (E7 →L[ℝ] Alt 3) =>
      q.1.comp (q.2.1.prod q.2.2)) := by
    simp only [be_prod_eq]
    exact continuous_fst.clm_comp ((continuous_const.clm_comp continuous_snd.fst).add
      (continuous_const.clm_comp continuous_snd.snd))
  have h5 := ((be_alt_continuous m).tendsto _).comp
    ((hcomp.tendsto (fderiv ℝ F (f0 y, g0 y), fderiv ℝ f0 y, fderiv ℝ g0 y)).comp
      (hDF'.prodMk_nhds (h3.prodMk_nhds h4)))
  rw [be_extDeriv_comp_eq F hFd hf0 hg0]
  refine h5.congr' ?_
  filter_upwards [hev, hfn, hgn] with n hn1 hn2 hn3
  rw [be_extDeriv_comp_eq F hn1 hn2 hn3]
  rfl


theorem be_at_mext {k : ℕ} (f : E7 → Alt k) (p : E7) :
    atPoint (k := k + 1) (TauCeti.mextDeriv (M := E7) (f : TauCeti.RoughForm 𝓘₇ E7 ℝ k)) p =
      extDeriv f p := TauCeti.mextDeriv_eq_extDeriv _ p

theorem be_dT_tendsto {f0 g0 : E7 → Alt 3} {y : E7} (hpos : IsPositive (f0 y))
    (hf0 : DifferentiableAt ℝ f0 y) (hg0 : DifferentiableAt ℝ g0 y)
    {fn gn : ℕ → E7 → Alt 3}
    (hfn : ∀ᶠ n in atTop, DifferentiableAt ℝ (fn n) y)
    (hgn : ∀ᶠ n in atTop, DifferentiableAt ℝ (gn n) y)
    (h1 : Tendsto (fun n => fn n y) atTop (𝓝 (f0 y)))
    (h2 : Tendsto (fun n => gn n y) atTop (𝓝 (g0 y)))
    (h3 : Tendsto (fun n => fderiv ℝ (fn n) y) atTop (𝓝 (fderiv ℝ f0 y)))
    (h4 : Tendsto (fun n => fderiv ℝ (gn n) y) atTop (𝓝 (fderiv ℝ g0 y))) :
    Tendsto (fun n => dTComponents (M := E7) (fn n) (gn n) y) atTop
      (𝓝 (dTComponents (M := E7) f0 g0 y)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have hmem : (f0 y, g0 y) ∈ {p : Alt 3 × Alt 3 | IsPositive p.1} := hpos
  have hF1 : ContDiffAt ℝ 1 (fun p : Alt 3 × Alt 3 => (fderiv ℝ Theta p.1 p.2 : Alt 4)) (f0 y, g0 y) :=
    (csn_contDiffOn_fderivTheta.contDiffAt (hUo.mem_nhds hmem)).of_le (by simp)
  have hF2 : ContDiffAt ℝ 1 (fun p : Alt 3 × Alt 3 => starφ p.1 three_add_four (opTφ p.1 p.2))
      (f0 y, g0 y) :=
    (slv_contDiffOn_starOpT.contDiffAt (hUo.mem_nhds hmem)).of_le (by simp)
  have hp : IsPositive (f0 y) := hpos
  have hnhds : {p : Alt 5 × Alt 3 × Alt 4 × Alt 3 | True} = Set.univ := rfl
  have hd1 : Tendsto (fun n => extDeriv (gn n) y) atTop (𝓝 (extDeriv g0 y)) :=
    ((be_alt_continuous 3).tendsto _).comp h4
  have hd2 : Tendsto (fun n => extDeriv (fn n) y) atTop (𝓝 (extDeriv f0 y)) :=
    ((be_alt_continuous 3).tendsto _).comp h3
  have e5 := be_extDeriv_comp_tendsto (fun p : Alt 3 × Alt 3 =>
    starφ p.1 three_add_four (opTφ p.1 p.2)) hF2 hf0 hg0 hfn hgn h1 h2 h3 h4
  have e4 := be_extDeriv_comp_tendsto (fun p : Alt 3 × Alt 3 =>
    (fderiv ℝ Theta p.1 p.2 : Alt 4)) hF1 hf0 hg0 hfn hgn h1 h2 h3 h4
  unfold dTComponents
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · simpa only [be_at_mext (k := 3)] using hd1
  · simpa only [be_at_mext (k := 4)] using e4
  · show Tendsto (fun n => ∑ i, gaugeFun (fn n) (fun q => opTφ (fn n q) (gn n q)) y (E7.e i) •
        ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i)) atTop
      (𝓝 (∑ i, gaugeFun f0 (fun q => opTφ (f0 q) (g0 q)) y (E7.e i) •
        ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i)))
    refine tendsto_finsetSum _ fun i _ => Tendsto.smul_const ?_ _
    have hc := (be_continuousOn_gaugeAlg (E7.e i)).continuousAt
      (show {p : BeX | IsPositive p.1} ∈ 𝓝 (f0 y, extDeriv (fun q => starφ (f0 q) three_add_four
          (opTφ (f0 q) (g0 q))) y, extDeriv f0 y, g0 y) from
        (isOpen_setOf_isPositive.preimage continuous_fst).mem_nhds hpos)
    have htup : Tendsto (fun n => (fn n y, extDeriv (fun q => starφ (fn n q) three_add_four
          (opTφ (fn n q) (gn n q))) y, extDeriv (fn n) y, gn n y)) atTop
        (𝓝 (f0 y, extDeriv (fun q => starφ (f0 q) three_add_four
          (opTφ (f0 q) (g0 q))) y, extDeriv f0 y, g0 y)) :=
      h1.prodMk_nhds (e5.prodMk_nhds (hd2.prodMk_nhds h2))
    have key : ∀ f g : E7 → Alt 3, gaugeFun f (fun q => opTφ (f q) (g q)) y (E7.e i) =
        slvGaugeAlg (f y) (E7.e i) (extDeriv (fun q => starφ (f q) three_add_four
          (opTφ (f q) (g q))) y) (extDeriv f y) (g y) := fun f g => by
      refine (slv_gaugeFun_eq f g y (E7.e i)).trans ?_
      have a5 : atPoint (k := 5) (TauCeti.mextDeriv (slvStarT (M := E7) f g)) y =
          extDeriv (fun q => starφ (f q) three_add_four (opTφ (f q) (g q))) y :=
        be_at_mext (k := 4) (fun q => starφ (f q) three_add_four (opTφ (f q) (g q))) y
      have a4 : atPoint (k := 4) (TauCeti.mextDeriv (M := E7) f) y = extDeriv f y :=
        be_at_mext (k := 3) f y
      rw [a5, a4]
      rfl
    have hT := hc.tendsto.comp htup
    have hT' := hT.congr (fun n => (key (fn n) (gn n)).symm)
    rw [key f0 g0]
    exact hT'


open Models Construction

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem be_adm_point (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : FlatSeq H i x) {φs : ℕ → ℕ} (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) {y : E7} (hy : y ∈ Lᶜ) :
    ∃ d > 0, d ≤ infDist y L ∧ ∀ᶠ n in atTop, y ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧
      d ≤ infDist y (S.m (φs n)).L ∧ infDist y (S.m (φs n)).L ≤ 2 * infDist y L := by
  have hR := S.hR.comp hφs.tendsto_atTop
  have he := S.he.comp hφs.tendsto_atTop
  have hlow : ∀ᶠ n in atTop, 1 - S.e (φs n) ≤ infDist (0 : E7) (S.m (φs n)).L := by
    filter_upwards [hR.eventually_gt_atTop 0] with n hRn
    obtain ⟨-, h2, ⟨h0, h00⟩, -⟩ := S.charts (φs n)
    have hrad : 0 < (S.m (φs n)).rad 0 := by
      unfold FlatModel.rad
      have : 0 < 1 / S.R (φs n) := by
        have : 0 < S.R (φs n) := hRn
        positivity
      exact lt_min one_pos (by linarith [h0.2])
    have hb := (h2 0 h0).2 0 (Metric.mem_ball_self hrad)
    rw [h00, div_self ((D (i (φs n))).ρ_pos (x (φs n))).ne'] at hb
    rw [abs_le] at hb
    have hd : 1 - S.e (φs n) ≤ (S.m (φs n)).dInf 0 := by linarith [hb.2]
    refine hd.trans ?_
    unfold FlatModel.dInf
    cases hc : (S.m (φs n)).cap with
    | none => exact le_rfl
    | some d => exact min_le_left _ _
  have hne : L.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    have h0 := (tendstoLocallyUniformlyOn_univ.2 hdist).tendsto_at (Set.mem_univ (0 : E7))
    rw [hE, Metric.infDist_empty] at h0
    have h1 : Tendsto (fun n => 1 - S.e (φs n)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub he
    have := le_of_tendsto_of_tendsto h1 h0 hlow
    linarith
  have hd0 : 0 < infDist y L := (hL.notMem_iff_infDist_pos hne).1 hy
  have hy' := (tendstoLocallyUniformlyOn_univ.2 hdist).tendsto_at (Set.mem_univ y)
  have hev := hy'.eventually (Ioo_mem_nhds (show infDist y L / 2 < infDist y L by linarith)
    (show infDist y L < 2 * infDist y L by linarith))
  refine ⟨infDist y L / 2, by positivity, by linarith, ?_⟩
  filter_upwards [hev, hR.eventually_ge_atTop (max ‖y‖ (2 / infDist y L))] with n hn hRn
  have hRpos : 0 < S.R (φs n) :=
    lt_of_lt_of_le (lt_max_of_lt_right (by positivity)) hRn
  refine ⟨⟨(le_max_left _ _).trans hRn, ?_⟩, hn.1.le, hn.2.le⟩
  rw [div_le_iff₀ hRpos]
  have : 2 / infDist y L ≤ S.R (φs n) := (le_max_right _ _).trans hRn
  rw [div_le_iff₀ hd0] at this
  nlinarith [hn.1]

theorem be_ofReal_le_max {a b : ℝ} (h : ENNReal.ofReal a ≤ ENNReal.ofReal b) : a ≤ max b 0 := by
  rcases ENNReal.ofReal_le_ofReal_iff'.1 h with h | h
  · exact h.trans (le_max_left _ _)
  · exact h.trans (le_max_right _ _)

theorem be_norm_fderiv_le_holderENormOn_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {S : Set E7} (f : E7 → F) {p : E7} (hp : p ∈ S) :
    ENNReal.ofReal ‖fderiv ℝ f p‖ ≤ holderENormOn 1 α S f := by
  rw [holderENormOn_one_eq]
  have h : ENNReal.ofReal ‖fderiv ℝ f p‖ ≤ ⨆ x ∈ S, ‖fderiv ℝ f x‖ₑ := by
    rw [ofReal_norm_eq_enorm]
    exact le_iSup₂ (f := fun x (_ : x ∈ S) => ‖fderiv ℝ f x‖ₑ) p hp
  exact h.trans (le_add_self.trans le_self_add)

/-- Convergence of continuous linear maps `E7 → Alt 3` from norm estimates. -/
theorem be_tendsto_clm {f : ℕ → E7 →L[ℝ] Alt 3} {g : E7 →L[ℝ] Alt 3}
    (h : ∀ e > 0, ∀ᶠ n in atTop, ‖f n - g‖ ≤ e) : Tendsto f atTop (𝓝 g) := by
  have key : Tendsto (fun n => ‖f n - g‖) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · exact Eventually.of_forall fun n => lt_of_lt_of_le ha (ContinuousLinearMap.opNorm_nonneg _)
    · exact (h (a / 2) (half_pos ha)).mono fun n hn => by linarith
  exact (@tendsto_iff_norm_sub_tendsto_zero ℕ (E7 →L[ℝ] Alt 3) _ f atTop g).2 key

end Existence
end EinsteinSmallDiameter
