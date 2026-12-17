import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxB1
import EinsteinSmallDiameter.Approx.ShellSplitAuxWT
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph

/-!
# `ShellSplitAux4`: existence of the Taub–NUT triple `W^TN_Y` on `Y` (lemma `exists_WTNY` of `ShellSplit`)

`α_j = χ(|z|²)·(θ∧dx_j − V dx_{j+1}∧dx_{j+2})` is a smooth `Q₈`-invariant form on `ℂ²`, vanishing for `|z|² < 3R₁/2`;
it descends along the local diffeomorphism `endMap : {|z|²>R₁} → Y` (`descent_exists`) to a smooth form on `Y`.
-/

open scoped ContDiff ComplexConjugate Manifold
open TopologicalSpace

namespace EinsteinSmallDiameter
namespace Approx
namespace ShellWT
open Construction AHEndModel AHEndAux

/-- `v ↦ a Re v₁ + b Im v₁ + c Re v₂ + d Im v₂`. -/
noncomputable def lin4 (a b c d : ℝ) : C2 →L[ℝ] ℝ :=
  a • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) + b • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
    c • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) + d • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem lin4_apply (a b c d : ℝ) (v : C2) : lin4 a b c d v = a * v.1.re + b * v.1.im + c * v.2.re + d * v.2.im := by
  simp [lin4]

theorem contDiffAt_lin4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {a b c d : X → ℝ}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x) (hd : ContDiffAt ℝ ∞ d x) :
    ContDiffAt ℝ ∞ (fun x => lin4 (a x) (b x) (c x) (d x)) x := by
  unfold lin4
  exact (((ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)).add (hc.smul contDiffAt_const)).add
    (hd.smul contDiffAt_const)

/-- the covector `θ(z)`. -/
noncomputable def thL (z : C2) : C2 →L[ℝ] ℝ :=
  lin4 (-4 * z.1.im / sqNorm z) (4 * z.1.re / sqNorm z) (-4 * z.2.im / sqNorm z) (4 * z.2.re / sqNorm z)

/-- the covectors `dx_j(z)` (explicit). -/
noncomputable def dxL : Fin 3 → C2 → (C2 →L[ℝ] ℝ)
  | 0, p => lin4 (2 * p.2.re) (2 * p.2.im) (2 * p.1.re) (2 * p.1.im)
  | 1, p => lin4 (2 * p.2.im) (-2 * p.2.re) (-2 * p.1.im) (2 * p.1.re)
  | 2, p => lin4 (2 * p.1.re) (2 * p.1.im) (-2 * p.2.re) (-2 * p.2.im)

theorem thL_apply (z v : C2) : thL z v = theta z v := by
  unfold thL theta
  rw [lin4_apply]
  simp [Complex.mul_im]
  ring

theorem dxL_apply (j : Fin 3) (z v : C2) : dxL j z v = dx j z v := by
  fin_cases j
  · simp [dxL, lin4_apply, dx_zero]; ring
  · simp [dxL, lin4_apply, dx_one]; ring
  · simp [dxL, lin4_apply, dx_two]; ring


/-- a covector as an alternating map of degree one on `ℂ²`. -/
noncomputable def al1C (u : C2 →L[ℝ] ℝ) : C2 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ C2 ℝ (0 : Fin 1) u

/-- `u ∧ v` on `ℂ²`. -/
noncomputable def wC (u v : C2 →L[ℝ] ℝ) : C2 [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 1) (al1C u) (al1C v)

theorem wC_apply (u v : C2 →L[ℝ] ℝ) (a b : C2) : wC u v ![a, b] = u a * v b - u b * v a := by
  simp [wC, al1C]

theorem contDiffAt_wC {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {f g : X → C2 →L[ℝ] ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun w => wC (f w) (g w)) x := by
  have hc : ContDiff ℝ ∞ (fun u : C2 →L[ℝ] ℝ => al1C u) := by
    let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)
    exact e.contDiff
  have h1 : ∀ {f : X → C2 →L[ℝ] ℝ}, ContDiffAt ℝ ∞ f x → ContDiffAt ℝ ∞ (fun w => al1C (f w)) x :=
    fun hf => (hc.contDiffAt).comp x hf
  have := ContDiffAt.pairedWedge (μ := fun _ : X => ContinuousLinearMap.mul ℝ ℝ) contDiffAt_const (h1 hf) (h1 hg)
  simpa only [wC, ContinuousAlternatingMap.wedge_def] using this

/-- the cut-off `χ(t)`: `0` for `t ≤ 3R/2`, `1` for `t ≥ 2R`. -/
noncomputable def chiR (R t : ℝ) : ℝ := Real.smoothTransition (2 * t / R - 3)

/-- the (cut-off) Taub–NUT triple as a form on `ℂ²`. -/
noncomputable def alpha0 (R : ℝ) (j : Fin 3) (z : C2) : C2 [⋀^Fin 2]→L[ℝ] ℝ :=
  chiR R (sqNorm z) • (wC (thL z) (dxL j z) - Vfun z • wC (dxL (j + 1) z) (dxL (j + 2) z))

theorem alpha0_apply (R : ℝ) (j : Fin 3) (z v w : C2) :
    alpha0 R j z ![v, w] = chiR R (sqNorm z) * WTN j z v w := by
  simp only [alpha0, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, wC_apply,
    thL_apply, dxL_apply, smul_eq_mul, WTN]
  try ring

theorem contDiff_chiR (R : ℝ) (hR : 0 < R) : ContDiff ℝ ∞ (fun z : C2 => chiR R (sqNorm z)) := by
  unfold chiR
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul sqNorm_contDiff).div_const R |>.sub contDiff_const)

theorem contDiff_alpha0 (R : ℝ) (hR : 0 < R) (j : Fin 3) : ContDiff ℝ ∞ (alpha0 R j) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : sqNorm z = 0
  · have hev : ∀ᶠ w in nhds z, sqNorm w < 3 * R / 2 := by
      have : sqNorm z < 3 * R / 2 := by rw [hz]; linarith
      exact (sqNorm_contDiff.continuous.continuousAt).eventually (gt_mem_nhds this)
    refine (contDiffAt_const (c := (0 : C2 [⋀^Fin 2]→L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with w hw
    have : chiR R (sqNorm w) = 0 := by
      unfold chiR
      apply Real.smoothTransition.zero_of_nonpos
      rw [sub_nonpos, div_le_iff₀ hR]; linarith
    simp [alpha0, this]
  · have s := sqNorm_contDiff
    have re1 : ContDiff ℝ ∞ (fun w : C2 => w.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
    have im1 : ContDiff ℝ ∞ (fun w : C2 => w.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
    have re2 : ContDiff ℝ ∞ (fun w : C2 => w.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
    have im2 : ContDiff ℝ ∞ (fun w : C2 => w.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
    have dv : ∀ f : C2 → ℝ, ContDiff ℝ ∞ f → ContDiffAt ℝ ∞ (fun w => f w / sqNorm w) z :=
      fun f hf => hf.contDiffAt.div s.contDiffAt hz
    have hth : ContDiffAt ℝ ∞ thL z := by
      unfold thL
      exact contDiffAt_lin4 (dv _ ((contDiff_const.mul im1))) (dv _ (contDiff_const.mul re1))
        (dv _ (contDiff_const.mul im2)) (dv _ (contDiff_const.mul re2))
    have hdx : ∀ i : Fin 3, ContDiffAt ℝ ∞ (dxL i) z := by
      intro i
      fin_cases i
      · exact (contDiffAt_lin4 (contDiff_const.mul re2).contDiffAt (contDiff_const.mul im2).contDiffAt
          (contDiff_const.mul re1).contDiffAt (contDiff_const.mul im1).contDiffAt :)
      · exact (contDiffAt_lin4 (contDiff_const.mul im2).contDiffAt (contDiff_const.mul re2).contDiffAt
          (contDiff_const.mul im1).contDiffAt (contDiff_const.mul re1).contDiffAt :)
      · exact (contDiffAt_lin4 (contDiff_const.mul re1).contDiffAt (contDiff_const.mul im1).contDiffAt
          (contDiff_const.mul re2).contDiffAt (contDiff_const.mul im2).contDiffAt :)
    have hV : ContDiffAt ℝ ∞ Vfun z := by
      unfold Vfun
      exact contDiffAt_const.sub ((contDiffAt_const).div s.contDiffAt hz)
    have hc := (contDiff_chiR R hR).contDiffAt (x := z)
    unfold alpha0
    exact hc.smul ((contDiffAt_wC hth (hdx j)).sub (hV.smul (contDiffAt_wC (hdx _) (hdx _))))


/-- multiplication by a complex number on `ℂ²`, as a real-linear map. -/
noncomputable def cmulL (c : ℂ) : C2 →L[ℝ] C2 := (c • ContinuousLinearMap.id ℂ C2).restrictScalars ℝ

/-- `J` as a real-linear map. -/
noncomputable def JL : C2 →L[ℝ] C2 :=
  (-(Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).prod
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

theorem JL_apply (z : C2) : JL z = Jq z := by
  simp [JL, Jq, EndModel.J]

/-- the deck transformations `z ↦ iᵏ z`, `z ↦ iᵏ J z`. -/
noncomputable def tauL (i : ℕ × Bool) : C2 →L[ℝ] C2 :=
  (cmulL (Complex.I ^ i.1)).comp (if i.2 then JL else ContinuousLinearMap.id ℝ C2)

theorem tauL_apply (i : ℕ × Bool) (z : C2) :
    tauL i z = Complex.I ^ i.1 • (if i.2 then Jq z else z) := by
  rcases i with ⟨k, b⟩
  cases b <;> simp [tauL, cmulL, JL_apply]

theorem sqNorm_pow_smul (k : ℕ) (z : C2) : sqNorm (Complex.I ^ k • z) = sqNorm z := by
  simp [sqNorm, Complex.normSq_mul, map_pow]

theorem sqNorm_tauL (i : ℕ × Bool) (z : C2) : sqNorm (tauL i z) = sqNorm z := by
  rw [tauL_apply, sqNorm_pow_smul]
  split_ifs
  · exact sqNorm_J z
  · rfl

theorem endMap_tauL (AH : AtiyahHitchinData) (i : ℕ × Bool) (z : C2) (hz : AH.R₁ < sqNorm z) :
    AH.endMap (tauL i z) = AH.endMap z := by
  have h2 : AH.R₁ < sqNorm (tauL i z) := by rw [sqNorm_tauL]; exact hz
  refine ((AH.endMap_eq_iff z (tauL i z) hz h2).2 ?_).symm
  rcases i with ⟨k, b⟩
  refine ⟨k, ?_⟩
  cases b
  · left; simpa [tauL_apply] using (tauL_apply (k, false) z)
  · right; simpa [tauL_apply] using (tauL_apply (k, true) z)

/-- the deck transformation on the open set `{|z|² > R₁}`. -/
noncomputable def sigmaU (AH : AtiyahHitchinData) (i : ℕ × Bool) (x : endOpen AH) : endOpen AH :=
  ⟨tauL i x.1, by
    show AH.R₁ < sqNorm (tauL i x.1)
    rw [sqNorm_tauL]; exact x.2⟩

theorem contMDiff_sigmaU (AH : AtiyahHitchinData) (i : ℕ × Bool) :
    ContMDiff 𝓘(ℝ, C2) 𝓘(ℝ, C2) ∞ (sigmaU AH i) := by
  refine ContMDiff.of_comp_isLocalDiffeomorph (TauCeti.isLocalDiffeomorph_subtype_val (U := endOpen AH))
    (Continuous.subtype_mk ((tauL i).continuous.comp continuous_subtypeVal) _) ?_
  exact ((tauL i).contDiff.contMDiff).comp contMDiff_subtypeVal

theorem mfderiv_sigmaU (AH : AtiyahHitchinData) (i : ℕ × Bool) (x : endOpen AH)
    (v : TangentSpace 𝓘(ℝ, C2) x) :
    (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, C2) (sigmaU AH i) x v : C2) = tauL i (v : C2) := by
  have hσ : MDifferentiableAt 𝓘(ℝ, C2) 𝓘(ℝ, C2) (sigmaU AH i) x :=
    (contMDiff_sigmaU AH i).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt 𝓘(ℝ, C2) 𝓘(ℝ, C2) (Subtype.val : endOpen AH → C2) (sigmaU AH i x) :=
    (contMDiff_subtypeVal (I := 𝓘(ℝ, C2)) (n := ∞) (U := endOpen AH)).mdifferentiableAt (by simp)
  have hval2 : MDifferentiableAt 𝓘(ℝ, C2) 𝓘(ℝ, C2) (Subtype.val : endOpen AH → C2) x :=
    (contMDiff_subtypeVal (I := 𝓘(ℝ, C2)) (n := ∞) (U := endOpen AH)).mdifferentiableAt (by simp)
  have hc1 := mfderiv_comp x hval hσ
  have hc2 := mfderiv_comp x ((tauL i).differentiableAt.mdifferentiableAt (x := x.1)) hval2
  have e : (Subtype.val ∘ sigmaU AH i : endOpen AH → C2) = (tauL i) ∘ Subtype.val := rfl
  rw [e] at hc1
  have h3 := congrArg (fun L => L v) (hc1.symm.trans hc2)
  simp only [ContinuousLinearMap.comp_apply] at h3
  rw [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.mfderiv_subtype_val] at h3
  rw [mfderiv_eq_fderiv, (tauL i).fderiv] at h3
  exact h3


theorem isLocalDiffeomorph_endS (AH : AtiyahHitchinData) :
    IsLocalDiffeomorph 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ (endS AH) := fun x =>
  (AH.endMap_localDiffeo ⟨x.1, x.2⟩).comp (hf := TauCeti.isLocalDiffeomorph_subtype_val (U := endOpen AH) x)

/-- **Descent** of a `Q₈`-invariant smooth form of `ℂ²`, vanishing for `|z|² < 3R₁/2`, to `Y`. -/
theorem descent_exists (AH : AtiyahHitchinData) (α₀ : C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ)
    (hsm : ContDiff ℝ ∞ α₀)
    (hinv : ∀ (i : ℕ × Bool) (z : C2) (u : Fin 2 → C2), α₀ (tauL i z) (fun l => tauL i (u l)) = α₀ z u)
    (hvan : ∀ z, sqNorm z < 3 * AH.R₁ / 2 → α₀ z = 0) :
    ∃ WT : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 2, TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ WT ∧
      ∀ (z : C2), AH.R₁ < sqNorm z → ∀ u : Fin 2 → C2,
        WT (AH.endMap z) (fun l => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (u l)) = α₀ z u := by
  classical
  have hR : 0 < AH.R₁ := by linarith [AH.two_lt_R₁]
  let αU : TauCeti.RoughForm 𝓘(ℝ, C2) (endOpen AH) ℝ 2 := fun x => α₀ x.1
  have hαsm : TauCeti.IsSmoothForm 𝓘(ℝ, C2) ∞ αU :=
    (TauCeti.isSmoothForm_opens_iff (U := endOpen AH) (ω₀ := α₀) (fun x => rfl)).2 hsm.contDiffOn
  have hf := isLocalDiffeomorph_endS AH
  have hinvU : ∀ i, TauCeti.mpullback 𝓘(ℝ, C2) 𝓘(ℝ, C2) (sigmaU AH i) αU = αU := by
    intro i
    funext x
    ext u
    rw [TauCeti.mpullback_apply]
    have : (fun l => (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, C2) (sigmaU AH i) x (u l) : C2)) = fun l => tauL i (u l : C2) :=
      funext fun l => mfderiv_sigmaU AH i x (u l)
    show α₀ (tauL i x.1) (fun l => (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, C2) (sigmaU AH i) x (u l) : C2)) = α₀ x.1 u
    rw [this]
    exact hinv i x.1 u
  obtain ⟨β, hβ⟩ := (hf.exists_mpullback_eq_iff (by simp) (σ := sigmaU AH)
    (fun i => (contMDiff_sigmaU AH i).mdifferentiable (by simp))
    (fun i => funext fun x => endMap_tauL AH i x.1 x.2)
    (fun x y hxy => by
      obtain ⟨k, hk⟩ := (AH.endMap_eq_iff x.1 y.1 x.2 y.2).1 hxy
      rcases hk with hk | hk
      · right; exact ⟨(k, false), Subtype.ext (by simp [sigmaU, tauL_apply, hk])⟩
      · right; exact ⟨(k, true), Subtype.ext (by simp [sigmaU, tauL_apply, hk])⟩)
    (α := αU)).2 hinvU
  let WT : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 2 := fun y => if AH.R₁ < AH.r y then β y else 0
  have hr_open : IsOpen {y : AH.Y | AH.R₁ < AH.r y} := isOpen_lt continuous_const AH.r_continuous
  refine ⟨WT, ?_, ?_⟩
  · rw [TauCeti.isSmoothForm_def]
    intro y
    by_cases hy : AH.R₁ < AH.r y
    · obtain ⟨z, hz, rfl⟩ := AH.endMap_surj y hy
      let x : endOpen AH := ⟨z, hz⟩
      have hev : ∀ᶠ y' in nhds (endS AH x), AH.R₁ < AH.r y' := hr_open.mem_nhds hy
      have hs := ((hf x).contMDiffAt_mpullback_form_iff (m := ∞) (by simp)).1
        (by rw [hβ]; exact hαsm.contMDiff x)
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y' hy'
      have hy'' : AH.R₁ < AH.r y' := hy'
      simp [WT, hy'']
    · have hlt : ∀ᶠ y' in nhds y, AH.r y' < 3 * AH.R₁ / 2 :=
        (isOpen_lt AH.r_continuous continuous_const).mem_nhds (by
          show AH.r y < 3 * AH.R₁ / 2
          linarith [not_lt.mp hy])
      have hz := (TauCeti.IsSmoothForm.zero (I := 𝓘(ℝ, E4)) (M := AH.Y) (F := ℝ) (k := 2) ∞).contMDiff y
      refine hz.congr_of_eventuallyEq ?_
      filter_upwards [hlt] with y' hy'
      have h0 : WT y' = 0 := by
        by_cases hy2 : AH.R₁ < AH.r y'
        · obtain ⟨z, hz2, rfl⟩ := AH.endMap_surj y' hy2
          let x : endOpen AH := ⟨z, hz2⟩
          have hzs : sqNorm z < 3 * AH.R₁ / 2 := by rw [← AH.r_endMap z hz2]; exact hy'
          have h1 : TauCeti.mpullback 𝓘(ℝ, C2) 𝓘(ℝ, E4) (endS AH) β x = 0 := by
            rw [hβ]; exact hvan z hzs
          have h2 := ((hf x).mpullback_apply_eq_zero_iff (by simp)).1 h1
          show (if AH.R₁ < AH.r (AH.endMap z) then β (AH.endMap z) else 0) = 0
          rw [if_pos hy2]; exact h2
        · show (if AH.R₁ < AH.r y' then β y' else 0) = 0
          rw [if_neg hy2]
      simp [h0]
  · intro z hz u
    let x : endOpen AH := ⟨z, hz⟩
    have hr : AH.R₁ < AH.r (AH.endMap z) := by rw [AH.r_endMap z hz]; exact hz
    have h1 : WT (AH.endMap z) = β (AH.endMap z) := if_pos hr
    rw [h1]
    have h2 := DFunLike.congr_fun (congrFun hβ x) (u : Fin 2 → TangentSpace 𝓘(ℝ, C2) x)
    have h3 : β (endS AH x) (fun l => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) (endS AH) x (u l)) = α₀ z u :=
      (TauCeti.mpullback_apply (I := 𝓘(ℝ, C2)) (I' := 𝓘(ℝ, E4)) (endS AH) β x
        (u : Fin 2 → TangentSpace 𝓘(ℝ, C2) x)).symm.trans h2
    have e : (fun l : Fin 2 => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) (endS AH) x (u l)) =
        fun l : Fin 2 => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (u l) :=
      funext fun l => mfderiv_endS_apply AH x (u l)
    rw [e] at h3
    exact h3


theorem WTN_pow (k : ℕ) (j : Fin 3) (z v w : C2) :
    WTN j (Complex.I ^ k • z) (Complex.I ^ k • v) (Complex.I ^ k • w) = WTN j z v w := by
  induction k generalizing z v w with
  | zero => simp
  | succ k ih =>
    have e : ∀ u : C2, Complex.I ^ (k + 1) • u = Complex.I ^ k • iMul u := by
      intro u
      rw [pow_succ, mul_smul]
      rfl
    rw [e z, e v, e w, ih, WTN_iMul]

theorem WTN_tauL (i : ℕ × Bool) (j : Fin 3) (z v w : C2) :
    WTN j (tauL i z) (tauL i v) (tauL i w) = WTN j z v w := by
  rcases i with ⟨k, b⟩
  cases b
  · simp only [tauL_apply, Bool.false_eq_true, if_false]
    exact WTN_pow k j z v w
  · simp only [tauL_apply, if_true]
    rw [WTN_pow, WTN_J]

theorem chiR_eq_zero (R t : ℝ) (hR : 0 < R) (ht : t ≤ 3 * R / 2) : chiR R t = 0 := by
  unfold chiR
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_le_iff₀ hR]; linarith

theorem chiR_eq_one (R t : ℝ) (hR : 0 < R) (ht : 2 * R ≤ t) : chiR R t = 1 := by
  unfold chiR
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ hR]; linarith

theorem alpha0_tauL (R : ℝ) (j : Fin 3) (i : ℕ × Bool) (z : C2) (u : Fin 2 → C2) :
    alpha0 R j (tauL i z) (fun l => tauL i (u l)) = alpha0 R j z u := by
  have hu : u = ![u 0, u 1] := by funext l; fin_cases l <;> rfl
  have hu' : (fun l => tauL i (u l)) = ![tauL i (u 0), tauL i (u 1)] := by funext l; fin_cases l <;> rfl
  rw [hu', hu]
  simp only [alpha0_apply, sqNorm_tauL, WTN_tauL]
  rfl

/-- **The Taub–NUT triple on `Y`.** (Statement of `ShellSplit.IsTNTriple`, spelled out.) -/
theorem exists_WTNY' (AH : AtiyahHitchinData) :
    ∃ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 2,
      (∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ (WT i)) ∧
      ∀ i z, 2 * AH.R₁ < sqNorm z → ∀ a b : Fin 4, WT i (AH.endMap z)
        ![mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis a), mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis b)] =
          WTN i z (basis a) (basis b) := by
  have hR : 0 < AH.R₁ := by linarith [AH.two_lt_R₁]
  have h : ∀ j : Fin 3, ∃ WT : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 2, TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ WT ∧
      ∀ (z : C2), AH.R₁ < sqNorm z → ∀ u : Fin 2 → C2,
        WT (AH.endMap z) (fun l => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (u l)) = alpha0 AH.R₁ j z u :=
    fun j => descent_exists AH (alpha0 AH.R₁ j) (contDiff_alpha0 AH.R₁ hR j)
      (fun i z u => alpha0_tauL AH.R₁ j i z u)
      (fun z hz => by simp [alpha0, chiR_eq_zero AH.R₁ _ hR hz.le])
  choose WT hsm hev using h
  refine ⟨WT, hsm, fun i z hz a b => ?_⟩
  have h1 := hev i z (by linarith [AH.two_lt_R₁]) ![basis a, basis b]
  have e : (fun l : Fin 2 => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (![basis a, basis b] l)) =
      ![mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis a), mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis b)] := by
    funext l; fin_cases l <;> rfl
  rw [e] at h1
  rw [h1, alpha0_apply, chiR_eq_one AH.R₁ _ hR hz.le, one_mul]

end ShellWT
end Approx
end EinsteinSmallDiameter
