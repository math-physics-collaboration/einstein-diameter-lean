import EinsteinSmallDiameter.Approx.CurvatureSmoothF
import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux1

/-!
# Helpers for `curvF_productMonopole`: the singular part of `𝔥`

* `phi_inv_notMem_wide`: in the tube `{r_P < 3L_T/8}` of the base plane of `Fm`, `Φ_F⁻¹ y` (`F ≠ Fm`) is off the planes of `σ`;
* `Gsigma_near`: near `N_σ`, `Gσ = −⋆_⊥dh̄^r + 2m̃h̄^rκ − ⋆_X d𝔥(X₀)`;
* `hreg = 𝔥 + 2g_s/|X|` is smooth on `|X| < L_T` (`arrayPot_regular`), `D𝔥 = D𝔥̂ + 2g_s⟪X,·⟫/|X|³`;
* `starXdh_decomp`: `⋆_X d𝔥 = (⋆_X d𝔥̂ with `𝔥̂` regular) + 2g_s|X|⁻³ Σ_k X_k dX_{k+1}∧dX_{k+2}`.
-/

open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CM
open Construction Nil Assembly.Potentials Curv.CS Curv.CD Filter


/-- Points of the wide tube of the base plane of `Fm` are not on a plane of another family `F ≠ Fm`:
`Φ_F⁻¹ y` is off the planes of `σ`. -/
lemma phi_inv_notMem_wide (P : Params) (Fm F : Fam) (hne : F ≠ Fm) (y : H)
    (hy : rPlane P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ y < 3 * P.LT / 8) :
    (Phi F)⁻¹ y ∉ planeSigma := by
  rintro ⟨a, b, c, hp, hmem⟩
  have hq : rPlane P.L2 P.L3 P.LT ⟨F, a, b, c, hp⟩ y < 3 * P.LT / 8 := by
    have : rPlane P.L2 P.L3 P.LT ⟨F, a, b, c, hp⟩ y = 0 :=
      (rPlane_eq_zero_iff P.L2_pos P.L3_pos P.LT_pos _ y).2 ⟨_, hmem, by simp⟩
    rw [this]; linarith [P.LT_pos]
  refine tubes_disjointW P.LT_pos P.L2_ge P.L3_ge ?_ y hy hq
  intro h
  exact hne (congrArg PlaneIdx.F h).symm

/-- `Gsigma` near the base plane `N_σ`: only the array `b = 0` contributes and its cut-off is `1`:
`Gσ = −⋆_⊥ dh̄^r + 2m̃ h̄^r κ − ⋆_X d𝔥(X₀)`. -/
lemma Gsigma_near (P : Params) (h23 : P.L2 = P.L3) (w : E6)
    (hw : ‖baseUnit P (toE6.symm w) - latPt (0, 0)‖ < 1 / 8) :
    Gsigma P (toE6.symm w) = -starPerp P (toE6.symm w) (dH (hbarReg P) (toE6.symm w)) +
      (2 * Scales.mt P * hbarReg P (toE6.symm w)) • kappa P (toE6.symm w) - starXdh P (0, 0) (toE6.symm w) := by
  unfold Gsigma
  have hsum : ∑' mn : ℤ × ℤ, GTerm P mn (toE6.symm w) = GTerm P (0, 0) (toE6.symm w) := by
    apply tsum_eq_single (0, 0)
    intro mn hmn
    apply GTerm_eq_zero_far P h23 mn w w _ (by simp)
    have hb : ‖baseUnit P (toE6.symm w)‖ < 1 / 8 := by
      simpa [latPt_zero] using hw
    have hl : (1 : ℝ) ≤ ‖latPt mn‖ := by
      obtain ⟨h1, h2⟩ := norm_latPt_ge mn
      by_contra hlt
      push Not at hlt
      apply hmn
      have a1 : |(mn.1 : ℝ)| < 1 := lt_of_le_of_lt h1 hlt
      have a2 : |(mn.2 : ℝ)| < 1 := lt_of_le_of_lt h2 hlt
      have b1 : mn.1 = 0 := by
        have : |mn.1| < 1 := by exact_mod_cast a1
        rw [abs_lt] at this; omega
      have b2 : mn.2 = 0 := by
        have : |mn.2| < 1 := by exact_mod_cast a2
        rw [abs_lt] at this; omega
      exact Prod.ext b1 b2
    have := norm_sub_norm_le (latPt mn) (baseUnit P (toE6.symm w))
    rw [norm_sub_rev] at this
    linarith
  have hchi : ∀ w' : E6, ‖baseUnit P (toE6.symm w') - latPt (0, 0)‖ < 1 / 8 → chiB P (0, 0) (toE6.symm w') = 1 := by
    intro w' hw'
    rw [chiB_eq P h23]
    exact cutoff_of_le (by linarith)
  have hd : dH (chiB P (0, 0)) (toE6.symm w) = 0 := by
    apply dH_eq_zero_of_eventuallyEq (c := 1)
    filter_upwards [(isOpen_nearLat P (0, 0) (1 / 8)).mem_nhds hw] with w' hw'
    exact hchi w' hw'
  have e : (∑' mn : ℤ × ℤ, (-(chiB P mn (toE6.symm w) • starXdh P mn (toE6.symm w)) -
      ellB P mn (toE6.symm w) • starPerp P (toE6.symm w) (dH (chiB P mn) (toE6.symm w)) -
      wedge2 (dH (chiB P mn) (toE6.symm w)) (aB P mn (toE6.symm w) + bB P mn (toE6.symm w)))) =
      -starXdh P (0, 0) (toE6.symm w) := by
    have h1 : (∑' mn : ℤ × ℤ, (-(chiB P mn (toE6.symm w) • starXdh P mn (toE6.symm w)) -
      ellB P mn (toE6.symm w) • starPerp P (toE6.symm w) (dH (chiB P mn) (toE6.symm w)) -
      wedge2 (dH (chiB P mn) (toE6.symm w)) (aB P mn (toE6.symm w) + bB P mn (toE6.symm w)))) =
        GTerm P (0, 0) (toE6.symm w) := hsum
    rw [h1]
    unfold GTerm
    rw [hd, hchi w hw]
    simp [starPerp_zero, wedge2_zero_left]
  rw [e]; abel


/-- `D(1/‖X‖)(v) = −⟪X, v⟫/‖X‖³` at `X ≠ 0`. -/
lemma hasFDerivAt_inv_norm (X : Assembly.Potentials.E3) (hX : X ≠ 0) :
    HasFDerivAt (fun Y : Assembly.Potentials.E3 => ‖Y‖⁻¹) (-(‖X‖ ^ 3)⁻¹ • innerSL ℝ X) X := by
  have hn : ‖X‖ ≠ 0 := norm_ne_zero_iff.2 hX
  have h1 : HasFDerivAt (fun Y : Assembly.Potentials.E3 => ‖Y‖ ^ 2) (2 • innerSL ℝ X) X :=
    (hasStrictFDerivAt_norm_sq X).hasFDerivAt
  have h2 := h1.sqrt (by positivity)
  have h3 := (hasDerivAt_inv (x := √(‖X‖ ^ 2)) (by rw [Real.sqrt_sq (norm_nonneg _)]; exact hn)).comp_hasFDerivAt X h2
  have e : (fun Y : Assembly.Potentials.E3 => ‖Y‖⁻¹) = (fun Y : Assembly.Potentials.E3 => (√(‖Y‖ ^ 2))⁻¹) := by
    funext Y; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  refine HasFDerivAt.congr_fderiv (f' := -(√(‖X‖ ^ 2) ^ 2)⁻¹ • (1 / (2 * √(‖X‖ ^ 2))) • 2 • innerSL ℝ X) h3 ?_
  ext v
  simp only [Real.sqrt_sq (norm_nonneg _), smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, neg_apply]
  field_simp
  ring

/-- `𝔥̂ = 𝔥 + 2g_s/|X|` (regular part of the array potential at the charge `0`). -/
noncomputable def hreg (P : Params) (X : Assembly.Potentials.E3) : ℝ := hArr P X + 2 * P.gs / ‖X‖

lemma hreg_eq (P : Params) (X : Assembly.Potentials.E3) :
    hreg P X = Scales.ε P * (arrayPot ((1 / P.LT) • X) + 2 / ‖(1 / P.LT) • X‖) := by
  have hT := P.LT_pos
  unfold hreg hArr
  by_cases hX : X = 0
  · subst hX; simp
  · have hn : ‖X‖ ≠ 0 := norm_ne_zero_iff.2 hX
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    unfold Scales.ε
    field_simp

lemma contDiffAt_hreg (P : Params) (X : Assembly.Potentials.E3) (hX : ‖X‖ < P.LT) : ContDiffAt ℝ ∞ (hreg P) X := by
  obtain ⟨C, hC, -⟩ := arrayPot_regular
  have hT := P.LT_pos
  have hmem : (1 / P.LT) • X ∈ Metric.ball (0 : Assembly.Potentials.E3) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [one_div, inv_mul_lt_iff₀ hT]; linarith
  have h1 : ContDiffAt ℝ ⊤ (fun Y : Assembly.Potentials.E3 => arrayPot Y + 2 / ‖Y‖) ((1 / P.LT) • X) :=
    hC.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)
  have h2 : ContDiffAt ℝ ∞ (fun Y : Assembly.Potentials.E3 => arrayPot Y + 2 / ‖Y‖) ((1 / P.LT) • X) := h1.of_le (by exact_mod_cast le_top)
  have h3 : ContDiffAt ℝ ∞ (fun X : Assembly.Potentials.E3 => Scales.ε P * (arrayPot ((1 / P.LT) • X) + 2 / ‖(1 / P.LT) • X‖)) X :=
    contDiffAt_const.mul (h2.comp X (contDiff_const_smul _).contDiffAt)
  have e : hreg P = fun X : Assembly.Potentials.E3 => Scales.ε P * (arrayPot ((1 / P.LT) • X) + 2 / ‖(1 / P.LT) • X‖) := funext (hreg_eq P)
  rw [e]; exact h3

/-- `D𝔥(X) = D𝔥̂(X) + 2g_s ⟪X, ·⟫/|X|³` at `X ≠ 0`, `|X| < L_T`. -/
lemma fderiv_hArr (P : Params) (X : Assembly.Potentials.E3) (hX0 : X ≠ 0) (hX : ‖X‖ < P.LT) (v : Assembly.Potentials.E3) :
    fderiv ℝ (hArr P) X v = fderiv ℝ (hreg P) X v + 2 * P.gs * (‖X‖ ^ 3)⁻¹ * ⟪X, v⟫ := by
  have hd := (contDiffAt_hreg P X hX).differentiableAt (by simp)
  have hi := hasFDerivAt_inv_norm X hX0
  have e : hArr P = fun Y => hreg P Y - 2 * P.gs * ‖Y‖⁻¹ := by
    funext Y; unfold hreg; ring
  have h := hd.hasFDerivAt.sub (hi.const_mul (2 * P.gs))
  rw [e]
  have h' : HasFDerivAt (fun Y => hreg P Y - 2 * P.gs * ‖Y‖⁻¹) _ X := h
  rw [h'.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

/-- `starXdh` with the gradient `g` of `𝔥` as a parameter. -/
noncomputable def starXg (P : Params) (mn : ℤ × ℤ) (g : Assembly.Potentials.E3 →L[ℝ] ℝ) (y : H) :
    E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  let dX : Fin 3 → E6 →L[ℝ] ℝ := fun i ↦ dH (Xc P mn i) y
  g (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) • wedge2 (dX 1) (dX 2) +
    g (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) • wedge2 (dX 2) (dX 0) +
    g (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) • wedge2 (dX 0) (dX 1)

lemma starXdh_eq_starXg (P : Params) (mn : ℤ × ℤ) (y : H) :
    starXdh P mn y = starXg P mn (fderiv ℝ (hArr P) (Xarr P (2 * mn.1) (2 * mn.2) y)) y := rfl

/-- The singular direction form `Σ_k X_k dX_{k+1} ∧ dX_{k+2}`. -/
noncomputable def singForm (P : Params) (mn : ℤ × ℤ) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  let X := Xarr P (2 * mn.1) (2 * mn.2) y
  let dX : Fin 3 → E6 →L[ℝ] ℝ := fun i ↦ dH (Xc P mn i) y
  X 0 • wedge2 (dX 1) (dX 2) + X 1 • wedge2 (dX 2) (dX 0) + X 2 • wedge2 (dX 0) (dX 1)

lemma starXdh_decomp (P : Params) (mn : ℤ × ℤ) (y : H)
    (hX0 : Xarr P (2 * mn.1) (2 * mn.2) y ≠ 0) (hX : ‖Xarr P (2 * mn.1) (2 * mn.2) y‖ < P.LT) :
    starXdh P mn y = starXg P mn (fderiv ℝ (hreg P) (Xarr P (2 * mn.1) (2 * mn.2) y)) y +
      (2 * P.gs * (‖Xarr P (2 * mn.1) (2 * mn.2) y‖ ^ 3)⁻¹) • singForm P mn y := by
  rw [starXdh_eq_starXg]
  unfold starXg singForm
  simp only [fderiv_hArr P _ hX0 hX, EuclideanSpace.inner_single_right, conj_trivial, mul_one, smul_add, add_smul, smul_smul]
  module

end CM
end Curv
end Approx
end EinsteinSmallDiameter
