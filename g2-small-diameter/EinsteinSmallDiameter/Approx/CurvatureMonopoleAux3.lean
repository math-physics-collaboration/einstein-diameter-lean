import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux2
import EinsteinSmallDiameter.Construction.NearPlaneDoubled0

/-!
# `curvF_productMonopole`: the singular part of `F` near the base planes

Chart-level statement: for `w` in the tube `{|X_P| < 3L_T/8}` of the base plane of `Fm`, with `ψ = Φ_Fm⁻¹` in the chart,
`F = F₀ + Σ_{F ≠ Fm} ψ_F^*Gσ + ψ^*(Rb0 − Sg0) − 2g_s X_P^*Ω` (`curvAt_eq_Gloc`), where `Rb0 = −⋆_⊥dh̄^r + 2m̃h̄^rκ`
and `Sg0 = ⋆_X d𝔥̂` with the regular potential `𝔥̂ = 𝔥 + 2g_s/|X|` (`Curvature.CM.hreg`, `arrayPot_regular`). All other terms
are smooth on the wide tube (`phi_inv_notMem_wide`). A cut-off `cutoff(|X_P|²/r₁²)` makes the form global
(`curvF_productMonopole'`).
-/

open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CM
open Construction Nil Assembly.Potentials Curv.CS Curv.CD Filter Construction.PrequantumCert

lemma XplF_eq (P : Params) (Fm : Fam) (w : E6) (i : Fin 3) :
    XplF P Fm (toE6.symm w) i = Xc P (0, 0) i (toE6.symm (psiE Fm w)) := by
  have e : toE6.symm (psiE Fm w) = (Phi Fm)⁻¹ (toE6.symm w) := by simp [psiE]
  rw [e]
  unfold Xc
  fin_cases i
  · simp only [XplF, Fin.zero_eta, Matrix.cons_val_zero, Xpl_fst, fa_Xarr0]; simp
  · simp only [XplF, Fin.mk_one, Matrix.cons_val_one, Xpl_snd, fa_Xarr1]; simp
  · simp only [XplF, Fin.reduceFinMk, Matrix.cons_val, Xpl_thd, fa_Xarr2]; simp

/-- The transverse coordinates `XplF` of the base plane in the chart. -/
noncomputable def nuF (P : Params) (Fm : Fam) (w : E6) : Fin 3 → ℝ := XplF P Fm (toE6.symm w)

lemma contDiff_nuF_i (P : Params) (Fm : Fam) (i : Fin 3) :
    ContDiff ℝ ∞ (fun w : E6 => nuF P Fm w i) := by
  have : (fun w : E6 => nuF P Fm w i) = fun w => Xc P (0, 0) i (toE6.symm (psiE Fm w)) :=
    funext fun w => XplF_eq P Fm w i
  rw [this]
  exact (contDiff_Xc P (0, 0) i).comp (contDiff_psiE Fm)

lemma dX_comp (P : Params) (Fm : Fam) (w : E6) (i : Fin 3) :
    (dH (Xc P (0, 0) i) (toE6.symm (psiE Fm w))).comp (fderiv ℝ (psiE Fm) w) =
      fderiv ℝ (fun w' : E6 => nuF P Fm w' i) w := by
  have e : (fun w' : E6 => nuF P Fm w' i) =
      (fun z : E6 => Xc P (0, 0) i (toE6.symm z)) ∘ psiE Fm := funext fun w' => XplF_eq P Fm w' i
  rw [e, fderiv_comp w ((contDiff_Xc P (0, 0) i).differentiable (by simp) _)
    ((contDiff_psiE Fm).differentiable (by simp) _)]
  simp [dH]
  rfl

lemma fderiv_nuF_apply (P : Params) (Fm : Fam) (w u : E6) (i : Fin 3) :
    fderiv ℝ (nuF P Fm) w u i = fderiv ℝ (fun w' : E6 => nuF P Fm w' i) w u := by
  have hd : DifferentiableAt ℝ (nuF P Fm) w := by
    rw [differentiableAt_pi]; exact fun i => ((contDiff_nuF_i P Fm i).differentiable (by simp)) w
  have := fderiv_pi (fun i => ((contDiff_nuF_i P Fm i).differentiable (by simp)) w)
  exact congrArg (fun L => L u i) this

lemma pull_sing (P : Params) (Fm : Fam) (w : E6) (u v : E6) :
    ((singForm P (0, 0) (toE6.symm (psiE Fm w))).compContinuousLinearMap (fderiv ℝ (psiE Fm) w)) ![u, v] =
      nuF P Fm w ⬝ᵥ crossProduct (fderiv ℝ (nuF P Fm) w u) (fderiv ℝ (nuF P Fm) w v) := by
  have hX : ∀ i : Fin 3, Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm (psiE Fm w)) i = nuF P Fm w i :=
    fun i => (XplF_eq P Fm w i).symm
  have hX' : ∀ i : Fin 3, Xarr P 0 0 (toE6.symm (psiE Fm w)) i = nuF P Fm w i := by
    intro i
    show _ = XplF P Fm (toE6.symm w) i
    simpa [Xc] using (XplF_eq P Fm w i).symm
  have hd : ∀ (i : Fin 3) (a : E6), dH (Xc P (0, 0) i) (toE6.symm (psiE Fm w)) (fderiv ℝ (psiE Fm) w a) =
      fderiv ℝ (nuF P Fm) w a i := by
    intro i a
    rw [fderiv_nuF_apply, ← dX_comp]; rfl
  unfold singForm
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply]
  have hv : (⇑(fderiv ℝ (psiE Fm) w) ∘ ![u, v]) = ![fderiv ℝ (psiE Fm) w u, fderiv ℝ (psiE Fm) w v] := by
    ext i; fin_cases i <;> rfl
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, hv, wedge2_apply, hd, hX, smul_eq_mul]
  simp only [dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.cast_zero, mul_zero, hX']
  ring

/-- Pull-back of a 2-form field of the chart by `ψ`. -/
noncomputable def pullC (ψ : E6 → E6) (om : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ) (w : E6) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  (om (ψ w)).compContinuousLinearMap (fderiv ℝ ψ w)

lemma curvAt_chart (P : Params) (w : E6) :
    curvAt P (toE6.symm w) = F0 P (toE6.symm w) +
      ∑ F ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam),
        pullC (psiE F) (fun v => Gsigma P (toE6.symm v)) w := by
  unfold curvAt
  refine congrArg (fun t => F0 P (toE6.symm w) + t) (Finset.sum_congr rfl fun F _ => ?_)
  simp only [pull2, pullC, psiE, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rfl

/-- The smooth part `−⋆_⊥dh̄^r + 2m̃h̄^rκ` of `Gσ` (chart function). -/
noncomputable def Rb0 (P : Params) (v : E6) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  -starPerp P (toE6.symm v) (dH (hbarReg P) (toE6.symm v)) +
    (2 * Scales.mt P * hbarReg P (toE6.symm v)) • kappa P (toE6.symm v)

/-- The regular part of `⋆_X d𝔥(X₀)` (chart function). -/
noncomputable def Sg0 (P : Params) (v : E6) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  starXg P (0, 0) (fderiv ℝ (hreg P) (Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm v))) (toE6.symm v)

lemma Gsigma_decomp (P : Params) (h23 : P.L2 = P.L3) (v : E6)
    (hv : ‖baseUnit P (toE6.symm v) - latPt (0, 0)‖ < 1 / 8)
    (hX0 : Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm v) ≠ 0)
    (hX : ‖Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm v)‖ < P.LT) :
    Gsigma P (toE6.symm v) = Rb0 P v - Sg0 P v -
      (2 * P.gs * (‖Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm v)‖ ^ 3)⁻¹) •
        singForm P (0, 0) (toE6.symm v) := by
  rw [Gsigma_near P h23 v hv, starXdh_decomp P (0, 0) _ hX0 hX]
  unfold Rb0 Sg0
  abel

/-- The four families, as a finset. -/
abbrev S4 : Finset Fam := {Fam.F0, Fam.F3, Fam.F1, Fam.F2}

/-- The regularised local form near the base plane of `Fm` (chart function): `F₀` plus the transported `Gσ` of the other
families plus the transported *regular* part of `Gσ` of `Fm`. -/
noncomputable def Gloc (P : Params) (Fm : Fam) (w : E6) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  F0 P (toE6.symm w) + ∑ F ∈ S4, (if F = Fm then pullC (psiE F) (fun v => Rb0 P v - Sg0 P v) w
    else pullC (psiE F) (fun v => Gsigma P (toE6.symm v)) w)

lemma contDiffAt_pullC {ψ : E6 → E6} {om : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ} {w : E6} (hψ : ContDiff ℝ ∞ ψ)
    (hom : ContDiffAt ℝ ∞ om (ψ w)) : ContDiffAt ℝ ∞ (pullC ψ om) w := by
  have hf : ContDiffAt ℝ ((∞ : WithTop ℕ∞) + 1) ψ w := (hψ.of_le (by simp)).contDiffAt
  exact hf.differentialForm_pullback hom

lemma contDiff_Rb0 (P : Params) : ContDiff ℝ ∞ (Rb0 P) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hb := (hbarReg_contDiff P).contDiffAt (x := z)
  unfold Rb0
  exact (contDiffAt_starPerp P (contDiffAt_dH hb)).neg.add
    ((contDiffAt_const.mul hb).smul (contDiffAt_kappa P z))

lemma contDiffAt_Sg0 (P : Params) (v : E6)
    (hv : ‖Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm v)‖ < P.LT) :
    ContDiffAt ℝ ∞ (Sg0 P) v := by
  have hg : ContDiffAt ℝ ∞ (fun w : E6 =>
      fderiv ℝ (hreg P) (Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm w))) v :=
    ContDiffAt.comp (g := fderiv ℝ (hreg P)) v ((contDiffAt_hreg P _ hv).fderiv_right (m := ∞) le_rfl)
      (contDiff_Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2)).contDiffAt
  have hd : ∀ i, ContDiffAt ℝ ∞ (fun w : E6 => dH (Xc P (0, 0) i) (toE6.symm w)) v :=
    fun i => contDiffAt_dH (contDiff_Xc P (0, 0) i).contDiffAt
  unfold Sg0 starXg
  exact (((hg.clm_apply contDiffAt_const).smul (contDiffAt_wedge2 (hd 1) (hd 2))).add
    ((hg.clm_apply contDiffAt_const).smul (contDiffAt_wedge2 (hd 2) (hd 0)))).add
    ((hg.clm_apply contDiffAt_const).smul (contDiffAt_wedge2 (hd 0) (hd 1)))

/-- `|ν|²` in the chart. -/
noncomputable def nu2 (P : Params) (Fm : Fam) (w : E6) : ℝ :=
  nuF P Fm w 0 ^ 2 + nuF P Fm w 1 ^ 2 + nuF P Fm w 2 ^ 2

lemma contDiff_nu2 (P : Params) (Fm : Fam) : ContDiff ℝ ∞ (nu2 P Fm) := by
  unfold nu2
  exact (((contDiff_nuF_i P Fm 0).pow 2).add ((contDiff_nuF_i P Fm 1).pow 2)).add ((contDiff_nuF_i P Fm 2).pow 2)

lemma rPlane_eq (P : Params) (Fm : Fam) (w : E6) :
    rPlane P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ (toE6.symm w) = Real.sqrt (nu2 P Fm w) := by
  unfold rPlane nu2 nuF XplF
  simp

lemma tube_iff (P : Params) (Fm : Fam) (w : E6) {R : ℝ} (hR : 0 < R) :
    rPlane P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ (toE6.symm w) < R ↔ nu2 P Fm w < R ^ 2 := by
  rw [rPlane_eq, Real.sqrt_lt' hR]

lemma norm_Xarr_eq (P : Params) (Fm : Fam) (w : E6) :
    ‖Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm (psiE Fm w))‖ = Real.sqrt (nu2 P Fm w) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  unfold nu2
  have h : ∀ i : Fin 3, Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm (psiE Fm w)) i = nuF P Fm w i :=
    fun i => (XplF_eq P Fm w i).symm
  simp only [Real.norm_eq_abs, sq_abs, h]

lemma baseUnit_small (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (w : E6)
    (hw : nu2 P Fm w < (3 * P.LT / 8) ^ 2) :
    ‖baseUnit P (toE6.symm (psiE Fm w)) - latPt (0, 0)‖ < 1 / 8 := by
  have hT := P.LT_pos
  have h2 := P.L2_ge
  have h2p := P.L2_pos
  rw [baseUnit_sub_norm P h23, Real.sqrt_lt' (by norm_num)]
  have e4 : nuF P Fm w 0 = P.L2 * (toE6.symm (psiE Fm w)).y4 := by
    have := XplF_eq P Fm w 0
    simp only [Xc, fa_Xarr0] at this
    rw [show nuF P Fm w 0 = XplF P Fm (toE6.symm w) 0 from rfl, this]; simp
  have e5 : nuF P Fm w 1 = P.L3 * (toE6.symm (psiE Fm w)).y5 := by
    have := XplF_eq P Fm w 1
    simp only [Xc, fa_Xarr1] at this
    rw [show nuF P Fm w 1 = XplF P Fm (toE6.symm w) 1 from rfl, this]; simp
  unfold nu2 at hw
  have a0 : (P.L2 * (toE6.symm (psiE Fm w)).y4) ^ 2 < (3 * P.LT / 8) ^ 2 := by
    rw [← e4]; nlinarith [sq_nonneg (nuF P Fm w 1), sq_nonneg (nuF P Fm w 2)]
  have a1 : (P.L2 * (toE6.symm (psiE Fm w)).y5) ^ 2 < (3 * P.LT / 8) ^ 2 := by
    rw [h23, ← e5]; nlinarith [sq_nonneg (nuF P Fm w 0), sq_nonneg (nuF P Fm w 2)]
  have b0 := abs_lt_of_sq_lt_sq a0 (by positivity)
  have b1 := abs_lt_of_sq_lt_sq a1 (by positivity)
  rw [abs_mul, abs_of_pos h2p] at b0 b1
  have c0 : |(toE6.symm (psiE Fm w)).y4| < 3 / 32 := by
    by_contra hh; push Not at hh; nlinarith [abs_nonneg (toE6.symm (psiE Fm w)).y4]
  have c1 : |(toE6.symm (psiE Fm w)).y5| < 3 / 32 := by
    by_contra hh; push Not at hh; nlinarith [abs_nonneg (toE6.symm (psiE Fm w)).y5]
  simp only [latPt_zero]
  have d0 := sq_lt_sq' (by linarith [abs_lt.1 c0]) (abs_lt.1 c0).2 |> fun h => h
  nlinarith [sq_abs (toE6.symm (psiE Fm w)).y4, sq_abs (toE6.symm (psiE Fm w)).y5, abs_nonneg (toE6.symm (psiE Fm w)).y4,
    abs_nonneg (toE6.symm (psiE Fm w)).y5]

lemma toE6_symm_psiE (F : Fam) (w : E6) : toE6.symm (psiE F w) = (Phi F)⁻¹ (toE6.symm w) := by simp [psiE]

lemma contDiffAt_Gloc (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (w : E6)
    (hw : nu2 P Fm w < (3 * P.LT / 8) ^ 2) : ContDiffAt ℝ ∞ (Gloc P Fm) w := by
  have hT := P.LT_pos
  have hr : rPlane P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ (toE6.symm w) < 3 * P.LT / 8 :=
    (tube_iff P Fm w (by positivity)).2 hw
  unfold Gloc
  refine (contDiffAt_F0 P w).add (ContDiffAt.sum fun F _ => ?_)
  by_cases hF : F = Fm
  · simp only [hF, if_true]
    subst hF
    refine contDiffAt_pullC (contDiff_psiE F) ?_
    refine (contDiff_Rb0 P).contDiffAt.sub (contDiffAt_Sg0 P _ ?_)
    rw [norm_Xarr_eq]
    calc Real.sqrt (nu2 P F w) < 3 * P.LT / 8 := (Real.sqrt_lt' (by positivity)).2 hw
      _ < P.LT := by linarith
  · simp only [hF, if_false]
    refine contDiffAt_pullC (contDiff_psiE F) ?_
    have hz := notMem_imp _ (phi_inv_notMem_wide P Fm F hF _ hr)
    rw [← toE6_symm_psiE] at hz
    exact contDiffAt_Gsigma P h23 _ hz

lemma key_Fm (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (w : E6) (hy : toE6.symm w ∈ Hcirc)
    (hw : nu2 P Fm w < (3 * P.LT / 8) ^ 2) (u v : E6) :
    pullC (psiE Fm) (fun v => Gsigma P (toE6.symm v)) w ![u, v] =
      pullC (psiE Fm) (fun v => Rb0 P v - Sg0 P v) w ![u, v] -
        2 * P.gs * monoVal (XplF P Fm) (toE6.symm w) u v := by
  have hT := P.LT_pos
  have hvv := baseUnit_small P h23 Fm w hw
  have hX : ‖Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm (psiE Fm w))‖ < P.LT := by
    rw [norm_Xarr_eq]
    calc Real.sqrt (nu2 P Fm w) < 3 * P.LT / 8 := (Real.sqrt_lt' (by positivity)).2 hw
      _ < P.LT := by linarith
  have hX0 : Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm (psiE Fm w)) ≠ 0 := by
    intro h
    apply phi_inv_notMem Fm (toE6.symm w) hy
    rw [← toE6_symm_psiE]
    have c0 := congrArg (fun v : Assembly.Potentials.E3 => v 0) h
    have c1 := congrArg (fun v : Assembly.Potentials.E3 => v 1) h
    have c2 := congrArg (fun v : Assembly.Potentials.E3 => v 2) h
    simp only [fa_Xarr0, fa_Xarr1, fa_Xarr2] at c0 c1 c2
    simp at c0 c1 c2
    have h2 := P.L2_pos
    have h3 := P.L3_pos
    have e4' : (psiE Fm w).ofLp 3 = 0 := by
      rcases c0 with h | h
      · exact absurd h h2.ne'
      · exact h
    have e5' : (psiE Fm w).ofLp 4 = 0 := by
      rcases c1 with h | h
      · exact absurd h h3.ne'
      · exact h
    have e6' : (psiE Fm w).ofLp 5 = 0 := by
      rcases c2 with h | h
      · exact absurd h hT.ne'
      · rw [e4', e5'] at h; linarith
    have e4 : (toE6.symm (psiE Fm w)).y4 = 0 := e4'
    have e5 : (toE6.symm (psiE Fm w)).y5 = 0 := e5'
    have e6 : (toE6.symm (psiE Fm w)).y6 = 0 := e6'
    exact ⟨0, 0, 0, ⟨rfl, rfl, rfl⟩, by simp [plane, e4, e5, e6]⟩
  have hdec := Gsigma_decomp P h23 (psiE Fm w) hvv hX0 hX
  unfold pullC
  beta_reduce
  rw [hdec]
  have e : ((Rb0 P (psiE Fm w) - Sg0 P (psiE Fm w) -
      (2 * P.gs * (‖Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm (psiE Fm w))‖ ^ 3)⁻¹) •
        singForm P (0, 0) (toE6.symm (psiE Fm w))).compContinuousLinearMap (fderiv ℝ (psiE Fm) w)) =
      (Rb0 P (psiE Fm w) - Sg0 P (psiE Fm w)).compContinuousLinearMap (fderiv ℝ (psiE Fm) w) -
      (2 * P.gs * (‖Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) (toE6.symm (psiE Fm w))‖ ^ 3)⁻¹) •
        (singForm P (0, 0) (toE6.symm (psiE Fm w))).compContinuousLinearMap (fderiv ℝ (psiE Fm) w) := by
    ext x
    simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [e]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, pull_sing, smul_eq_mul]
  rw [norm_Xarr_eq]
  unfold monoVal
  simp only [Equiv.apply_symm_apply, dotProduct, Fin.sum_univ_three]
  have hn : nu2 P Fm w = nuF P Fm w 0 * nuF P Fm w 0 + nuF P Fm w 1 * nuF P Fm w 1 + nuF P Fm w 2 * nuF P Fm w 2 := by
    unfold nu2; ring
  have hf : nuF P Fm = fun w => XplF P Fm (toE6.symm w) := rfl
  simp only [nu2, nuF, Function.comp_def]
  rw [hf, div_eq_inv_mul]
  ring_nf

lemma curvAt_eq_Gloc (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (w : E6) (hy : toE6.symm w ∈ Hcirc)
    (hw : nu2 P Fm w < (3 * P.LT / 8) ^ 2) (u v : E6) :
    curvAt P (toE6.symm w) ![u, v] = Gloc P Fm w ![u, v] - 2 * P.gs * monoVal (XplF P Fm) (toE6.symm w) u v := by
  have hm := key_Fm P h23 Fm w hy hw u v
  rw [curvAt_chart]
  unfold Gloc
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply]
  have h1 : ∀ F ∈ S4, pullC (psiE F) (fun v => Gsigma P (toE6.symm v)) w ![u, v] =
      (if F = Fm then pullC (psiE F) (fun v => Rb0 P v - Sg0 P v) w
        else pullC (psiE F) (fun v => Gsigma P (toE6.symm v)) w) ![u, v] -
      (if F = Fm then 2 * P.gs * monoVal (XplF P Fm) (toE6.symm w) u v else 0) := by
    intro F _
    by_cases hF : F = Fm
    · subst hF; simpa using hm
    · simp [hF]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' S4 Fm (fun _ => 2 * P.gs * monoVal (XplF P Fm) (toE6.symm w) u v)]
  have hmem : Fm ∈ S4 := by cases Fm <;> simp [S4]
  simp only [hmem, if_true]
  ring

/-- **`curvF_productMonopole`.** Near the base plane of each family `F = G − 2g_s X_P^*Ω` with `G` smooth. -/
theorem curvF_productMonopole' (P : Params) (h23 : P.L2 = P.L3) : ProductMonopole P (curvF P) := by
  intro Fm
  have hT := P.LT_pos
  have hr1 := P.r1_pos
  have hr1le := P.r1_le
  refine ⟨fun w => (cutoff (nu2 P Fm w / P.r1 ^ 2)) • Gloc P Fm w, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro w0
    by_cases h : nu2 P Fm w0 < (3 * P.LT / 8) ^ 2
    · exact (cutoff_contDiff.comp ((contDiff_nu2 P Fm).div_const _)).contDiffAt.smul
        (contDiffAt_Gloc P h23 Fm w0 h)
    · push Not at h
      have hU : IsOpen {w | 2 * P.r1 ^ 2 < nu2 P Fm w} :=
        isOpen_lt continuous_const (contDiff_nu2 P Fm).continuous
      have hw0 : w0 ∈ {w | 2 * P.r1 ^ 2 < nu2 P Fm w} := by
        simp only [Set.mem_setOf_eq]
        have h1 : P.r1 ^ 2 ≤ (P.LT / 4) ^ 2 := pow_le_pow_left₀ hr1.le hr1le 2
        have h2 : 0 < P.LT ^ 2 := by positivity
        generalize nu2 P Fm w0 = N at h ⊢
        nlinarith
      have hev : (fun w => cutoff (nu2 P Fm w / P.r1 ^ 2) • Gloc P Fm w) =ᶠ[nhds w0] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hw0] with w hw
        have : cutoff (nu2 P Fm w / P.r1 ^ 2) = 0 :=
          cutoff_of_ge (by rw [le_div_iff₀ (by positivity)]; exact le_of_lt hw)
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro y hy hr u v
    have hyw : toE6.symm (toE6 y) = y := by simp
    have hn : nu2 P Fm (toE6 y) < P.r1 ^ 2 := by
      have := (tube_iff P Fm (toE6 y) hr1).1 (by rw [hyw]; exact hr)
      exact this
    have hwide : nu2 P Fm (toE6 y) < (3 * P.LT / 8) ^ 2 := by
      refine lt_of_lt_of_le hn ?_
      have h1 : P.r1 ^ 2 ≤ (P.LT / 4) ^ 2 := pow_le_pow_left₀ hr1.le hr1le 2
      have h2 : 0 < P.LT ^ 2 := by positivity
      nlinarith
    have hχ : cutoff (nu2 P Fm (toE6 y) / P.r1 ^ 2) = 1 :=
      cutoff_of_le (by rw [div_le_one (by positivity)]; exact le_of_lt hn)
    have key := curvAt_eq_Gloc P h23 Fm (toE6 y) (by rw [hyw]; exact hy) hwide u v
    rw [hyw] at key
    rw [curvF_val' P h23]
    show curvAt P y ![u, v] = _
    beta_reduce
    rw [key]
    simp [hχ]

end CM
end Curv
end Approx
end EinsteinSmallDiameter
