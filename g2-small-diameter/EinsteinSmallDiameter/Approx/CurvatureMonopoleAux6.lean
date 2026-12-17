import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux4

/-!
# `curvF_monopoleClause`: the local form `Gloc_p` near an arbitrary plane

Generalisation of `CurvatureMonopoleAux3` (`Gloc`, `contDiffAt_Gloc`, `key_Fm`, `curvAt_eq_Gloc`) from the base plane to any
`p : PlaneIdx`: with `GlocP` smooth on the tube `{|X_p| < 3L_T/8}` (`contDiffAt_GlocP`),
`curvAt = GlocP − 2g_s X_p^*Ω` on `H°` there (`curvAt_eq_GlocP`).
-/

open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CM
open Construction Nil Assembly.Potentials Curv.CS Curv.CD Filter Construction.PrequantumCert

/-- Chain rule for the coordinates of `X_p`. -/
lemma dX_compP (P : Params) (p : PlaneIdx) (w : E6) (i : Fin 3) :
    (dH (Xc P (mnP p) i) (toE6.symm (psiE p.F w))).comp (fderiv ℝ (psiE p.F) w) =
      fderiv ℝ (fun w' : E6 => nuP P p w' i) w := by
  have e : (fun w' : E6 => nuP P p w' i) =
      fun w' => (fun z : E6 => Xc P (mnP p) i (toE6.symm z)) (psiE p.F w') - shiftP P p i := by
    funext w'; rw [nuP_eq]; simp [Xc]
  rw [e, fderiv_sub_const]
  rw [show (fun w' => (fun z : E6 => Xc P (mnP p) i (toE6.symm z)) (psiE p.F w')) =
      (fun z : E6 => Xc P (mnP p) i (toE6.symm z)) ∘ psiE p.F from rfl,
    fderiv_comp w ((contDiff_Xc P (mnP p) i).differentiable (by simp) _)
    ((contDiff_psiE p.F).differentiable (by simp) _)]
  simp [dH]
  rfl

/-- Componentwise derivative of `nuP`. -/
lemma fderiv_nuP_apply (P : Params) (p : PlaneIdx) (w u : E6) (i : Fin 3) :
    fderiv ℝ (nuP P p) w u i = fderiv ℝ (fun w' : E6 => nuP P p w' i) w u := by
  have := fderiv_pi (fun i => ((contDiff_nuP_i P p i).differentiable (by simp)) w)
  exact congrArg (fun L => L u i) this

/-- Pull-back of the singular direction form. -/
lemma pull_singP (P : Params) (p : PlaneIdx) (w : E6) (u v : E6) :
    ((singFormS P p (toE6.symm (psiE p.F w))).compContinuousLinearMap (fderiv ℝ (psiE p.F) w)) ![u, v] =
      nuP P p w ⬝ᵥ crossProduct (fderiv ℝ (nuP P p) w u) (fderiv ℝ (nuP P p) w v) := by
  have hX : ∀ i : Fin 3, (Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm (psiE p.F w)) - shiftP P p) i =
      nuP P p w i := fun i => (nuP_eq P p w i).symm
  have hd : ∀ (i : Fin 3) (a : E6), dH (Xc P (mnP p) i) (toE6.symm (psiE p.F w)) (fderiv ℝ (psiE p.F) w a) =
      fderiv ℝ (nuP P p) w a i := by
    intro i a
    rw [fderiv_nuP_apply, ← dX_compP]; rfl
  unfold singFormS
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply]
  have hv : (⇑(fderiv ℝ (psiE p.F) w) ∘ ![u, v]) = ![fderiv ℝ (psiE p.F) w u, fderiv ℝ (psiE p.F) w v] := by
    ext i; fin_cases i <;> rfl
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, hv, wedge2_apply, hd, hX, smul_eq_mul]
  simp only [dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- In the tube of `p`, the base point is within `1/8` of the lattice point of its array. -/
lemma baseUnit_smallP (P : Params) (h23 : P.L2 = P.L3) (p : PlaneIdx) (w : E6)
    (hw : nu2P P p w < (3 * P.LT / 8) ^ 2) :
    ‖baseUnit P (toE6.symm (psiE p.F w)) - latPt (mnP p)‖ < 1 / 8 := by
  have hT := P.LT_pos
  have h2 := P.L2_ge
  have h2p := P.L2_pos
  rw [baseUnit_sub_norm P h23, Real.sqrt_lt' (by norm_num)]
  have e4 : nuP P p w 0 = P.L2 * ((toE6.symm (psiE p.F w)).y4 - 2 * (mnP p).1) := by
    rw [nuP_eq, PiLp.sub_apply, fa_Xarr0, (shiftP_apply P p).1]; simp
  have e5 : nuP P p w 1 = P.L3 * ((toE6.symm (psiE p.F w)).y5 - 2 * (mnP p).2) := by
    rw [nuP_eq, PiLp.sub_apply, fa_Xarr1, (shiftP_apply P p).2.1]; simp
  unfold nu2P at hw
  set y4 := (toE6.symm (psiE p.F w)).y4
  set y5 := (toE6.symm (psiE p.F w)).y5
  have a0 : (P.L2 * (y4 - 2 * (mnP p).1)) ^ 2 < (3 * P.LT / 8) ^ 2 := by
    rw [← e4]; nlinarith [sq_nonneg (nuP P p w 1), sq_nonneg (nuP P p w 2)]
  have a1 : (P.L2 * (y5 - 2 * (mnP p).2)) ^ 2 < (3 * P.LT / 8) ^ 2 := by
    rw [h23, ← e5]; nlinarith [sq_nonneg (nuP P p w 0), sq_nonneg (nuP P p w 2)]
  have b0 := abs_lt_of_sq_lt_sq a0 (by positivity)
  have b1 := abs_lt_of_sq_lt_sq a1 (by positivity)
  rw [abs_mul, abs_of_pos h2p] at b0 b1
  have c0 : |y4 - 2 * (mnP p).1| < 3 / 32 := by
    by_contra hh; push Not at hh; nlinarith [abs_nonneg (y4 - 2 * (mnP p).1)]
  have c1 : |y5 - 2 * (mnP p).2| < 3 / 32 := by
    by_contra hh; push Not at hh; nlinarith [abs_nonneg (y5 - 2 * (mnP p).2)]
  have d0 := abs_lt.1 c0
  have d1 := abs_lt.1 c1
  nlinarith [sq_abs (y4 / 2 - (mnP p).1), sq_abs (y5 / 2 - (mnP p).2)]


/-- Other families' `Φ_F⁻¹ y` avoid the `σ`-planes in the wide tube of `p`. -/
lemma phi_inv_notMem_wideP (P : Params) (p : PlaneIdx) (F : Fam) (hne : F ≠ p.F) (y : H)
    (hy : rPlane P.L2 P.L3 P.LT p y < 3 * P.LT / 8) :
    (Phi F)⁻¹ y ∉ planeSigma := by
  rintro ⟨a, b, c, hp, hmem⟩
  have hq : rPlane P.L2 P.L3 P.LT ⟨F, a, b, c, hp⟩ y < 3 * P.LT / 8 := by
    have : rPlane P.L2 P.L3 P.LT ⟨F, a, b, c, hp⟩ y = 0 :=
      (rPlane_eq_zero_iff P.L2_pos P.L3_pos P.LT_pos _ y).2 ⟨_, hmem, by simp⟩
    rw [this]; linarith [P.LT_pos]
  refine tubes_disjointW P.LT_pos P.L2_ge P.L3_ge ?_ y hy hq
  intro h
  exact hne (congrArg PlaneIdx.F h).symm

/-- The regularised local form near the plane `p` (chart function). -/
noncomputable def GlocP (P : Params) (p : PlaneIdx) (w : E6) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  F0 P (toE6.symm w) + ∑ F ∈ S4, (if F = p.F then pullC (psiE F) (fun v => Rb0 P v - Sg0S P p v) w
    else pullC (psiE F) (fun v => Gsigma P (toE6.symm v)) w)

/-- `GlocP` is smooth on the wide tube. -/
lemma contDiffAt_GlocP (P : Params) (h23 : P.L2 = P.L3) (p : PlaneIdx) (w : E6)
    (hw : nu2P P p w < (3 * P.LT / 8) ^ 2) : ContDiffAt ℝ ∞ (GlocP P p) w := by
  have hT := P.LT_pos
  have hr : rPlane P.L2 P.L3 P.LT p (toE6.symm w) < 3 * P.LT / 8 :=
    (tube_iffP P p w (by positivity)).2 hw
  unfold GlocP
  refine (contDiffAt_F0 P w).add (ContDiffAt.sum fun F _ => ?_)
  by_cases hF : F = p.F
  · simp only [hF, if_true]
    refine contDiffAt_pullC (contDiff_psiE p.F) ?_
    refine (contDiff_Rb0 P).contDiffAt.sub (contDiffAt_Sg0S P p _ ?_)
    rw [norm_Y_eq]
    calc Real.sqrt (nu2P P p w) < 3 * P.LT / 8 := (Real.sqrt_lt' (by positivity)).2 hw
      _ < P.LT := by linarith
  · simp only [hF, if_false]
    refine contDiffAt_pullC (contDiff_psiE F) ?_
    have hz := notMem_imp _ (phi_inv_notMem_wideP P p F hF _ hr)
    rw [← toE6_symm_psiE] at hz
    exact contDiffAt_Gsigma P h23 _ hz

/-- `X_p ≠ 0` off the planes. -/
lemma Y_ne_zero (P : Params) (p : PlaneIdx) (w : E6) (hy : toE6.symm w ∈ Hcirc) :
    Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm (psiE p.F w)) - shiftP P p ≠ 0 := by
  intro h
  have hn : nu2P P p w = 0 := by
    unfold nu2P
    have : ∀ i : Fin 3, nuP P p w i = 0 := fun i => by rw [nuP_eq, h]; rfl
    rw [this 0, this 1, this 2]; norm_num
  have hr : rPlane P.L2 P.L3 P.LT p (toE6.symm w) = 0 := by rw [rPlane_eqP, hn]; simp
  exact hy (toSet_subset_planeSet p ((rPlane_eq_zero_iff P.L2_pos P.L3_pos P.LT_pos p _).1 hr))

/-- Singular part of the `Fm`-term. -/
lemma key_P (P : Params) (h23 : P.L2 = P.L3) (p : PlaneIdx) (w : E6) (hy : toE6.symm w ∈ Hcirc)
    (hw : nu2P P p w < (3 * P.LT / 8) ^ 2) (u v : E6) :
    pullC (psiE p.F) (fun v => Gsigma P (toE6.symm v)) w ![u, v] =
      pullC (psiE p.F) (fun v => Rb0 P v - Sg0S P p v) w ![u, v] -
        2 * P.gs * monoVal (XplP P p) (toE6.symm w) u v := by
  have hT := P.LT_pos
  have hvv := baseUnit_smallP P h23 p w hw
  have hX : ‖Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm (psiE p.F w)) - shiftP P p‖ < P.LT := by
    rw [norm_Y_eq]
    calc Real.sqrt (nu2P P p w) < 3 * P.LT / 8 := (Real.sqrt_lt' (by positivity)).2 hw
      _ < P.LT := by linarith
  have hX0 := Y_ne_zero P p w hy
  have hdec := Gsigma_decompS P h23 p (psiE p.F w) hvv hX0 hX
  unfold pullC
  beta_reduce
  rw [hdec]
  have e : ((Rb0 P (psiE p.F w) - Sg0S P p (psiE p.F w) -
      (2 * P.gs * (‖Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm (psiE p.F w)) - shiftP P p‖ ^ 3)⁻¹) •
        singFormS P p (toE6.symm (psiE p.F w))).compContinuousLinearMap (fderiv ℝ (psiE p.F) w)) =
      (Rb0 P (psiE p.F w) - Sg0S P p (psiE p.F w)).compContinuousLinearMap (fderiv ℝ (psiE p.F) w) -
      (2 * P.gs * (‖Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm (psiE p.F w)) - shiftP P p‖ ^ 3)⁻¹) •
        (singFormS P p (toE6.symm (psiE p.F w))).compContinuousLinearMap (fderiv ℝ (psiE p.F) w) := by
    ext x
    simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [e]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, pull_singP, smul_eq_mul]
  rw [norm_Y_eq]
  unfold monoVal
  simp only [Equiv.apply_symm_apply, dotProduct, Fin.sum_univ_three]
  have hn : nu2P P p w = nuP P p w 0 * nuP P p w 0 + nuP P p w 1 * nuP P p w 1 + nuP P p w 2 * nuP P p w 2 := by
    unfold nu2P; ring
  have hf : nuP P p = fun w => XplP P p (toE6.symm w) := rfl
  simp only [nu2P, nuP, Function.comp_def]
  rw [hf, div_eq_inv_mul]
  ring_nf

/-- `curvAt = GlocP − 2g_s X_p^*Ω` in the wide tube, off the planes. -/
lemma curvAt_eq_GlocP (P : Params) (h23 : P.L2 = P.L3) (p : PlaneIdx) (w : E6) (hy : toE6.symm w ∈ Hcirc)
    (hw : nu2P P p w < (3 * P.LT / 8) ^ 2) (u v : E6) :
    curvAt P (toE6.symm w) ![u, v] = GlocP P p w ![u, v] - 2 * P.gs * monoVal (XplP P p) (toE6.symm w) u v := by
  have hm := key_P P h23 p w hy hw u v
  rw [curvAt_chart]
  unfold GlocP
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply]
  have h1 : ∀ F ∈ S4, pullC (psiE F) (fun v => Gsigma P (toE6.symm v)) w ![u, v] =
      (if F = p.F then pullC (psiE F) (fun v => Rb0 P v - Sg0S P p v) w
        else pullC (psiE F) (fun v => Gsigma P (toE6.symm v)) w) ![u, v] -
      (if F = p.F then 2 * P.gs * monoVal (XplP P p) (toE6.symm w) u v else 0) := by
    intro F _
    by_cases hF : F = p.F
    · subst hF; simpa using hm
    · simp [hF]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' S4 p.F (fun _ => 2 * P.gs * monoVal (XplP P p) (toE6.symm w) u v)]
  have hmem : p.F ∈ S4 := by cases p.F <;> simp [S4]
  simp only [hmem, if_true]
  ring

end CM
end Curv
end Approx
end EinsteinSmallDiameter
