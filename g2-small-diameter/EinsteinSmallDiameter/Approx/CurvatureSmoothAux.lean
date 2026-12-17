import EinsteinSmallDiameter.Approx.Curvature

open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
/-! Helper lemmas for `gsigma_smoothOff` (file `CurvatureSmooth.lean`): smoothness of every piece of `Gsigma`
off the planes of `σ`. -/
namespace CS
open Construction Nil Assembly.Potentials

lemma toE6_symm_y4 (z : E6) : (toE6.symm z).y4 = z 3 := rfl
lemma toE6_symm_y5 (z : E6) : (toE6.symm z).y5 = z 4 := rfl
lemma toE6_symm_y6 (z : E6) : (toE6.symm z).y6 = z 5 := rfl
lemma toE6_symm_y1 (z : E6) : (toE6.symm z).y1 = z 0 := rfl
lemma toE6_symm_y2 (z : E6) : (toE6.symm z).y2 = z 1 := rfl
lemma toE6_symm_y3 (z : E6) : (toE6.symm z).y3 = z 2 := rfl

lemma contDiff_coord (i : Fin 6) : ContDiff ℝ ∞ (fun z : E6 => z i) :=
  (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).contDiff

lemma contDiff_Xarr (P : Params) (a b : ℤ) :
    ContDiff ℝ ∞ (fun z : E6 => Xarr P a b (toE6.symm z)) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, fa_Xarr0, toE6_symm_y4]
    exact contDiff_const.mul ((contDiff_coord 3).sub contDiff_const)
  · simp only [Fin.mk_one, fa_Xarr1, toE6_symm_y5]
    exact contDiff_const.mul ((contDiff_coord 4).sub contDiff_const)
  · simp only [Fin.reduceFinMk, fa_Xarr2, toE6_symm_y6, toE6_symm_y5, toE6_symm_y4, toE6_symm_y2, toE6_symm_y3]
    exact contDiff_const.mul (((contDiff_coord 5).sub ((contDiff_coord 1).mul ((contDiff_coord 4).sub contDiff_const))).sub ((contDiff_coord 2).mul ((contDiff_coord 3).sub contDiff_const)))


lemma baseUnit_sub_norm (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (y : H) :
    ‖baseUnit P y - latPt mn‖ = Real.sqrt ((y.y4 / 2 - mn.1) ^ 2 + (y.y5 / 2 - mn.2) ^ 2) := by
  have h2 := P.L2_pos
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [baseUnit, latPt, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  congr 1
  simp [← h23]
  field_simp

lemma rhoB_eq (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (y : H) :
    rhoB P mn y = 2 * P.L2 * ‖baseUnit P y - latPt mn‖ := by
  have h2 := P.L2_pos
  rw [baseUnit_sub_norm P h23, rhoB, rhoAx, fa_Xarr0, fa_Xarr1, ← h23]
  push_cast
  have : (P.L2 * (y.y4 - 2 * (mn.1:ℝ))) ^ 2 + (P.L2 * (y.y5 - 2 * (mn.2:ℝ))) ^ 2 =
      (2 * P.L2) ^ 2 * ((y.y4 / 2 - mn.1) ^ 2 + (y.y5 / 2 - mn.2) ^ 2) := by ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma chiB_eq (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (y : H) :
    chiB P mn y = cutoff (8 * ‖baseUnit P y - latPt mn‖) := by
  have h2 := P.L2_pos
  unfold chiB
  rw [rhoB_eq P h23]
  congr 1
  field_simp
  ring

lemma contDiffAt_chiB (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (z : E6) :
    ContDiffAt ℝ ∞ (fun w : E6 => chiB P mn (toE6.symm w)) z := by
  have : (fun w : E6 => chiB P mn (toE6.symm w)) =
      (fun x : E2 => cutoff (8 * ‖x - latPt mn‖)) ∘ (fun w : E6 => baseUnit P (toE6.symm w)) := by
    funext w; simp [chiB_eq P h23]
  rw [this]
  exact (contDiffAt_cutoffTerm mn _).comp z (contDiff_baseUnit P).contDiffAt

lemma contDiff_chiB (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) :
    ContDiff ℝ ∞ (fun w : E6 => chiB P mn (toE6.symm w)) :=
  contDiff_iff_contDiffAt.mpr (contDiffAt_chiB P h23 mn)


lemma contDiff_al1 : ContDiff ℝ ∞ (fun u : E6 →L[ℝ] ℝ => al1 u) := by
  let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E6) (F := ℝ) (0 : Fin 1)
  have hc : ContDiff ℝ ∞ (⇑e) := e.contDiff
  exact hc

/-- Smoothness at a point of the wedge of two families of covectors. -/
lemma contDiffAt_wedge2 {z : E6} {f g : E6 → E6 →L[ℝ] ℝ}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun w => wedge2 (f w) (g w)) z := by
  have h1 : ∀ {f : E6 → E6 →L[ℝ] ℝ}, ContDiffAt ℝ ∞ f z →
      ContDiffAt ℝ ∞ (fun w => al1 (f w)) z := fun hf =>
    (contDiff_al1.contDiffAt).comp z hf
  have := ContDiffAt.pairedWedge (μ := fun _ : E6 => ContinuousLinearMap.mul ℝ ℝ) contDiffAt_const (h1 hf) (h1 hg)
  simpa only [wedge2, ContinuousAlternatingMap.wedge_def] using this

lemma contDiff_etaLin (i : Fin 6) :
    ContDiff ℝ ∞ (fun z : E6 => etaLin (toE6.symm z) i) := by
  have c1 := contDiff_coord 1
  have c2 := contDiff_coord 2
  have c3 := contDiff_coord 3
  have c4 := contDiff_coord 4
  fin_cases i
  · show ContDiff ℝ ∞ (fun z : E6 => dy 0 - (z 1) • dy 2 - (z 3) • dy 4)
    exact (contDiff_const.sub (c1.smul contDiff_const)).sub (c3.smul contDiff_const)
  · show ContDiff ℝ ∞ (fun _ : E6 => dy 1)
    exact contDiff_const
  · show ContDiff ℝ ∞ (fun _ : E6 => dy 2)
    exact contDiff_const
  · show ContDiff ℝ ∞ (fun _ : E6 => dy 3)
    exact contDiff_const
  · show ContDiff ℝ ∞ (fun _ : E6 => dy 4)
    exact contDiff_const
  · show ContDiff ℝ ∞ (fun z : E6 => dy 5 - (z 1) • dy 4 - (z 2) • dy 3)
    exact (contDiff_const.sub (c1.smul contDiff_const)).sub (c2.smul contDiff_const)

lemma contDiff_eLin (P : Params) (i : Fin 6) :
    ContDiff ℝ ∞ (fun z : E6 => eLin P (toE6.symm z) i) := by
  have h := contDiff_etaLin i
  unfold eLin
  exact (contDiff_const (c := (![P.LT, P.L2, P.L3, P.L2, P.L3, P.LT] i))).smul h


lemma contDiff_frameVec (P : Params) (i : Fin 6) :
    ContDiff ℝ ∞ (fun z : E6 => frameVec P (toE6.symm z) i) := by
  have c1 := contDiff_coord 1
  have c2 := contDiff_coord 2
  have c3 := contDiff_coord 3
  have c4 := contDiff_coord 4
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · show ContDiff ℝ ∞ (fun z : E6 => P.L3⁻¹ • (EuclideanSpace.single 2 1 + (z 1) • EuclideanSpace.single 0 1))
    exact (contDiff_const.add (c1.smul contDiff_const)).const_smul _
  · show ContDiff ℝ ∞ (fun z : E6 => P.L2⁻¹ • (EuclideanSpace.single 3 1 + (z 2) • EuclideanSpace.single 5 1))
    exact (contDiff_const.add (c2.smul contDiff_const)).const_smul _
  · show ContDiff ℝ ∞ (fun z : E6 => P.L3⁻¹ • (EuclideanSpace.single 4 1 + (z 3) • EuclideanSpace.single 0 1 +
      (z 1) • EuclideanSpace.single 5 1))
    exact ((contDiff_const.add (c3.smul contDiff_const)).add (c1.smul contDiff_const)).const_smul _
  · exact contDiff_const

lemma contDiffAt_e2 (P : Params) (a b : Fin 6) (z : E6) :
    ContDiffAt ℝ ∞ (fun w : E6 => e2 P (toE6.symm w) a b) z :=
  contDiffAt_wedge2 (contDiff_eLin P a).contDiffAt (contDiff_eLin P b).contDiffAt

lemma contDiffAt_kappa (P : Params) (z : E6) :
    ContDiffAt ℝ ∞ (fun w : E6 => kappa P (toE6.symm w)) z :=
  (contDiffAt_e2 P 1 3 z).sub (contDiffAt_e2 P 2 4 z)

lemma contDiffAt_starPerp (P : Params) {z : E6} {u : E6 → E6 →L[ℝ] ℝ} (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (fun w : E6 => starPerp P (toE6.symm w) (u w)) z := by
  unfold starPerp
  have h : ∀ i : Fin 6, ContDiffAt ℝ ∞ (fun w : E6 => u w (frameVec P (toE6.symm w) i)) z :=
    fun i => hu.clm_apply (contDiff_frameVec P i).contDiffAt
  exact (((h 3).smul (contDiffAt_e2 P 4 5 z)).add ((h 4).smul (contDiffAt_e2 P 5 3 z))).add
    ((h 5).smul (contDiffAt_e2 P 3 4 z))

/-- The differential `dH` of a function smooth at `toE6 y` is smooth at `toE6 y`. -/
lemma contDiffAt_dH {f : H → ℝ} {z : E6} (hf : ContDiffAt ℝ ∞ (f ∘ toE6.symm) z) :
    ContDiffAt ℝ ∞ (fun w : E6 => dH f (toE6.symm w)) z := by
  have := hf.fderiv_right (m := ∞) le_rfl
  simpa [dH] using this

lemma contDiff_Xc (P : Params) (mn : ℤ × ℤ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun z : E6 => Xc P mn i (toE6.symm z)) := by
  have hX := contDiff_Xarr P (2 * mn.1) (2 * mn.2)
  unfold Xc
  have : ContDiff ℝ ∞ (fun z : E6 => (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z)) i) :=
    (EuclideanSpace.proj i : Assembly.Potentials.E3 →L[ℝ] ℝ).contDiff.comp hX
  exact this


lemma contDiff_coord3 (i : Fin 3) : ContDiff ℝ ∞ (fun Z : Assembly.Potentials.E3 => Z i) :=
  (EuclideanSpace.proj i : Assembly.Potentials.E3 →L[ℝ] ℝ).contDiff

lemma notMem_charges {Z : Assembly.Potentials.E3} (hZ : Z 0 ^ 2 + Z 1 ^ 2 ≠ 0) : Z ∉ charges := by
  rintro ⟨j, rfl⟩
  apply hZ
  simp [ez]

lemma contDiffAt_arrayPot {X : Assembly.Potentials.E3} (hX : X ∉ charges) :
    ContDiffAt ℝ ∞ arrayPot X := by
  have h := (arrayPot_props.1).contDiffAt (isClosed_charges.isOpen_compl.mem_nhds hX)
  exact h.of_le (by exact_mod_cast le_top)

lemma contDiffAt_rhoAx {Z : Assembly.Potentials.E3} (hZ : Z 0 ^ 2 + Z 1 ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ rhoAx Z := by
  unfold rhoAx
  exact ContDiffAt.sqrt (((contDiff_coord3 0).pow 2).add ((contDiff_coord3 1).pow 2)).contDiffAt hZ

lemma contDiffAt_osc {Z : Assembly.Potentials.E3} (hZ : Z 0 ^ 2 + Z 1 ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ osc Z := by
  unfold osc
  have h1 := contDiffAt_arrayPot (notMem_charges hZ)
  have h2 := contDiffAt_rhoAx hZ
  have hne : rhoAx Z / 4 ≠ 0 := by
    have : 0 < rhoAx Z := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hZ))
    positivity
  exact h1.sub (((h2.div_const 4).log hne).const_smul (2:ℝ) |>.add contDiffAt_const)


lemma contDiff_mk3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g h : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun x => mk3 (f x) (g x) (h x)) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp [mk3] <;> assumption

lemma contDiffAt_hCh (P : Params) {Z : Assembly.Potentials.E3} (hZ : Z 0 ^ 2 + Z 1 ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (hCh P) Z := by
  unfold hCh
  have h : ((1 / P.LT) • Z) 0 ^ 2 + ((1 / P.LT) • Z) 1 ^ 2 ≠ 0 := by
    have hT := P.LT_pos
    simp only [PiLp.smul_apply, smul_eq_mul]
    have : (1 / P.LT * Z 0) ^ 2 + (1 / P.LT * Z 1) ^ 2 = (1 / P.LT) ^ 2 * (Z 0 ^ 2 + Z 1 ^ 2) := by ring
    rw [this]; positivity
  exact contDiffAt_const.mul ((contDiffAt_osc h).comp Z (contDiff_const_smul _).contDiffAt)

lemma isOpen_axisFree : IsOpen {Z : Assembly.Potentials.E3 | Z 0 ^ 2 + Z 1 ^ 2 ≠ 0} :=
  isOpen_ne_fun (((contDiff_coord3 0).pow 2).add ((contDiff_coord3 1).pow 2)).continuous continuous_const

lemma contDiffOn_fderiv_hCh (P : Params) (v : Assembly.Potentials.E3) :
    ContDiffOn ℝ ∞ (fun Z => fderiv ℝ (hCh P) Z v) {Z : Assembly.Potentials.E3 | Z 0 ^ 2 + Z 1 ^ 2 ≠ 0} := by
  have h : ContDiffOn ℝ ∞ (hCh P) {Z : Assembly.Potentials.E3 | Z 0 ^ 2 + Z 1 ^ 2 ≠ 0} :=
    fun Z hZ => (contDiffAt_hCh P hZ).contDiffWithinAt
  have h2 := h.fderiv_of_isOpen isOpen_axisFree (m := ∞) le_rfl
  exact h2.clm_apply contDiffOn_const

/-- `∫₀^{Y²} (∂_v H^ch)(Y⁰, Y¹, t) dt`. -/
noncomputable def aInt (P : Params) (v : Assembly.Potentials.E3) (Y : Assembly.Potentials.E3) : ℝ :=
  ∫ t in (0 : ℝ)..(Y 2), fderiv ℝ (hCh P) (mk3 (Y 0) (Y 1) t) v

lemma aInt_eq (P : Params) (v : Assembly.Potentials.E3) (Y : Assembly.Potentials.E3) :
    aInt P v Y = Y 2 * ∫ s in (0 : ℝ)..1, fderiv ℝ (hCh P) (mk3 (Y 0) (Y 1) (Y 2 * s)) v := by
  unfold aInt
  by_cases h : Y 2 = 0
  · simp [h]
  · have := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
      (fun t => fderiv ℝ (hCh P) (mk3 (Y 0) (Y 1) t) v) h
    rw [this]
    simp only [mul_zero, mul_one, smul_eq_mul]
    field_simp

lemma contDiffOn_aInt (P : Params) (v : Assembly.Potentials.E3) :
    ContDiffOn ℝ ∞ (aInt P v) {Z : Assembly.Potentials.E3 | Z 0 ^ 2 + Z 1 ^ 2 ≠ 0} := by
  have hfun : aInt P v = fun Y => Y 2 * ∫ s in (0 : ℝ)..1,
      fderiv ℝ (hCh P) (mk3 (Y 0) (Y 1) (Y 2 * s)) v := funext (aInt_eq P v)
  rw [hfun]
  refine ContDiffOn.mul (contDiff_coord3 2).contDiffOn ?_
  suffices hf : ContDiffOn ℝ ∞ (Function.uncurry (fun (Y : Assembly.Potentials.E3) (s : ℝ) =>
      fderiv ℝ (hCh P) (mk3 (Y 0) (Y 1) (Y 2 * s)) v))
      ({Z : Assembly.Potentials.E3 | Z 0 ^ 2 + Z 1 ^ 2 ≠ 0} ×ˢ Set.uIcc (0:ℝ) 1) by
    exact ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume)
      (f := fun (Y : Assembly.Potentials.E3) (s : ℝ) => fderiv ℝ (hCh P) (mk3 (Y 0) (Y 1) (Y 2 * s)) v)
      isOpen_axisFree hf
  have hφ : ContDiff ℝ ∞ (fun p : Assembly.Potentials.E3 × ℝ => mk3 (p.1 0) (p.1 1) (p.1 2 * p.2)) :=
    contDiff_mk3 ((contDiff_coord3 0).comp contDiff_fst) ((contDiff_coord3 1).comp contDiff_fst)
      (((contDiff_coord3 2).comp contDiff_fst).mul contDiff_snd)
  refine (contDiffOn_fderiv_hCh P v).comp hφ.contDiffOn ?_
  rintro ⟨Y, s⟩ ⟨hY, -⟩
  simpa [mk3] using hY


lemma contDiffAt_hArr (P : Params) {X : Assembly.Potentials.E3} (hX : (1 / P.LT) • X ∉ charges) :
    ContDiffAt ℝ ∞ (hArr P) X := by
  unfold hArr
  exact contDiffAt_const.mul ((contDiffAt_arrayPot hX).comp X (contDiff_const_smul _).contDiffAt)

lemma Xarr_notMem_charges (P : Params) (mn : ℤ × ℤ) (y : H)
    (hy : ¬ (y.y4 = 2 * mn.1 ∧ y.y5 = 2 * mn.2 ∧ ∃ j : ℤ, y.y6 = 2 * j)) :
    (1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) y ∉ charges := by
  rintro ⟨j, hj⟩
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have c0 := congrArg (fun v : Assembly.Potentials.E3 => v 0) hj
  have c1 := congrArg (fun v : Assembly.Potentials.E3 => v 1) hj
  have c2 := congrArg (fun v : Assembly.Potentials.E3 => v 2) hj
  simp only [PiLp.smul_apply, smul_eq_mul, fa_Xarr0, fa_Xarr1, fa_Xarr2, ez] at c0 c1 c2
  simp at c0 c1 c2
  have e4 : y.y4 - 2 * (mn.1:ℝ) = 0 := by
    rcases c0 with h | h | h
    · exact absurd h hT.ne'
    · exact absurd h h2.ne'
    · exact h
  have e5 : y.y5 - 2 * (mn.2:ℝ) = 0 := by
    rcases c1 with h | h | h
    · exact absurd h hT.ne'
    · exact absurd h h3.ne'
    · exact h
  rw [e4, e5] at c2
  apply hy
  refine ⟨by linarith, by linarith, j, ?_⟩
  field_simp at c2
  linarith


lemma axis_ne (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (y : H) (h : baseUnit P y ≠ latPt mn) :
    (Xarr P (2 * mn.1) (2 * mn.2) y 0) ^ 2 + (Xarr P (2 * mn.1) (2 * mn.2) y 1) ^ 2 ≠ 0 := by
  intro h0
  apply h
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  rw [fa_Xarr0, fa_Xarr1] at h0
  obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
  have a' := pow_eq_zero_iff (two_ne_zero) |>.mp a
  have b' := pow_eq_zero_iff (two_ne_zero) |>.mp b
  have e4 : y.y4 - 2 * (mn.1:ℝ) = 0 := by
    rcases mul_eq_zero.mp a' with h | h
    · exact absurd h h2.ne'
    · push_cast at h; exact h
  have e5 : y.y5 - 2 * (mn.2:ℝ) = 0 := by
    rcases mul_eq_zero.mp b' with h | h
    · exact absurd h h3.ne'
    · push_cast at h; exact h
  ext i
  fin_cases i
  · simp [baseUnit, latPt]
    field_simp
    linarith
  · simp [baseUnit, latPt, ← h23]
    field_simp
    linarith

lemma contDiffAt_rhoB (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) {z : E6}
    (h : baseUnit P (toE6.symm z) ≠ latPt mn) :
    ContDiffAt ℝ ∞ (fun w : E6 => rhoB P mn (toE6.symm w)) z := by
  have : (fun w : E6 => rhoB P mn (toE6.symm w)) =
      fun w => 2 * P.L2 * ‖baseUnit P (toE6.symm w) - latPt mn‖ := funext fun w => rhoB_eq P h23 mn _
  rw [this]
  have hn : ContDiffAt ℝ ∞ (fun w : E6 => ‖baseUnit P (toE6.symm w) - latPt mn‖) z :=
    ContDiffAt.norm ℝ ((contDiff_baseUnit P).contDiffAt.sub contDiffAt_const) (sub_ne_zero.mpr h)
  exact contDiffAt_const.mul hn

lemma rhoB_pos (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (y : H)
    (h : baseUnit P y ≠ latPt mn) : 0 < rhoB P mn y := by
  rw [rhoB_eq P h23]
  have := P.L2_pos
  have : 0 < ‖baseUnit P y - latPt mn‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  positivity

lemma contDiffAt_logRho (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) {z : E6}
    (h : baseUnit P (toE6.symm z) ≠ latPt mn) :
    ContDiffAt ℝ ∞ (fun w : E6 => Real.log (rhoB P mn (toE6.symm w) / (4 * P.LT))) z := by
  have hT := P.LT_pos
  have hp := rhoB_pos P h23 mn _ h
  exact ((contDiffAt_rhoB P h23 mn h).div_const _).log (by positivity)

lemma contDiffAt_ellB (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) {z : E6}
    (h : baseUnit P (toE6.symm z) ≠ latPt mn) :
    ContDiffAt ℝ ∞ (fun w : E6 => ellB P mn (toE6.symm w)) z :=
  contDiffAt_const.mul (contDiffAt_logRho P h23 mn h)

lemma contDiffAt_bB (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) {z : E6}
    (h : baseUnit P (toE6.symm z) ≠ latPt mn) :
    ContDiffAt ℝ ∞ (fun w : E6 => bB P mn (toE6.symm w)) z := by
  unfold bB
  have h1 := contDiff_Xc P mn 0
  have h2 := contDiff_Xc P mn 1
  exact (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_logRho P h23 mn h))).smul
    ((h1.contDiffAt.smul (contDiff_eLin P 1).contDiffAt).sub (h2.contDiffAt.smul (contDiff_eLin P 2).contDiffAt))

lemma contDiffAt_aB (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) {z : E6}
    (h : baseUnit P (toE6.symm z) ≠ latPt mn) :
    ContDiffAt ℝ ∞ (fun w : E6 => aB P mn (toE6.symm w)) z := by
  have hA : ∀ v : Assembly.Potentials.E3, ContDiffAt ℝ ∞
      (fun w : E6 => aInt P v (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w))) z := fun v => by
    have hAt : ContDiffAt ℝ ∞ (aInt P v) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z)) :=
      (contDiffOn_aInt P v).contDiffAt (isOpen_axisFree.mem_nhds (axis_ne P h23 mn _ h))
    exact ContDiffAt.comp (g := aInt P v) z hAt (contDiff_Xarr P (2 * mn.1) (2 * mn.2)).contDiffAt
  have hd : ∀ i, ContDiffAt ℝ ∞ (fun w : E6 => dH (Xc P mn i) (toE6.symm w)) z :=
    fun i => contDiffAt_dH (contDiff_Xc P mn i).contDiffAt
  change ContDiffAt ℝ ∞ (fun w : E6 => (aInt P (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w))) • dH (Xc P mn 0) (toE6.symm w) +
    (-(aInt P (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)))) •
      dH (Xc P mn 1) (toE6.symm w)) z
  exact ((hA _).smul (hd 0)).add ((hA _).neg.smul (hd 1))


lemma dH_eq_zero_of_eventuallyEq {f : H → ℝ} {c : ℝ} {w : E6}
    (h : (fun w' : E6 => f (toE6.symm w')) =ᶠ[nhds w] fun _ => c) : dH f (toE6.symm w) = 0 := by
  unfold dH
  simp only [Equiv.apply_symm_apply]
  have : fderiv ℝ (f ∘ toE6.symm) w = fderiv ℝ (fun _ : E6 => c) w := Filter.EventuallyEq.fderiv_eq h
  rw [this]; simp

lemma isOpen_nearLat (P : Params) (mn : ℤ × ℤ) (a : ℝ) :
    IsOpen {w : E6 | ‖baseUnit P (toE6.symm w) - latPt mn‖ < a} :=
  isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const

lemma al1_zero : al1 (0 : E6 →L[ℝ] ℝ) = 0 := by
  ext v; simp [al1]

lemma wedge2_zero_left (v : E6 →L[ℝ] ℝ) : wedge2 0 v = 0 := by
  simp [wedge2, al1_zero]

lemma starPerp_zero (P : Params) (y : H) : starPerp P y 0 = 0 := by
  simp [starPerp]

lemma cd_dchi_term (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) {z : E6}
    {Tm : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ}
    (hTm : ∀ w, dH (chiB P mn) (toE6.symm w) = 0 → Tm w = 0)
    (hreg : baseUnit P (toE6.symm z) ≠ latPt mn → ContDiffAt ℝ ∞ Tm z) : ContDiffAt ℝ ∞ Tm z := by
  by_cases h : baseUnit P (toE6.symm z) = latPt mn
  · have hz : z ∈ {w : E6 | ‖baseUnit P (toE6.symm w) - latPt mn‖ < 1 / 8} := by
      simp [h]
    have : Tm =ᶠ[nhds z] fun _ => 0 := by
      filter_upwards [(isOpen_nearLat P mn (1 / 8)).mem_nhds hz] with w hw
      apply hTm
      apply dH_eq_zero_of_eventuallyEq (c := 1)
      filter_upwards [(isOpen_nearLat P mn (1 / 8)).mem_nhds hw] with w' hw'
      rw [chiB_eq P h23]
      exact cutoff_of_le (by have : ‖baseUnit P (toE6.symm w') - latPt mn‖ < 1 / 8 := hw'; linarith)
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact hreg h

lemma contDiffAt_dchi (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (z : E6) :
    ContDiffAt ℝ ∞ (fun w : E6 => dH (chiB P mn) (toE6.symm w)) z :=
  contDiffAt_dH (contDiff_chiB P h23 mn).contDiffAt

lemma contDiffAt_term_a (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) {z : E6}
    (hnc : (1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z) ∉ charges) :
    ContDiffAt ℝ ∞ (fun w : E6 => chiB P mn (toE6.symm w) • starXdh P mn (toE6.symm w)) z := by
  have hg : ContDiffAt ℝ ∞ (fun w : E6 =>
      fderiv ℝ (hArr P) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w))) z :=
    ContDiffAt.comp (g := fderiv ℝ (hArr P)) z ((contDiffAt_hArr P hnc).fderiv_right (m := ∞) le_rfl)
      (contDiff_Xarr P (2 * mn.1) (2 * mn.2)).contDiffAt
  have hd : ∀ i, ContDiffAt ℝ ∞ (fun w : E6 => dH (Xc P mn i) (toE6.symm w)) z :=
    fun i => contDiffAt_dH (contDiff_Xc P mn i).contDiffAt
  have hc := contDiffAt_chiB P h23 mn z
  simp only [starXdh]
  exact hc.smul ((((hg.clm_apply contDiffAt_const).smul (contDiffAt_wedge2 (hd 1) (hd 2))).add
    ((hg.clm_apply contDiffAt_const).smul (contDiffAt_wedge2 (hd 2) (hd 0)))).add
    ((hg.clm_apply contDiffAt_const).smul (contDiffAt_wedge2 (hd 0) (hd 1))))

lemma contDiffAt_term_b (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (z : E6) :
    ContDiffAt ℝ ∞ (fun w : E6 => ellB P mn (toE6.symm w) •
      starPerp P (toE6.symm w) (dH (chiB P mn) (toE6.symm w))) z := by
  refine cd_dchi_term P h23 mn (fun w hw => ?_) (fun h => ?_)
  · simp [hw, starPerp_zero]
  · exact (contDiffAt_ellB P h23 mn h).smul (contDiffAt_starPerp P (contDiffAt_dchi P h23 mn z))

lemma contDiffAt_term_c (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (z : E6) :
    ContDiffAt ℝ ∞ (fun w : E6 => wedge2 (dH (chiB P mn) (toE6.symm w))
      (aB P mn (toE6.symm w) + bB P mn (toE6.symm w))) z := by
  refine cd_dchi_term P h23 mn (fun w hw => ?_) (fun h => ?_)
  · simp [hw, wedge2_zero_left]
  · exact contDiffAt_wedge2 (contDiffAt_dchi P h23 mn z)
      ((contDiffAt_aB P h23 mn h).add (contDiffAt_bB P h23 mn h))


lemma contDiffAt_tsum_local' {ι V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ι → V → W) (x : V) (s : Finset ι)
    (hs : ∀ᶠ x' in nhds x, ∀ i, i ∉ s → f i x' = 0)
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x) : ContDiffAt ℝ ∞ (fun x' => ∑' i, f i x') x := by
  have : (fun x' => ∑' i, f i x') =ᶠ[nhds x] fun x' => ∑ i ∈ s, f i x' := by
    filter_upwards [hs] with x' h
    exact tsum_eq_sum h
  refine ContDiffAt.congr_of_eventuallyEq ?_ this
  exact ContDiffAt.sum fun i _ => hf i

/-- The `mn`-th summand of `Gsigma`. -/
noncomputable def GTerm (P : Params) (mn : ℤ × ℤ) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  -(chiB P mn y • starXdh P mn y) - ellB P mn y • starPerp P y (dH (chiB P mn) y) -
      wedge2 (dH (chiB P mn) y) (aB P mn y + bB P mn y)

lemma GTerm_eq_zero_far (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (z w : E6)
    (hfar : 3 / 8 ≤ ‖baseUnit P (toE6.symm z) - latPt mn‖)
    (hw : ‖baseUnit P (toE6.symm w) - baseUnit P (toE6.symm z)‖ < 1 / 8) :
    GTerm P mn (toE6.symm w) = 0 := by
  have hfar' : ∀ w', ‖baseUnit P (toE6.symm w') - baseUnit P (toE6.symm z)‖ < 1 / 8 →
      chiB P mn (toE6.symm w') = 0 := by
    intro w' hw'
    rw [chiB_eq P h23]
    apply cutoff_of_ge
    have := norm_sub_norm_le (baseUnit P (toE6.symm z) - latPt mn) (baseUnit P (toE6.symm z) - baseUnit P (toE6.symm w'))
    have e : baseUnit P (toE6.symm z) - latPt mn - (baseUnit P (toE6.symm z) - baseUnit P (toE6.symm w')) =
      baseUnit P (toE6.symm w') - latPt mn := by abel
    rw [e] at this
    have a := norm_sub_rev (latPt mn) (baseUnit P (toE6.symm z))
    have b := norm_sub_rev (baseUnit P (toE6.symm z)) (baseUnit P (toE6.symm w'))
    linarith
  have hop : IsOpen {w' : E6 | ‖baseUnit P (toE6.symm w') - baseUnit P (toE6.symm z)‖ < 1 / 8} :=
    isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const
  have hd : dH (chiB P mn) (toE6.symm w) = 0 := by
    apply dH_eq_zero_of_eventuallyEq (c := 0)
    filter_upwards [hop.mem_nhds hw] with w' hw'
    exact hfar' w' hw'
  unfold GTerm
  rw [hd, hfar' w hw]
  simp [starPerp_zero, wedge2_zero_left]

/-- **Smoothness of `Gsigma` at a point off the planes of `σ`.** -/
lemma contDiffAt_Gsigma (P : Params) (h23 : P.L2 = P.L3) (z : E6)
    (hz : ∀ mn : ℤ × ℤ, ¬ ((toE6.symm z).y4 = 2 * mn.1 ∧ (toE6.symm z).y5 = 2 * mn.2 ∧
      ∃ j : ℤ, (toE6.symm z).y6 = 2 * j)) :
    ContDiffAt ℝ ∞ (fun w : E6 => Gsigma P (toE6.symm w)) z := by
  have hb := (hbarReg_contDiff P).contDiffAt (x := z)
  have h1 : ContDiffAt ℝ ∞ (fun w : E6 => -starPerp P (toE6.symm w) (dH (hbarReg P) (toE6.symm w))) z :=
    (contDiffAt_starPerp P (contDiffAt_dH hb)).neg
  have h2 : ContDiffAt ℝ ∞ (fun w : E6 => (2 * Scales.mt P * hbarReg P (toE6.symm w)) • kappa P (toE6.symm w)) z :=
    (contDiffAt_const.mul hb).smul (contDiffAt_kappa P z)
  obtain ⟨s, hs⟩ := (finite_near (baseUnit P (toE6.symm z)) (3 / 8)).exists_finset_coe
  have h3 : ContDiffAt ℝ ∞ (fun w : E6 => ∑' mn : ℤ × ℤ, GTerm P mn (toE6.symm w)) z := by
    apply contDiffAt_tsum_local' (fun mn w => GTerm P mn (toE6.symm w)) z s
    · have hop : IsOpen {w' : E6 | ‖baseUnit P (toE6.symm w') - baseUnit P (toE6.symm z)‖ < 1 / 8} :=
        isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const
      filter_upwards [hop.mem_nhds (by simp)] with w hw mn hmn
      apply GTerm_eq_zero_far P h23 mn z w _ hw
      by_contra hlt
      push_neg at hlt
      apply hmn
      have : mn ∈ {mn : ℤ × ℤ | ‖baseUnit P (toE6.symm z) - latPt mn‖ < 3 / 8} := hlt
      rw [← hs] at this; exact_mod_cast this
    · intro mn
      have hnc := Xarr_notMem_charges P mn (toE6.symm z) (hz mn)
      exact (((contDiffAt_term_a P h23 mn hnc).neg).sub (contDiffAt_term_b P h23 mn z)).sub
        (contDiffAt_term_c P h23 mn z)
  exact (h1.add h2).add h3

end CS
end Curv
end Approx
end EinsteinSmallDiameter
