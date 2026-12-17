import EinsteinSmallDiameter.Existence.ChartSystemSymbolAux1

/-!
# Aux 2 for `ChartSystemSymbol.lean`: the jet formula for `dTComponents`

`csym_dT_jet`: for a background `bg` positive at `p` and `bg, ζ` differentiable at `p`,
`dTComponents bg ζ p = csymPhi1 (bg p) (D bg p) (ζ p) + csymPhi0 (bg p) (D ζ p)` where `csymPhi0 w` is linear
in the derivative of `ζ` and `csymPhi1 w L ·` is linear in the value of `ζ`. Consequences: linearity and
smoothness of the symbol (`csym_symDT_linear`, `csym_symBDT_linear`, `csym_symDT_smooth`, `csym_symBDT_smooth`).
Pitfall: `NormedAddCommGroup (Alt k →L Alt k →L ℝ)` is not synthesised; smoothness of CLMs on `E7 →L Alt k` is
obtained with `by apply ContinuousLinearMap.contDiff` (term-mode `.contDiff` fails by an instance mismatch).
-/

open scoped RealInnerProductSpace ContDiff Topology Manifold
namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

theorem csym_altInner2_add_left (a b c : Alt 2) :
    altInner2 (a + b) c = altInner2 a c + altInner2 b c := by
  unfold altInner2
  simp only [ContinuousAlternatingMap.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem csym_altInner2_smul_left (r : ℝ) (a c : Alt 2) :
    altInner2 (r • a) c = r * altInner2 a c := by
  unfold altInner2
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem csym_altInner2_comm (a c : Alt 2) : altInner2 a c = altInner2 c a := by
  unfold altInner2
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem csym_altInner3_comm (a c : Alt 3) : altInner3 a c = altInner3 c a := by
  unfold altInner3
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

theorem csym_pullAlt_add {k : ℕ} (a : E7 →L[ℝ] E7) (x y : Alt k) :
    pullAlt a (x + y) = pullAlt a x + pullAlt a y := map_add (csymCompCLM a) x y

theorem csym_pullAlt_smul {k : ℕ} (a : E7 →L[ℝ] E7) (c : ℝ) (x : Alt k) :
    pullAlt a (c • x) = c • pullAlt a x := map_smul (csymCompCLM a) c x

theorem csym_pullAlt_zero {k : ℕ} (a : E7 →L[ℝ] E7) : pullAlt a (0 : Alt k) = 0 :=
  map_zero (csymCompCLM a)

theorem csym_inner2_add_right (w : Alt 3) (α β β' : Alt 2) :
    inner2φ w α (β + β') = inner2φ w α β + inner2φ w α β' := by
  unfold inner2φ
  rw [csym_pullAlt_add, csym_altInner2_comm _ (_ + _), csym_altInner2_add_left,
    csym_altInner2_comm _ (pullAlt _ β), csym_altInner2_comm _ (pullAlt _ β')]

theorem csym_inner2_smul_right (w : Alt 3) (α β : Alt 2) (c : ℝ) :
    inner2φ w α (c • β) = c * inner2φ w α β := by
  unfold inner2φ
  rw [csym_pullAlt_smul, csym_altInner2_comm _ (_ • _), csym_altInner2_smul_left,
    csym_altInner2_comm]

theorem csym_inner2_zero_right (w : Alt 3) (α : Alt 2) : inner2φ w α 0 = 0 := by
  have := csym_inner2_smul_right w α 0 0
  simpa using this

theorem csym_inner2_neg_right (w : Alt 3) (α β : Alt 2) : inner2φ w α (-β) = - inner2φ w α β := by
  have := csym_inner2_smul_right w α β (-1)
  have h2 : (-1 : ℝ) • β = -β := neg_one_smul ℝ β
  rw [h2] at this
  linarith

theorem csym_inner3_add_right (w : Alt 3) (α β β' : Alt 3) :
    inner3φ w α (β + β') = inner3φ w α β + inner3φ w α β' := by
  unfold inner3φ
  rw [csym_pullAlt_add, csym_altInner3_comm _ (_ + _), altInner3_add_left,
    csym_altInner3_comm _ (pullAlt _ β), csym_altInner3_comm _ (pullAlt _ β')]

theorem csym_inner3_smul_right (w : Alt 3) (α β : Alt 3) (c : ℝ) :
    inner3φ w α (c • β) = c * inner3φ w α β := by
  unfold inner3φ
  rw [csym_pullAlt_smul, csym_altInner3_comm _ (_ • _), altInner3_smul_left,
    csym_altInner3_comm]

theorem csym_inner3_zero_right (w : Alt 3) (α : Alt 3) : inner3φ w α 0 = 0 := by
  have := csym_inner3_smul_right w α 0 0
  simpa using this

theorem csym_inner3_zero_left (w : Alt 3) (β : Alt 3) : inner3φ w 0 β = 0 := by
  unfold inner3φ
  rw [csym_pullAlt_zero]
  have := altInner3_smul_left 0 0 (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) β)
  simpa using this

theorem csym_inner2_zero_left (w : Alt 3) (β : Alt 2) : inner2φ w 0 β = 0 := by
  unfold inner2φ
  rw [csym_pullAlt_zero]
  have := csym_altInner2_smul_left 0 0 (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) β)
  simpa using this

theorem csym_inner3_add_left (w : Alt 3) (α α' β : Alt 3) :
    inner3φ w (α + α') β = inner3φ w α β + inner3φ w α' β := by
  unfold inner3φ
  rw [csym_pullAlt_add, altInner3_add_left]

theorem csym_inner3_smul_left (w : Alt 3) (α β : Alt 3) (c : ℝ) :
    inner3φ w (c • α) β = c * inner3φ w α β := by
  unfold inner3φ
  rw [csym_pullAlt_smul, altInner3_smul_left]

/-! the transported operators as CLM families -/

noncomputable def csymS1 (w : Alt 3) : Alt 3 →L[ℝ] Alt 4 :=
  (csymConj (csymStar0 three_add_four) (frame w : E7 →L[ℝ] E7)).comp
    (csymConj csymT0 (frame w : E7 →L[ℝ] E7))

noncomputable def csymS2 (w : Alt 3) : Alt 5 →L[ℝ] Alt 2 :=
  csymConj (csymStar0 five_add_two) (frame w : E7 →L[ℝ] E7)

noncomputable def csymTz (w : Alt 3) : Alt 3 →L[ℝ] Alt 3 :=
  csymConj csymT0 (frame w : E7 →L[ℝ] E7)

noncomputable def csymTh (w : Alt 3) : Alt 3 →L[ℝ] Alt 4 := fderiv ℝ Theta w

theorem csymS1_apply (w η : Alt 3) : csymS1 w η = starφ w three_add_four (opTφ w η) := by
  simp only [csymS1, ContinuousLinearMap.comp_apply]
  rw [csymConj_apply, csymConj_apply]
  rfl

theorem csymS2_apply (w : Alt 3) (β : Alt 5) : csymS2 w β = starφ w five_add_two β := by
  rw [csymS2, csymConj_apply]; rfl

theorem csymTz_apply (w η : Alt 3) : csymTz w η = opTφ w η := by
  rw [csymTz, csymConj_apply]; rfl

theorem csymTh_apply (w η : Alt 3) : csymTh w η = fderiv ℝ Theta w η := rfl

theorem csym_contDiffOn_S1 : ContDiffOn ℝ ∞ csymS1 {w : Alt 3 | IsPositive w} :=
  (csym_contDiffOn_star three_add_four).clm_comp csym_contDiffOn_T

theorem csym_contDiffOn_S2 : ContDiffOn ℝ ∞ csymS2 {w : Alt 3 | IsPositive w} :=
  csym_contDiffOn_star five_add_two

theorem csym_contDiffOn_Tz : ContDiffOn ℝ ∞ csymTz {w : Alt 3 | IsPositive w} :=
  csym_contDiffOn_T

theorem csym_contDiffOn_Th : ContDiffOn ℝ ∞ csymTh {w : Alt 3 | IsPositive w} :=
  contDiffOn_Theta.fderiv_of_isOpen isOpen_setOf_isPositive (by simp)

theorem csym_fderiv_jet {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M : P → (X →L[ℝ] Y)) {bg : E7 → P} {ζ : E7 → X} {p : E7}
    (hM : DifferentiableAt ℝ M (bg p)) (hbg : DifferentiableAt ℝ bg p)
    (hζ : DifferentiableAt ℝ ζ p) (v : E7) :
    fderiv ℝ (fun q => M (bg q) (ζ q)) p v =
      fderiv ℝ (fun w' => M w' (ζ p)) (bg p) (fderiv ℝ bg p v) + M (bg p) (fderiv ℝ ζ p v) := by
  have h1 : HasFDerivAt (fun q => M (bg q)) ((fderiv ℝ M (bg p)).comp (fderiv ℝ bg p)) p :=
    hM.hasFDerivAt.comp p hbg.hasFDerivAt
  have h2 := h1.clm_apply hζ.hasFDerivAt
  rw [h2.fderiv]
  have h3 : HasFDerivAt (fun w' => M w' (ζ p))
      ((ContinuousLinearMap.apply ℝ Y (ζ p)).comp (fderiv ℝ M (bg p))) (bg p) :=
    (ContinuousLinearMap.apply ℝ Y (ζ p)).hasFDerivAt.comp (bg p) hM.hasFDerivAt
  rw [h3.fderiv]
  simp [add_comm]

noncomputable def csymAlt3 : (E7 →L[ℝ] Alt 3) →L[ℝ] Alt 4 :=
  ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ

noncomputable def csymAlt4 : (E7 →L[ℝ] Alt 4) →L[ℝ] Alt 5 :=
  ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ

noncomputable def csymVec1 (c : Fin 7 → ℝ) : Alt 1 :=
  ∑ i, c i • ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i)

theorem csymVec1_add (c d : Fin 7 → ℝ) : csymVec1 (fun i => c i + d i) = csymVec1 c + csymVec1 d := by
  unfold csymVec1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => add_smul _ _ _

theorem csymVec1_zero : csymVec1 (fun _ => 0) = 0 := by
  simp [csymVec1]

noncomputable def csymGc (w : Alt 3) (D5 : Alt 5) (D4 : Alt 4) (ζt : Alt 3) (i : Fin 7) : ℝ :=
  inner2φ w (w.curryLeft (E7.e i)) (-(csymS2 w D5)) + inner3φ w (D4.curryLeft (E7.e i)) ζt

theorem csymGc_add (w : Alt 3) (D D' : Alt 5) (D4 : Alt 4) (ζt : Alt 3) (i : Fin 7) :
    csymGc w (D + D') D4 ζt i = csymGc w D D4 ζt i + csymGc w D' 0 0 i := by
  unfold csymGc
  rw [map_add, neg_add, csym_inner2_add_right, csym_inner3_zero_right]
  ring

noncomputable def csymPhi0 (w : Alt 3) (Z : E7 →L[ℝ] Alt 3) : Alt 4 × Alt 5 × Alt 1 :=
  (csymAlt3 Z, csymAlt4 ((csymTh w).comp Z),
   csymVec1 (fun i => csymGc w (csymAlt4 ((csymS1 w).comp Z)) 0 0 i))

noncomputable def csymPhi1 (w : Alt 3) (L : E7 →L[ℝ] Alt 3) (ζ0 : Alt 3) :
    Alt 4 × Alt 5 × Alt 1 :=
  (0, csymAlt4 ((fderiv ℝ (fun w' => csymTh w' ζ0) w).comp L),
   csymVec1 (fun i => csymGc w
     (csymAlt4 ((fderiv ℝ (fun w' => csymS1 w' ζ0) w).comp L)) (csymAlt3 L) (csymTz w ζ0) i))

theorem csym_dT_jet {bg ζ : TauCeti.RoughForm 𝓘(ℝ, E7) E7 ℝ 3} {p : E7}
    (hpos : IsPositive (atPoint (k := 3) bg p))
    (hbg : DifferentiableAt ℝ (fun q : E7 => atPoint (k := 3) bg q) p)
    (hζ : DifferentiableAt ℝ (fun q : E7 => atPoint (k := 3) ζ q) p) :
    dTComponents bg ζ p =
      csymPhi1 (atPoint (k := 3) bg p) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p)
          (atPoint (k := 3) ζ p) +
        csymPhi0 (atPoint (k := 3) bg p) (fderiv ℝ (fun q : E7 => atPoint (k := 3) ζ q) p) := by
  set w := atPoint (k := 3) bg p with hwdef
  have hDTh : DifferentiableAt ℝ csymTh w :=
    (csym_contDiffOn_Th.contDiffAt (isOpen_setOf_isPositive.mem_nhds hpos)).differentiableAt (by simp)
  have hDS1 : DifferentiableAt ℝ csymS1 w :=
    (csym_contDiffOn_S1.contDiffAt (isOpen_setOf_isPositive.mem_nhds hpos)).differentiableAt (by simp)
  have e1 : atPoint (k := 4) (TauCeti.mextDeriv ζ) p = csymAlt3 (fderiv ℝ (fun q : E7 => atPoint (k := 3) ζ q) p) := by
    show TauCeti.mextDeriv ζ p = _
    rw [TauCeti.mextDeriv_eq_extDeriv]; rfl
  have jetTh : fderiv ℝ (fun y : E7 => csymTh (atPoint (k := 3) bg y) (atPoint (k := 3) ζ y)) p =
      (fderiv ℝ (fun w' => csymTh w' (atPoint (k := 3) ζ p)) w).comp (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) +
        (csymTh w).comp (fderiv ℝ (fun q : E7 => atPoint (k := 3) ζ q) p) := by
    ext1 v
    exact csym_fderiv_jet csymTh hDTh hbg hζ v
  have jetS1 : fderiv ℝ (fun y : E7 => csymS1 (atPoint (k := 3) bg y) (atPoint (k := 3) ζ y)) p =
      (fderiv ℝ (fun w' => csymS1 w' (atPoint (k := 3) ζ p)) w).comp (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) +
        (csymS1 w).comp (fderiv ℝ (fun q : E7 => atPoint (k := 3) ζ q) p) := by
    ext1 v
    exact csym_fderiv_jet csymS1 hDS1 hbg hζ v
  have e2 : atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => (fderiv ℝ Theta (atPoint (k := 3) bg y) (atPoint (k := 3) ζ y) : Alt 4))) p =
      csymAlt4 (fderiv ℝ (fun y : E7 => csymTh (atPoint (k := 3) bg y) (atPoint (k := 3) ζ y)) p) := by
    exact (TauCeti.mextDeriv_eq_extDeriv (E := E7) (F := ℝ) (k := 4)
      (fun y : E7 => (fderiv ℝ Theta (atPoint (k := 3) bg y) (atPoint (k := 3) ζ y) : Alt 4)) p).trans rfl
  have e5 : atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => starφ (atPoint (k := 3) bg y) three_add_four
        (opTφ (atPoint (k := 3) bg y) (atPoint (k := 3) ζ y)))) p =
      csymAlt4 (fderiv ℝ (fun y : E7 => csymS1 (atPoint (k := 3) bg y) (atPoint (k := 3) ζ y)) p) := by
    have : (fun y : E7 => starφ (atPoint (k := 3) bg y) three_add_four
        (opTφ (atPoint (k := 3) bg y) (atPoint (k := 3) ζ y))) =
        fun y : E7 => csymS1 (atPoint (k := 3) bg y) (atPoint (k := 3) ζ y) := by
      funext y; exact (csymS1_apply _ _).symm
    rw [← this]
    exact (TauCeti.mextDeriv_eq_extDeriv (E := E7) (F := ℝ) (k := 4)
      (fun y : E7 => starφ (atPoint (k := 3) bg y) three_add_four
        (opTφ (atPoint (k := 3) bg y) (atPoint (k := 3) ζ y))) p).trans rfl
  have e4 : atPoint (k := 4) (TauCeti.mextDeriv bg) p =
      csymAlt3 (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) := by
    show TauCeti.mextDeriv bg p = _
    rw [TauCeti.mextDeriv_eq_extDeriv]; rfl
  have e3 : atPoint (k := 1) (gaugeForm bg (fun y => opTφ (bg y) (ζ y))) p =
      csymVec1 (fun i => csymGc w
        (csymAlt4 (fderiv ℝ (fun y : E7 => csymS1 (atPoint (k := 3) bg y) (atPoint (k := 3) ζ y)) p))
        (csymAlt3 (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p)) (csymTz w (atPoint (k := 3) ζ p)) i) := by
    unfold gaugeForm csymVec1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : gaugeFun bg (fun y => opTφ (bg y) (ζ y)) p (E7.e i) =
        csymGc w
          (csymAlt4 (fderiv ℝ (fun y : E7 => csymS1 (atPoint (k := 3) bg y) (atPoint (k := 3) ζ y)) p))
          (csymAlt3 (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p)) (csymTz w (atPoint (k := 3) ζ p)) i := by
      unfold gaugeFun codiff3 csymGc
      simp only [atPoint] at e5 e4 ⊢
      rw [e5, e4]
      erw [csymS2_apply, csymTz_apply]
      rfl
    exact congrArg (fun r => r • _) hi
  refine Prod.ext (e1.trans (by simp [csymPhi0, csymPhi1])) (Prod.ext (e2.trans ?_) (e3.trans ?_))
  · rw [jetTh]; simp only [csymPhi0, csymPhi1, Prod.snd_add, Prod.fst_add, map_add]
  · rw [jetS1]; simp only [csymPhi0, csymPhi1, Prod.snd_add, map_add, csymGc_add]
    rw [csymVec1_add]

theorem csymGc_zero (w : Alt 3) (i : Fin 7) : csymGc w 0 0 0 i = 0 := by
  unfold csymGc
  rw [map_zero, neg_zero, csym_inner2_zero_right, csym_inner3_zero_right]
  simp

theorem csymGc_smul (w : Alt 3) (c : ℝ) (D : Alt 5) (D4 : Alt 4) (ζt : Alt 3) (i : Fin 7) :
    csymGc w (c • D) D4 (c • ζt) i = c * csymGc w D D4 ζt i := by
  unfold csymGc
  rw [map_smul, csym_inner2_neg_right, csym_inner2_neg_right, csym_inner2_smul_right, csym_inner3_smul_right]
  ring

theorem csymVec1_smul (c : ℝ) (d : Fin 7 → ℝ) : csymVec1 (fun i => c * d i) = c • csymVec1 d := by
  unfold csymVec1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (c * d i) • _ = _
  rw [mul_smul]

theorem csymPhi0_zero (w : Alt 3) : csymPhi0 w 0 = 0 := by
  unfold csymPhi0
  simp only [ContinuousLinearMap.comp_zero, map_zero, csymGc_zero]
  rw [csymVec1_zero]; rfl

theorem csymPhi0_add (w : Alt 3) (Z Z' : E7 →L[ℝ] Alt 3) :
    csymPhi0 w (Z + Z') = csymPhi0 w Z + csymPhi0 w Z' := by
  refine Prod.ext (by simp [csymPhi0]) (Prod.ext (by simp [csymPhi0]) ?_)
  show csymVec1 (fun i => csymGc w (csymAlt4 ((csymS1 w).comp (Z + Z'))) 0 0 i) =
    csymVec1 (fun i => csymGc w (csymAlt4 ((csymS1 w).comp Z)) 0 0 i) +
      csymVec1 (fun i => csymGc w (csymAlt4 ((csymS1 w).comp Z')) 0 0 i)
  rw [← csymVec1_add]
  congr 1
  funext i
  rw [ContinuousLinearMap.comp_add, map_add, csymGc_add]

theorem csymPhi0_smul (w : Alt 3) (c : ℝ) (Z : E7 →L[ℝ] Alt 3) :
    csymPhi0 w (c • Z) = c • csymPhi0 w Z := by
  refine Prod.ext (by simp [csymPhi0]) (Prod.ext (by simp [csymPhi0]) ?_)
  show csymVec1 (fun i => csymGc w (csymAlt4 ((csymS1 w).comp (c • Z))) 0 0 i) =
    c • csymVec1 (fun i => csymGc w (csymAlt4 ((csymS1 w).comp Z)) 0 0 i)
  rw [← csymVec1_smul]
  congr 1
  funext i
  have := csymGc_smul w c (csymAlt4 ((csymS1 w).comp Z)) 0 0 i
  rw [smul_zero] at this
  rw [ContinuousLinearMap.comp_smul, map_smul]
  exact this

theorem csym_fderiv_add_arg {M : Alt 3 → (Alt 3 →L[ℝ] Alt 4)} {w : Alt 3}
    (hM : DifferentiableAt ℝ M w) (a b : Alt 3) :
    fderiv ℝ (fun w' => M w' (a + b)) w =
      fderiv ℝ (fun w' => M w' a) w + fderiv ℝ (fun w' => M w' b) w := by
  have ha : DifferentiableAt ℝ (fun w' => M w' a) w := hM.clm_apply (differentiableAt_const a)
  have hb : DifferentiableAt ℝ (fun w' => M w' b) w := hM.clm_apply (differentiableAt_const b)
  have : (fun w' => M w' (a + b)) = fun w' => M w' a + M w' b := by
    funext w'; exact map_add (M w') a b
  rw [this]; exact fderiv_add ha hb

theorem csym_fderiv_smul_arg {M : Alt 3 → (Alt 3 →L[ℝ] Alt 4)} {w : Alt 3}
    (hM : DifferentiableAt ℝ M w) (c : ℝ) (a : Alt 3) :
    fderiv ℝ (fun w' => M w' (c • a)) w = c • fderiv ℝ (fun w' => M w' a) w := by
  have ha : DifferentiableAt ℝ (fun w' => M w' a) w := hM.clm_apply (differentiableAt_const a)
  have : (fun w' => M w' (c • a)) = fun w' => c • M w' a := by
    funext w'; exact map_smul (M w') c a
  rw [this]; exact fderiv_const_smul ha c

theorem csymGc_add3 (w : Alt 3) (D D' : Alt 5) (D4 : Alt 4) (ζt ζt' : Alt 3) (i : Fin 7) :
    csymGc w (D + D') D4 (ζt + ζt') i = csymGc w D D4 ζt i + csymGc w D' D4 ζt' i := by
  unfold csymGc
  rw [map_add, neg_add, csym_inner2_add_right, csym_inner3_add_right]
  ring

theorem csym_diffAt_Th {w : Alt 3} (hw : IsPositive w) : DifferentiableAt ℝ csymTh w :=
  (csym_contDiffOn_Th.contDiffAt (isOpen_setOf_isPositive.mem_nhds hw)).differentiableAt (by simp)

theorem csym_diffAt_S1 {w : Alt 3} (hw : IsPositive w) : DifferentiableAt ℝ csymS1 w :=
  (csym_contDiffOn_S1.contDiffAt (isOpen_setOf_isPositive.mem_nhds hw)).differentiableAt (by simp)

theorem csymPhi1_add {w : Alt 3} (hw : IsPositive w) (L : E7 →L[ℝ] Alt 3) (a b : Alt 3) :
    csymPhi1 w L (a + b) = csymPhi1 w L a + csymPhi1 w L b := by
  refine Prod.ext (by simp [csymPhi1]) (Prod.ext ?_ ?_)
  · show csymAlt4 ((fderiv ℝ (fun w' => csymTh w' (a + b)) w).comp L) =
      csymAlt4 ((fderiv ℝ (fun w' => csymTh w' a) w).comp L) +
        csymAlt4 ((fderiv ℝ (fun w' => csymTh w' b) w).comp L)
    rw [csym_fderiv_add_arg (csym_diffAt_Th hw), ContinuousLinearMap.add_comp, map_add]
  · show csymVec1 (fun i => csymGc w
        (csymAlt4 ((fderiv ℝ (fun w' => csymS1 w' (a + b)) w).comp L)) (csymAlt3 L) (csymTz w (a + b)) i) =
      csymVec1 (fun i => csymGc w
        (csymAlt4 ((fderiv ℝ (fun w' => csymS1 w' a) w).comp L)) (csymAlt3 L) (csymTz w a) i) +
      csymVec1 (fun i => csymGc w
        (csymAlt4 ((fderiv ℝ (fun w' => csymS1 w' b) w).comp L)) (csymAlt3 L) (csymTz w b) i)
    rw [← csymVec1_add]
    refine congrArg csymVec1 (funext fun i => ?_)
    rw [csym_fderiv_add_arg (csym_diffAt_S1 hw), ContinuousLinearMap.add_comp, map_add, map_add,
      csymGc_add3]

theorem csymPhi1_smul {w : Alt 3} (hw : IsPositive w) (L : E7 →L[ℝ] Alt 3) (c : ℝ) (a : Alt 3) :
    csymPhi1 w L (c • a) = c • csymPhi1 w L a := by
  refine Prod.ext (by simp [csymPhi1]) (Prod.ext ?_ ?_)
  · show csymAlt4 ((fderiv ℝ (fun w' => csymTh w' (c • a)) w).comp L) =
      c • csymAlt4 ((fderiv ℝ (fun w' => csymTh w' a) w).comp L)
    rw [csym_fderiv_smul_arg (csym_diffAt_Th hw), ContinuousLinearMap.smul_comp, map_smul]
  · show csymVec1 (fun i => csymGc w
        (csymAlt4 ((fderiv ℝ (fun w' => csymS1 w' (c • a)) w).comp L)) (csymAlt3 L) (csymTz w (c • a)) i) =
      c • csymVec1 (fun i => csymGc w
        (csymAlt4 ((fderiv ℝ (fun w' => csymS1 w' a) w).comp L)) (csymAlt3 L) (csymTz w a) i)
    rw [← csymVec1_smul]
    refine congrArg csymVec1 (funext fun i => ?_)
    rw [csym_fderiv_smul_arg (csym_diffAt_S1 hw), ContinuousLinearMap.smul_comp, map_smul, map_smul,
      csymGc_smul]

theorem csymPhi1_zero_zero (w : Alt 3) : csymPhi1 w 0 0 = 0 := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show csymAlt4 ((fderiv ℝ (fun w' => csymTh w' 0) w).comp 0) = 0
    simp
  · show csymVec1 (fun i => csymGc w
        (csymAlt4 ((fderiv ℝ (fun w' => csymS1 w' 0) w).comp 0)) (csymAlt3 0) (csymTz w 0) i) = 0
    simp only [ContinuousLinearMap.comp_zero, map_zero, csymGc_zero]
    exact csymVec1_zero

noncomputable def csymSymDT (w : Alt 3) (j : Fin 7) (ζ₀ : Alt 3) : Alt 4 × Alt 5 × Alt 1 :=
  dTComponents (M := E7) (fun _ => w)
    (fun p => ((show EuclideanSpace ℝ (Fin 7) from p) j) • ζ₀) 0

noncomputable def csymSymBDT (w : Alt 3) (L : E7 →L[ℝ] Alt 3) (ζ₀ : Alt 3) : Alt 4 × Alt 5 × Alt 1 :=
  dTComponents (M := E7) (fun p => w + L p) (fun _ => ζ₀) 0

theorem csym_symDT_eq {w : Alt 3} (hw : IsPositive w) (j : Fin 7) (ζ₀ : Alt 3) :
    csymSymDT w j ζ₀ = csymPhi0 w ((E7.coord j).smulRight ζ₀) := by
  have hd : HasFDerivAt (fun q : E7 => (E7.coord j q) • ζ₀) ((E7.coord j).smulRight ζ₀) 0 :=
    (E7.coord j).hasFDerivAt.smul_const ζ₀
  have := csym_dT_jet (bg := fun _ => w)
    (ζ := fun p => ((show EuclideanSpace ℝ (Fin 7) from p) j) • ζ₀) (p := 0) hw
    (differentiableAt_const _) hd.differentiableAt
  unfold csymSymDT
  rw [this]
  have h1 : fderiv ℝ (fun q : E7 => atPoint (k := 3) (fun _ : E7 => w) q) 0 = 0 := by
    show fderiv ℝ (fun _ : E7 => w) 0 = 0
    simp
  have h2 : fderiv ℝ (fun q : E7 => atPoint (k := 3)
      (fun p : E7 => ((show EuclideanSpace ℝ (Fin 7) from p) j) • ζ₀) q) 0 = (E7.coord j).smulRight ζ₀ :=
    hd.fderiv
  have h3 : atPoint (k := 3) (fun p : E7 => ((show EuclideanSpace ℝ (Fin 7) from p) j) • ζ₀) 0 = 0 := by
    show ((show EuclideanSpace ℝ (Fin 7) from (0 : E7)) j) • ζ₀ = 0
    have h0 : ((show EuclideanSpace ℝ (Fin 7) from (0 : E7)) j) = 0 := rfl
    rw [h0, zero_smul]
  rw [h1, h2, h3]
  show csymPhi1 w 0 0 + _ = _
  rw [csymPhi1_zero_zero, zero_add]
  rfl

theorem csym_symBDT_eq {w : Alt 3} (hw : IsPositive w) (L : E7 →L[ℝ] Alt 3) (ζ₀ : Alt 3) :
    csymSymBDT w L ζ₀ = csymPhi1 w L ζ₀ := by
  have hd : HasFDerivAt (fun q : E7 => w + L q) L 0 := by
    simpa using (L.hasFDerivAt).const_add w
  have := csym_dT_jet (bg := fun p => w + L p) (ζ := fun _ => ζ₀) (p := 0)
    (by show IsPositive (w + L 0); simpa using hw) hd.differentiableAt (differentiableAt_const _)
  unfold csymSymBDT
  rw [this]
  have h1 : fderiv ℝ (fun q : E7 => atPoint (k := 3) (fun p : E7 => w + L p) q) 0 = L := hd.fderiv
  have h2 : fderiv ℝ (fun q : E7 => atPoint (k := 3) (fun _ : E7 => ζ₀) q) 0 = 0 := by
    show fderiv ℝ (fun _ : E7 => ζ₀) 0 = 0
    simp
  have h3 : atPoint (k := 3) (fun p : E7 => w + L p) 0 = w := by
    show w + L 0 = w
    simp
  rw [h1, h2, h3]
  show _ + csymPhi0 w 0 = _
  rw [csymPhi0_zero, add_zero]
  rfl

theorem csym_symDT_linear {w : Alt 3} (hw : IsPositive w) (j : Fin 7) :
    IsLinearMap ℝ (csymSymDT w j) := by
  refine ⟨fun a b => ?_, fun c a => ?_⟩
  · rw [csym_symDT_eq hw, csym_symDT_eq hw, csym_symDT_eq hw, ← csymPhi0_add]
    congr 1
    ext1 v; simp
  · rw [csym_symDT_eq hw, csym_symDT_eq hw, ← csymPhi0_smul]
    congr 1
    ext1 v; exact smul_comm ((E7.coord j) v) c a

theorem csym_symBDT_linear {w : Alt 3} (hw : IsPositive w) (L : E7 →L[ℝ] Alt 3) :
    IsLinearMap ℝ (csymSymBDT w L) := by
  refine ⟨fun a b => ?_, fun c a => ?_⟩
  · rw [csym_symBDT_eq hw, csym_symBDT_eq hw, csym_symBDT_eq hw, csymPhi1_add hw]
  · rw [csym_symBDT_eq hw, csym_symBDT_eq hw, csymPhi1_smul hw]

noncomputable def csymIota3 (v : E7) : Alt 3 →L[ℝ] Alt 2 :=
  (ContinuousLinearMap.apply ℝ (Alt 2) v).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E7) (F := ℝ) (n := 2)).toContinuousLinearMap

noncomputable def csymIota4 (v : E7) : Alt 4 →L[ℝ] Alt 3 :=
  (ContinuousLinearMap.apply ℝ (Alt 3) v).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E7) (F := ℝ) (n := 3)).toContinuousLinearMap

theorem csymIota3_apply (v : E7) (w : Alt 3) : csymIota3 v w = w.curryLeft v := rfl
theorem csymIota4_apply (v : E7) (w : Alt 4) : csymIota4 v w = w.curryLeft v := rfl

theorem csymVec1_contDiffOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {c : Fin 7 → P → ℝ} (hc : ∀ i, ContDiffOn ℝ ∞ (c i) s) :
    ContDiffOn ℝ ∞ (fun p => csymVec1 (fun i => c i p)) s := by
  unfold csymVec1
  exact ContDiffOn.sum fun i _ => (hc i).smul contDiffOn_const

theorem csym_contDiff_Alt4 : ContDiff ℝ ∞ (fun Z : E7 →L[ℝ] Alt 4 => csymAlt4 Z) := by
  apply ContinuousLinearMap.contDiff

theorem csym_contDiff_Alt3 : ContDiff ℝ ∞ (fun Z : E7 →L[ℝ] Alt 3 => csymAlt3 Z) := by
  apply ContinuousLinearMap.contDiff

theorem csym_symDT_smooth (j : Fin 7) (ζ₀ : Alt 3) :
    ContDiffOn ℝ ∞ (fun w => csymPhi0 w ((E7.coord j).smulRight ζ₀)) {w : Alt 3 | IsPositive w} := by
  have hTh := csym_contDiffOn_Th
  have hS1 := csym_contDiffOn_S1
  have hS2 := csym_contDiffOn_S2
  have hc : ContDiffOn ℝ ∞ (fun w => (csymS1 w).comp ((E7.coord j).smulRight ζ₀))
      {w : Alt 3 | IsPositive w} := hS1.clm_comp contDiffOn_const
  have hc2 : ContDiffOn ℝ ∞ (fun w => (csymTh w).comp ((E7.coord j).smulRight ζ₀))
      {w : Alt 3 | IsPositive w} := hTh.clm_comp contDiffOn_const
  have hD5 : ContDiffOn ℝ ∞ (fun w => csymAlt4 ((csymS1 w).comp ((E7.coord j).smulRight ζ₀)))
      {w : Alt 3 | IsPositive w} :=
    csym_contDiff_Alt4.comp_contDiffOn hc
  have hβ : ContDiffOn ℝ ∞ (fun w => -(csymS2 w (csymAlt4 ((csymS1 w).comp ((E7.coord j).smulRight ζ₀)))))
      {w : Alt 3 | IsPositive w} := (hS2.clm_apply hD5).neg
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)
  · exact contDiffOn_const
  · exact csym_contDiff_Alt4.comp_contDiffOn hc2
  · refine csymVec1_contDiffOn fun i => ?_
    have hα : ContDiffOn ℝ ∞ (fun w : Alt 3 => csymIota3 (E7.e i) w) {w : Alt 3 | IsPositive w} :=
      (csymIota3 (E7.e i)).contDiff.contDiffOn
    have h2 := csym_contDiffOn_inner2 (P := Alt 3) (s := {w : Alt 3 | IsPositive w})
      (w' := fun w => w) (α := fun w => csymIota3 (E7.e i) w) (β := fun w => -(csymS2 w
        (csymAlt4 ((csymS1 w).comp ((E7.coord j).smulRight ζ₀)))))
      contDiffOn_id (fun p hp => hp) hα hβ
    refine h2.congr fun w hw => ?_
    simp only [csymGc, csym_inner3_zero_right, add_zero, csymIota3_apply]

theorem csym_symBDT_smooth (ζ₀ : Alt 3) :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => csymPhi1 q.1 q.2 ζ₀)
      ({w : Alt 3 | IsPositive w} ×ˢ Set.univ) := by
  set s : Set (Alt 3 × (E7 →L[ℝ] Alt 3)) := {w : Alt 3 | IsPositive w} ×ˢ Set.univ with hs
  have hmaps : Set.MapsTo (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => q.1) s {w : Alt 3 | IsPositive w} :=
    fun q hq => hq.1
  have hfst : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => q.1) s := contDiffOn_fst
  have hsnd : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => q.2) s := contDiffOn_snd
  have hgTh : ContDiffOn ℝ ∞ (fun w' => csymTh w' ζ₀) {w : Alt 3 | IsPositive w} :=
    csym_contDiffOn_Th.clm_apply contDiffOn_const
  have hgS1 : ContDiffOn ℝ ∞ (fun w' => csymS1 w' ζ₀) {w : Alt 3 | IsPositive w} :=
    csym_contDiffOn_S1.clm_apply contDiffOn_const
  have hG : ContDiffOn ℝ ∞ (fun w => fderiv ℝ (fun w' => csymTh w' ζ₀) w) {w : Alt 3 | IsPositive w} :=
    hgTh.fderiv_of_isOpen isOpen_setOf_isPositive (by simp)
  have hG1 : ContDiffOn ℝ ∞ (fun w => fderiv ℝ (fun w' => csymS1 w' ζ₀) w) {w : Alt 3 | IsPositive w} :=
    hgS1.fderiv_of_isOpen isOpen_setOf_isPositive (by simp)
  have hGq : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) =>
      (fderiv ℝ (fun w' => csymTh w' ζ₀) q.1).comp q.2) s :=
    (hG.comp hfst hmaps).clm_comp hsnd
  have hG1q : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) =>
      (fderiv ℝ (fun w' => csymS1 w' ζ₀) q.1).comp q.2) s :=
    (hG1.comp hfst hmaps).clm_comp hsnd
  have hD5 : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) =>
      csymAlt4 ((fderiv ℝ (fun w' => csymS1 w' ζ₀) q.1).comp q.2)) s :=
    csym_contDiff_Alt4.comp_contDiffOn hG1q
  have hβ : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) =>
      -(csymS2 q.1 (csymAlt4 ((fderiv ℝ (fun w' => csymS1 w' ζ₀) q.1).comp q.2)))) s :=
    ((csym_contDiffOn_S2.comp hfst hmaps).clm_apply hD5).neg
  have hα : ∀ i, ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => csymIota3 (E7.e i) q.1) s :=
    fun i => ((csymIota3 (E7.e i)).contDiff.comp_contDiffOn hfst)
  have hα3 : ∀ i, ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) =>
      csymIota4 (E7.e i) (csymAlt3 q.2)) s :=
    fun i => ((csymIota4 (E7.e i)).contDiff.comp_contDiffOn
      (csym_contDiff_Alt3.comp_contDiffOn hsnd))
  have hβ3 : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => csymTz q.1 ζ₀) s :=
    (csym_contDiffOn_Tz.comp hfst hmaps).clm_apply contDiffOn_const
  refine ContDiffOn.prodMk contDiffOn_const (ContDiffOn.prodMk ?_ ?_)
  · exact csym_contDiff_Alt4.comp_contDiffOn hGq
  · refine csymVec1_contDiffOn fun i => ?_
    have h2 := csym_contDiffOn_inner2 (P := Alt 3 × (E7 →L[ℝ] Alt 3)) (s := s)
      (w' := fun q => q.1) (α := fun q => csymIota3 (E7.e i) q.1)
      (β := fun q => -(csymS2 q.1 (csymAlt4 ((fderiv ℝ (fun w' => csymS1 w' ζ₀) q.1).comp q.2))))
      hfst (fun q hq => hq.1) (hα i) hβ
    have h3 := csym_contDiffOn_inner3 (P := Alt 3 × (E7 →L[ℝ] Alt 3)) (s := s)
      (w' := fun q => q.1) (α := fun q => csymIota4 (E7.e i) (csymAlt3 q.2))
      (β := fun q => csymTz q.1 ζ₀) hfst (fun q hq => hq.1) (hα3 i) hβ3
    refine (h2.add h3).congr fun q hq => ?_
    simp only [csymGc, csymIota3_apply, csymIota4_apply]

end Existence
end EinsteinSmallDiameter
