import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux3

/-!
# `curvF_monopoleClause`: general plane, local structure

Generalisation of `CurvatureMonopoleAux{2,3}` from the base plane `(Fm, 0, 0, 0)` to an arbitrary `p : PlaneIdx`
(labels `(a, b, c) = (2m, 2n, 2j)` of the plane `Φ_F(plane σ a b c)`): array `mn = (m, n)`, charge `j`.
`XplP P p` are the transverse coordinates `Xpl` of `Tubes.lean` as a map to `ℝ³`; in the chart they are
`Xarr(2m,2n) ∘ Φ_F⁻¹ − s_p`, `s_p = (0, 0, 2 j L_T)` (the position of the charge). By `arrayPot_periodic`,
`𝔥(X) = 𝔥(X − s_p)`, so `𝔥 + 2g_s/|X − s_p|` is smooth near the plane.
-/

open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CM
open Construction Nil Assembly.Potentials Curv.CS Curv.CD Filter Construction.PrequantumCert

/-- The array `(m, n)` of the plane `p` (`a = 2m`, `b = 2n`). -/
def mnP (p : PlaneIdx) : ℤ × ℤ := (p.a / 2, p.b / 2)

lemma mnP_a (p : PlaneIdx) : p.a = 2 * (mnP p).1 := by
  have h := p.par; simp only [Fam.par] at h; simp only [mnP]; omega

lemma mnP_b (p : PlaneIdx) : p.b = 2 * (mnP p).2 := by
  have h := p.par; simp only [Fam.par] at h; simp only [mnP]; omega

/-- The charge index `j` of the plane `p` (`c = 2j`). -/
def jP (p : PlaneIdx) : ℤ := p.c / 2

lemma jP_c (p : PlaneIdx) : p.c = 2 * jP p := by
  have h := p.par; simp only [Fam.par] at h; simp only [jP]; omega

/-- The position `(0, 0, c L_T) = (0, 0, 2 j L_T)` of the charge of `p` in the array coordinates. -/
noncomputable def shiftP (P : Params) (p : PlaneIdx) : Assembly.Potentials.E3 := (P.LT * (p.c : ℝ)) • ez

lemma shiftP_apply (P : Params) (p : PlaneIdx) :
    shiftP P p 0 = 0 ∧ shiftP P p 1 = 0 ∧ shiftP P p 2 = P.LT * p.c := by
  simp [shiftP, ez]

/-- The transverse coordinates `Xpl` of the plane `p`, as a map to `ℝ³`. -/
noncomputable def XplP (P : Params) (p : PlaneIdx) (y : H) : Fin 3 → ℝ :=
  ![(Xpl P.L2 P.L3 P.LT p y).1, (Xpl P.L2 P.L3 P.LT p y).2.1, (Xpl P.L2 P.L3 P.LT p y).2.2]

lemma XplP_eq (P : Params) (p : PlaneIdx) (y : H) (i : Fin 3) :
    XplP P p y i = (Xarr P (2 * (mnP p).1) (2 * (mnP p).2) ((Phi p.F)⁻¹ y) - shiftP P p) i := by
  obtain ⟨s0, s1, s2⟩ := shiftP_apply P p
  simp only [PiLp.sub_apply]
  fin_cases i
  · simp only [Fin.zero_eta, XplP, Matrix.cons_val_zero, Xpl_fst, fa_Xarr0, s0]
    rw [← mnP_a p]; ring
  · show (Xpl P.L2 P.L3 P.LT p y).2.1 = (Xarr P _ _ ((Phi p.F)⁻¹ y)) 1 - (shiftP P p) 1
    rw [Xpl_snd, fa_Xarr1, s1, ← mnP_b p]; ring
  · show (Xpl P.L2 P.L3 P.LT p y).2.2 = (Xarr P _ _ ((Phi p.F)⁻¹ y)) 2 - (shiftP P p) 2
    rw [Xpl_thd, fa_Xarr2, s2, ← mnP_a p, ← mnP_b p]; ring

/-- `plane Fm a b c` is a plane `p.toSet` of the index type, with `p.F = Fm`. -/
lemma exists_planeIdx (Fm : Fam) (a b c : ℤ) (h : Fm.par a b c) :
    ∃ p : PlaneIdx, p.F = Fm ∧ plane Fm a b c = p.toSet := by
  have hmem : plane Fm a b c ∈ {P | ∃ a b c : ℤ, Fm.par a b c ∧ P = plane Fm a b c} := ⟨a, b, c, h, rfl⟩
  rw [← lem_planes_a Fm] at hmem
  obtain ⟨Q, ⟨a0, b0, c0, h0, rfl⟩, hQ⟩ := hmem
  refine ⟨⟨Fm, a0, b0, c0, h0⟩, rfl, ?_⟩
  simp only [PlaneIdx.toSet]
  rw [show (Phi Fm : H → H) '' plane Fam.F0 a0 b0 c0 = (fun P : Set H => Phi Fm '' P) (plane Fam.F0 a0 b0 c0) from rfl, hQ]

lemma toSet_subset_planeSet (p : PlaneIdx) : p.toSet ⊆ planeSet := by
  rw [planeSet_eq_iUnion]; exact Set.subset_iUnion (fun p : PlaneIdx => p.toSet) p

/-- `𝔥` is invariant under the translation by the charge position `s_p`. -/
lemma hArr_shift (P : Params) (p : PlaneIdx) (X : Assembly.Potentials.E3) : hArr P (X - shiftP P p) = hArr P X := by
  have hT := P.LT_pos
  have hc : (p.c : ℝ) = 2 * (jP p : ℝ) := by exact_mod_cast jP_c p
  have e : (1 / P.LT) • (X - shiftP P p) = (1 / P.LT) • X - (jP p) • ((2 : ℝ) • ez) := by
    ext i
    simp only [shiftP, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, zsmul_eq_mul, hc]
    field_simp
  have h2 : arrayPot ((1 / P.LT) • (X - shiftP P p)) = arrayPot ((1 / P.LT) • X) := by
    rw [e]
    exact (show Function.Periodic arrayPot ((2 : ℝ) • ez) from arrayPot_periodic).sub_zsmul_eq (jP p)
  unfold hArr
  rw [h2]

lemma fderiv_hArr_shift (P : Params) (p : PlaneIdx) (X : Assembly.Potentials.E3) :
    fderiv ℝ (hArr P) (X - shiftP P p) = fderiv ℝ (hArr P) X := by
  have e : (fun Y : Assembly.Potentials.E3 => hArr P (Y - shiftP P p)) = hArr P := funext (hArr_shift P p)
  have := fderiv_comp_sub (𝕜 := ℝ) (f := hArr P) (x := X) (shiftP P p)
  rw [e] at this
  exact this.symm


/-- `Gsigma` near the plane of the array `mn`: only the array `mn` contributes and its cut-off is `1`. -/
lemma Gsigma_near_mn (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (w : E6)
    (hw : ‖baseUnit P (toE6.symm w) - latPt mn‖ < 1 / 8) :
    Gsigma P (toE6.symm w) = -starPerp P (toE6.symm w) (dH (hbarReg P) (toE6.symm w)) +
      (2 * Scales.mt P * hbarReg P (toE6.symm w)) • kappa P (toE6.symm w) - starXdh P mn (toE6.symm w) := by
  unfold Gsigma
  have hsum : ∑' mn' : ℤ × ℤ, GTerm P mn' (toE6.symm w) = GTerm P mn (toE6.symm w) := by
    apply tsum_eq_single mn
    intro mn' hmn
    apply GTerm_eq_zero_far P h23 mn' w w _ (by simp)
    have hl : (1 : ℝ) ≤ ‖latPt mn' - latPt mn‖ := by
      rw [latPt_sub]
      obtain ⟨h1, h2⟩ := norm_latPt_ge (mn' - mn)
      by_contra hlt
      push Not at hlt
      apply hmn
      have a1 : |((mn' - mn).1 : ℝ)| < 1 := lt_of_le_of_lt h1 hlt
      have a2 : |((mn' - mn).2 : ℝ)| < 1 := lt_of_le_of_lt h2 hlt
      have b1 : (mn' - mn).1 = 0 := by
        have : |(mn' - mn).1| < 1 := by exact_mod_cast a1
        rw [abs_lt] at this; omega
      have b2 : (mn' - mn).2 = 0 := by
        have : |(mn' - mn).2| < 1 := by exact_mod_cast a2
        rw [abs_lt] at this; omega
      have : mn' - mn = 0 := Prod.ext b1 b2
      exact sub_eq_zero.mp this
    have := norm_sub_le_norm_sub_add_norm_sub (latPt mn') (baseUnit P (toE6.symm w)) (latPt mn)
    rw [norm_sub_rev (latPt mn') (baseUnit P (toE6.symm w))] at this
    linarith
  have hchi : ∀ w' : E6, ‖baseUnit P (toE6.symm w') - latPt mn‖ < 1 / 8 → chiB P mn (toE6.symm w') = 1 := by
    intro w' hw'
    rw [chiB_eq P h23]
    exact cutoff_of_le (by linarith)
  have hd : dH (chiB P mn) (toE6.symm w) = 0 := by
    apply dH_eq_zero_of_eventuallyEq (c := 1)
    filter_upwards [(isOpen_nearLat P mn (1 / 8)).mem_nhds hw] with w' hw'
    exact hchi w' hw'
  have e : (∑' mn' : ℤ × ℤ, (-(chiB P mn' (toE6.symm w) • starXdh P mn' (toE6.symm w)) -
      ellB P mn' (toE6.symm w) • starPerp P (toE6.symm w) (dH (chiB P mn') (toE6.symm w)) -
      wedge2 (dH (chiB P mn') (toE6.symm w)) (aB P mn' (toE6.symm w) + bB P mn' (toE6.symm w)))) =
      -starXdh P mn (toE6.symm w) := by
    have h1 : (∑' mn' : ℤ × ℤ, (-(chiB P mn' (toE6.symm w) • starXdh P mn' (toE6.symm w)) -
      ellB P mn' (toE6.symm w) • starPerp P (toE6.symm w) (dH (chiB P mn') (toE6.symm w)) -
      wedge2 (dH (chiB P mn') (toE6.symm w)) (aB P mn' (toE6.symm w) + bB P mn' (toE6.symm w)))) =
        GTerm P mn (toE6.symm w) := hsum
    rw [h1]
    unfold GTerm
    rw [hd, hchi w hw]
    simp [starPerp_zero, wedge2_zero_left]
  rw [e]; abel

/-- The singular direction form `Σ_k Y_k dX_{k+1} ∧ dX_{k+2}`, `Y = X − s_p` (position relative to the charge). -/
noncomputable def singFormS (P : Params) (p : PlaneIdx) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  let X := Xarr P (2 * (mnP p).1) (2 * (mnP p).2) y - shiftP P p
  let dX : Fin 3 → E6 →L[ℝ] ℝ := fun i ↦ dH (Xc P (mnP p) i) y
  X 0 • wedge2 (dX 1) (dX 2) + X 1 • wedge2 (dX 2) (dX 0) + X 2 • wedge2 (dX 0) (dX 1)

lemma starXdh_decompS (P : Params) (p : PlaneIdx) (y : H)
    (hX0 : Xarr P (2 * (mnP p).1) (2 * (mnP p).2) y - shiftP P p ≠ 0)
    (hX : ‖Xarr P (2 * (mnP p).1) (2 * (mnP p).2) y - shiftP P p‖ < P.LT) :
    starXdh P (mnP p) y =
      starXg P (mnP p) (fderiv ℝ (hreg P) (Xarr P (2 * (mnP p).1) (2 * (mnP p).2) y - shiftP P p)) y +
      (2 * P.gs * (‖Xarr P (2 * (mnP p).1) (2 * (mnP p).2) y - shiftP P p‖ ^ 3)⁻¹) • singFormS P p y := by
  rw [starXdh_eq_starXg, ← fderiv_hArr_shift P p]
  unfold starXg singFormS
  simp only [fderiv_hArr P _ hX0 hX, EuclideanSpace.inner_single_right, conj_trivial, smul_add, add_smul,
    smul_smul]
  module

/-- The regular part of `⋆_X d𝔥` near the charge of `p` (chart function). -/
noncomputable def Sg0S (P : Params) (p : PlaneIdx) (v : E6) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  starXg P (mnP p) (fderiv ℝ (hreg P) (Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm v) - shiftP P p))
    (toE6.symm v)

lemma Gsigma_decompS (P : Params) (h23 : P.L2 = P.L3) (p : PlaneIdx) (v : E6)
    (hv : ‖baseUnit P (toE6.symm v) - latPt (mnP p)‖ < 1 / 8)
    (hX0 : Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm v) - shiftP P p ≠ 0)
    (hX : ‖Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm v) - shiftP P p‖ < P.LT) :
    Gsigma P (toE6.symm v) = Rb0 P v - Sg0S P p v -
      (2 * P.gs * (‖Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm v) - shiftP P p‖ ^ 3)⁻¹) •
        singFormS P p (toE6.symm v) := by
  rw [Gsigma_near_mn P h23 (mnP p) v hv, starXdh_decompS P p _ hX0 hX]
  unfold Rb0 Sg0S
  abel

lemma contDiffAt_Sg0S (P : Params) (p : PlaneIdx) (v : E6)
    (hv : ‖Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm v) - shiftP P p‖ < P.LT) :
    ContDiffAt ℝ ∞ (Sg0S P p) v := by
  have hg : ContDiffAt ℝ ∞ (fun w : E6 =>
      fderiv ℝ (hreg P) (Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm w) - shiftP P p)) v :=
    ContDiffAt.comp (g := fderiv ℝ (hreg P)) v ((contDiffAt_hreg P _ hv).fderiv_right (m := ∞) le_rfl)
      ((contDiff_Xarr P (2 * (mnP p).1) (2 * (mnP p).2)).sub contDiff_const).contDiffAt
  have hd : ∀ i, ContDiffAt ℝ ∞ (fun w : E6 => dH (Xc P (mnP p) i) (toE6.symm w)) v :=
    fun i => contDiffAt_dH (contDiff_Xc P (mnP p) i).contDiffAt
  unfold Sg0S starXg
  exact (((hg.clm_apply contDiffAt_const).smul (contDiffAt_wedge2 (hd 1) (hd 2))).add
    ((hg.clm_apply contDiffAt_const).smul (contDiffAt_wedge2 (hd 2) (hd 0)))).add
    ((hg.clm_apply contDiffAt_const).smul (contDiffAt_wedge2 (hd 0) (hd 1)))

/-- The transverse coordinates of `p` in the chart. -/
noncomputable def nuP (P : Params) (p : PlaneIdx) (w : E6) : Fin 3 → ℝ := XplP P p (toE6.symm w)

lemma nuP_eq (P : Params) (p : PlaneIdx) (w : E6) (i : Fin 3) :
    nuP P p w i = (Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm (psiE p.F w)) - shiftP P p) i := by
  rw [toE6_symm_psiE]; exact XplP_eq P p _ i

lemma contDiff_nuP_i (P : Params) (p : PlaneIdx) (i : Fin 3) :
    ContDiff ℝ ∞ (fun w : E6 => nuP P p w i) := by
  have : (fun w : E6 => nuP P p w i) = fun w => (Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm (psiE p.F w)) -
      shiftP P p) i := funext fun w => nuP_eq P p w i
  rw [this]
  have h1 : ContDiff ℝ ∞ (fun z : E6 => (Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm z) - shiftP P p) i) :=
    (contDiff_coord3 i).comp ((contDiff_Xarr P _ _).sub contDiff_const)
  exact h1.comp (contDiff_psiE p.F)

/-- `|ν|²` in the chart. -/
noncomputable def nu2P (P : Params) (p : PlaneIdx) (w : E6) : ℝ :=
  nuP P p w 0 ^ 2 + nuP P p w 1 ^ 2 + nuP P p w 2 ^ 2

lemma contDiff_nu2P (P : Params) (p : PlaneIdx) : ContDiff ℝ ∞ (nu2P P p) := by
  unfold nu2P
  exact (((contDiff_nuP_i P p 0).pow 2).add ((contDiff_nuP_i P p 1).pow 2)).add ((contDiff_nuP_i P p 2).pow 2)

lemma rPlane_eqP (P : Params) (p : PlaneIdx) (w : E6) :
    rPlane P.L2 P.L3 P.LT p (toE6.symm w) = Real.sqrt (nu2P P p w) := by
  unfold rPlane nu2P nuP XplP
  simp

lemma tube_iffP (P : Params) (p : PlaneIdx) (w : E6) {R : ℝ} (hR : 0 < R) :
    rPlane P.L2 P.L3 P.LT p (toE6.symm w) < R ↔ nu2P P p w < R ^ 2 := by
  rw [rPlane_eqP, Real.sqrt_lt' hR]

lemma norm_Y_eq (P : Params) (p : PlaneIdx) (w : E6) :
    ‖Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm (psiE p.F w)) - shiftP P p‖ = Real.sqrt (nu2P P p w) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  unfold nu2P
  simp only [Real.norm_eq_abs, sq_abs, ← nuP_eq]

end CM
end Curv
end Approx
end EinsteinSmallDiameter
