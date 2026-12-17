import EinsteinSmallDiameter.Approx.ExtGammaExtAux2
import EinsteinSmallDiameter.Approx.ACoreSmoothAux
import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux6
import EinsteinSmallDiameter.Approx.BulkTorsionSmooth

/-!
# `ExtGammaExtAux3`: the potentials near the base plane, scalar smoothness of `φ_ext`

* `hσ_near`: near the base plane of `F0` (`‖baseUnit y‖ < 1/8`): `h_σ = h̄^r + ε·arrayPot(X/L_T) − 2εγ` (only the array `b = 0` contributes).
* `hReg`: `h_{F'}(chartF) + (2g_s/‖X‖ if F' = Fm)`; smooth on the wide tube `‖X‖ < 3L_T/8` (`hReg_contDiffAt`).
* `sF_eq`: `c_F − w_F = Σ_{F' ≠ F} hReg F'`, hence smooth (`sF_contDiffAt`).
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtX4

open Construction Existence Nil Curv Curv.CM Curv.CS Curv.CD Construction.PrequantumCert EndDefs BulkTorsion

theorem hσ_near (P : Params) (h23 : P.L2 = P.L3) (y : H) (hy : ‖baseUnit P y - latPt (0, 0)‖ < 1 / 8) :
    hσ P y = hbarReg P y + (Scales.ε P * Assembly.Potentials.arrayPot
        ((1 / P.LT) • Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2) y) - 2 * Scales.ε P * Real.eulerMascheroniConstant) := by
  rw [hσ_eq_reg_all P h23 y]
  congr 1
  have hb : ‖baseUnit P y‖ < 1 / 8 := by simpa [latPt_zero] using hy
  have hchi0 : ∀ mn : ℤ × ℤ, mn ≠ (0, 0) → chiB P mn y = 0 := by
    intro mn hmn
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
    have := norm_sub_norm_le (latPt mn) (baseUnit P y)
    rw [norm_sub_rev] at this
    rw [chiB_eq P h23]
    exact cutoff_of_ge (by linarith)
  have hchi1 : chiB P (0, 0) y = 1 := by
    rw [chiB_eq P h23]
    exact cutoff_of_le (by linarith)
  rw [tsum_eq_single (0, 0)]
  · rw [hchi1, one_mul]; rfl
  · intro mn hmn
    rw [hchi0 mn hmn, zero_mul]

theorem contDiff_ofSub1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiff ℝ ∞ (fun u : E →L[ℝ] ℝ => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) u) := by
  let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact e.contDiff

theorem contDiffAt_wedgeG {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k l : ℕ} {f : X → E [⋀^Fin k]→L[ℝ] ℝ} {g : X → E [⋀^Fin l]→L[ℝ] ℝ} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => ContinuousAlternatingMap.wedge (f y) (g y)) x := by
  simpa only [ContinuousAlternatingMap.wedge_def] using
    ContDiffAt.pairedWedge (μ := fun _ : X => ContinuousLinearMap.mul ℝ ℝ) contDiffAt_const hf hg

theorem contDiff_baseE (P : Params) (a : Fin 6) :
    ContDiff ℝ ∞ (fun w : E6 => baseE P a (toE6.symm w)) :=
  contDiff_ofSub1.comp (contDiff_eLin P a)

theorem contDiff_baseE3 (P : Params) (a b c : Fin 6) :
    ContDiff ℝ ∞ (fun w : E6 => baseE3 P a b c (toE6.symm w)) := by
  unfold baseE3
  exact (contDiff_baseE P a).wedge ((contDiff_baseE P b).wedge (contDiff_baseE P c))

theorem contDiff_baseJ0 (P : Params) : ContDiff ℝ ∞ (fun w : E6 => baseJ0 P (toE6.symm w)) := by
  unfold baseJ0
  exact ((((contDiff_baseE P 0).wedge (contDiff_baseE P 5)).neg).sub
    ((contDiff_baseE P 1).wedge (contDiff_baseE P 3))).add ((contDiff_baseE P 2).wedge (contDiff_baseE P 4))

theorem contDiff_nxPullB {k : ℕ} (P : Params) (Fm : Fam) (om : H → E6 [⋀^Fin k]→L[ℝ] ℝ)
    (hom : ContDiff ℝ ∞ (fun w : E6 => om (toE6.symm w))) : ContDiff ℝ ∞ (nxPullB P Fm om) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hf : ContDiffAt ℝ ((∞ : WithTop ℕ∞) + 1) (chartFE P Fm) p :=
    ((contDiff_chartFE P Fm).of_le (by simp)).contDiffAt
  have h := hf.differentialForm_pullback (η := fun w : E6 => om (toE6.symm w)) hom.contDiffAt
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  simp only [nxPullB, chartFE, Equiv.symm_apply_apply]

theorem Xarr_chart0 (P : Params) (q : NX) :
    Xarr P (2 * (0 : ℤ × ℤ).1) (2 * (0 : ℤ × ℤ).2)
      (prodChart (q.1 0) (q.1 1) (q.1 2) (q.2 0 / P.L2) (q.2 1 / P.L3) (q.2 2 / P.LT)) = q.2 := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  ext i
  fin_cases i <;> simp [Xarr, mk3, XP, prodChart] <;> field_simp <;> ring

/-- The potential `h_{F'}` along the product chart of the base plane of `Fm`, with the monopole singularity of the own
family removed. -/
noncomputable def hReg (P : Params) (Fm F' : Fam) (p : NX) : ℝ :=
  hF P F' (chartF P Fm p.1 p.2) + (if F' = Fm then 2 * P.gs / ‖p.2‖ else 0)

theorem baseUnit_chart_lt (P : Params) (q : NX) (hq : ‖q.2‖ < 3 * P.LT / 8) :
    ‖baseUnit P (prodChart (q.1 0) (q.1 1) (q.1 2) (q.2 0 / P.L2) (q.2 1 / P.L3) (q.2 2 / P.LT)) -
      latPt (0, 0)‖ < 1 / 8 := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  have hge := P.L2_ge
  rw [latPt_zero, sub_zero]
  unfold baseUnit
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
  simp only [Fin.sum_univ_two, prodChart]
  simp
  have a0 : |q.2 0| ≤ ‖q.2‖ := abs_coord_le_norm _ 0
  have a1 : |q.2 1| ≤ ‖q.2‖ := abs_coord_le_norm _ 1
  rw [abs_of_pos h2, abs_of_pos h3]
  have e0 : P.L2 * (|q.2 0| / P.L2) = |q.2 0| := by field_simp
  have e1 : P.L3 * (|q.2 1| / P.L3) = |q.2 1| := by field_simp
  rw [e0, e1]
  have b0 : |q.2 0| / (2 * P.L2) ≤ 3 / 64 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have b1 : |q.2 1| / (2 * P.L2) ≤ 3 / 64 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have c0 : 0 ≤ |q.2 0| / (2 * P.L2) := by positivity
  have c1 : 0 ≤ |q.2 1| / (2 * P.L2) := by positivity
  nlinarith [mul_le_mul b0 b0 c0 (by norm_num), mul_le_mul b1 b1 c1 (by norm_num)]

theorem hReg_own_eq (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (q : NX) (hq : ‖q.2‖ < 3 * P.LT / 8) :
    hReg P Fm Fm q = hbarReg P (prodChart (q.1 0) (q.1 1) (q.1 2) (q.2 0 / P.L2) (q.2 1 / P.L3) (q.2 2 / P.LT)) +
      (hreg P q.2 - 2 * Scales.ε P * Real.eulerMascheroniConstant) := by
  have hy := baseUnit_chart_lt P q hq
  have e : hF P Fm (chartF P Fm q.1 q.2) =
      hσ P (prodChart (q.1 0) (q.1 1) (q.1 2) (q.2 0 / P.L2) (q.2 1 / P.L3) (q.2 2 / P.LT)) := by
    simp [hF, chartF]
  unfold hReg
  rw [if_pos rfl, e, hσ_near P h23 _ hy, Xarr_chart0]
  unfold hreg hArr
  ring

theorem hReg_contDiffAt (P : Params) (h23 : P.L2 = P.L3) (Fm F' : Fam) (p : NX)
    (hp : ‖p.2‖ < 3 * P.LT / 8) : ContDiffAt ℝ ∞ (hReg P Fm F') p := by
  have hT := P.LT_pos
  by_cases hF' : F' = Fm
  · subst hF'
    have hopen : IsOpen {q : NX | ‖q.2‖ < 3 * P.LT / 8} :=
      isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
    have h1 : ContDiffAt ℝ ∞ (fun q : NX => (hbarReg P ∘ toE6.symm) (iotaC P q)) p :=
      ((hbarReg_contDiff P).contDiffAt).comp p ((contDiff_chartFE P Fam.F0).contDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun q : NX => hreg P q.2) p :=
      (contDiffAt_hreg P p.2 (by linarith)).comp p contDiff_snd.contDiffAt
    have h3 := h1.add (h2.sub (contDiffAt_const (c := 2 * Scales.ε P * Real.eulerMascheroniConstant)))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp] with q hq
    rw [hReg_own_eq P h23 F' q hq]
    simp [iotaC]
  · have hy : ∀ (a b c : ℤ) (hpl : Fam.F0.par a b c),
        0 < rPlane P.L2 P.L3 P.LT ⟨F', a, b, c, hpl⟩ (chartF P Fm p.1 p.2) := by
      intro a b c hpl
      refine lt_of_le_of_ne (rPlane_nonneg _ _ _ _ _) (fun h0 => ?_)
      refine tubes_disjointW P.LT_pos P.L2_ge P.L3_ge (p := ⟨F', a, b, c, hpl⟩)
        (q := ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩) (fun h => hF' (congrArg PlaneIdx.F h)) (chartF P Fm p.1 p.2) ?_ ?_
      · rw [← h0]; linarith
      · rw [npd_rPlane_chartF]; exact hp
    have h1 := BulkTorsion.hF_smooth_of_rPlane P h23 F' (chartF P Fm p.1 p.2) hy
    have h2 := h1.comp p ((contDiff_chartFE P Fm).contDiffAt)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    simp [hReg, hF', chartFE]

theorem sF_eq (P : Params) (Fm F : Fam) (p : NX) :
    cF P F (chartF P Fm p.1 p.2) - wA P Fm F p.2 =
      ∑ F' ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F, hReg P Fm F' p := by
  have hmem : Fm ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam) := by cases Fm <;> simp
  unfold cF hReg
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hF : F = Fm
  · subst hF
    simp [wA]
  · have : Fm ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F :=
      Finset.mem_erase.2 ⟨fun h => hF h.symm, hmem⟩
    rw [if_pos this]
    simp [wA, hF]

theorem sF_contDiffAt (P : Params) (h23 : P.L2 = P.L3) (Fm F : Fam) (p : NX) (hp : ‖p.2‖ < 3 * P.LT / 8) :
    ContDiffAt ℝ ∞ (fun q : NX => cF P F (chartF P Fm q.1 q.2) - wA P Fm F q.2) p := by
  have : (fun q : NX => cF P F (chartF P Fm q.1 q.2) - wA P Fm F q.2) =
      fun q => ∑ F' ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F, hReg P Fm F' q :=
    funext (sF_eq P Fm F)
  rw [this]
  exact ContDiffAt.sum fun F' _ => hReg_contDiffAt P h23 Fm F' p hp

theorem contDiff_lamCoef (P : Params) (i : Fin 3) : ContDiff ℝ ∞ (fun n : E3 => lamCoef P i n) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ (fun n : E3 => n k) := fun k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff
  fin_cases i
  · simp only [lamCoef]
    exact ContDiff.smul (contDiff_const (c := Params.LT P))
      ((contDiff_const (c := (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ))).sub
        ((hc 1).smul (contDiff_const (c := (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)))))
  · simp only [lamCoef]
    exact contDiff_const
  · simp only [lamCoef]
    exact contDiff_const

theorem contDiff_lamNX (P : Params) (i : Fin 3) : ContDiff ℝ ∞ (fun p : NX => lamNX P i p) := by
  unfold lamNX
  refine contDiff_ofSub1.comp ?_
  exact ContDiff.clm_comp ((contDiff_lamCoef P i).comp contDiff_fst) (contDiff_const (c := ContinuousLinearMap.fst ℝ E3 E3))

theorem contDiff_thetaLinNX (P : Params) : ContDiff ℝ ∞ (thetaLinNX P) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ (fun p : NX => p.2 k) := fun k =>
    ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff).comp contDiff_snd
  unfold thetaLinNX
  have a2 : ContDiff ℝ ∞ (fun p : NX => (-5 : ℝ) * p.2 2) := contDiff_const.mul (hc 2)
  have a0 : ContDiff ℝ ∞ (fun p : NX => (3 : ℝ) * p.2 0) := contDiff_const.mul (hc 0)
  have a1 : ContDiff ℝ ∞ (fun p : NX => (3 : ℝ) * p.2 1) := contDiff_const.mul (hc 1)
  exact ContDiff.smul (contDiff_const (c := Scales.mt P))
    ((((a2.smul (contDiff_lamNX P 0)).add (a0.smul (contDiff_lamNX P 1))).sub (a1.smul (contDiff_lamNX P 2))))

theorem phiExt_smooth_X4 (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ))
    (hAh : ContDiffOn ℝ ∞ Ah {p : NX | ‖p.2‖ < 3 * P.LT / 8}) :
    ContDiffOn ℝ ∞ (phiExtNX P Fm Ah) {p : NX | ‖p.2‖ < 3 * P.LT / 8} := by
  have hopen : IsOpen {p : NX | ‖p.2‖ < 3 * P.LT / 8} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hp' : ‖p.2‖ < 3 * P.LT / 8 := hp
  have hA : ContDiffAt ℝ ∞ Ah p := hAh.contDiffAt (hopen.mem_nhds hp)
  have hJ : ContDiff ℝ ∞ (nxPullB P Fm (baseJ0 P)) := contDiff_nxPullB P Fm _ (contDiff_baseJ0 P)
  have hV : ∀ a b c : Fin 6, ContDiff ℝ ∞ (nxPullB P Fm (baseE3 P a b c)) := fun a b c =>
    contDiff_nxPullB P Fm _ (contDiff_baseE3 P a b c)
  have hs : ∀ F : Fam, ContDiffAt ℝ ∞ (fun q : NX => cF P F (chartF P Fm q.1 q.2) - wA P Fm F q.2) p :=
    fun F => sF_contDiffAt P h23 Fm F p hp'
  have h1 : ContDiffAt ℝ ∞ (fun q : NX => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q) -
      thetaLinNX P q) p :=
    (contDiff_ofSub1.contDiffAt.comp p hA).sub (contDiff_thetaLinNX P).contDiffAt
  unfold phiExtNX
  exact (contDiffAt_wedgeG h1 hJ.contDiffAt).add
    ((((hs Fam.F0).smul (hV 0 1 2).contDiffAt).add ((hs Fam.F3).smul (hV 0 3 4).contDiffAt)).add
      ((hs Fam.F1).smul (hV 2 3 5).contDiffAt) |>.add ((hs Fam.F2).smul (hV 1 4 5).contDiffAt))

end ExtX4
end Approx
end EinsteinSmallDiameter
