import EinsteinSmallDiameter.Approx.ExtGammaDefsU
import EinsteinSmallDiameter.Approx.ExtGammaDefs
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux2
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux2
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux3
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux4
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux1
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux2
import EinsteinSmallDiameter.Construction.NearPlaneHard1Aux2

/-!
# X3: smoothness of `Γ_W` (lemma `endGammaW_smooth`)

The Taub--NUT forms `θ`, `dx_j`, `W_j^TN`, `ξ_j^♭`, `ι_{ξ_a}W_b`, `β_j`, `β_Ψ`, `φ_prod^TN`, `γ_A` are smooth on `{|z|² > 2}`
(`X3c.cd_*`: coefficients written with fixed linear maps, `sndFormL`, `curryLeftFlipL`, `ContDiffOn.pairedWedge`); with
`endRadialK_contDiffOn_X3` and the cut-off this gives `X3c.endGammaW_smooth'_X3` (needs `32 g_s < r_c`: otherwise `V = 0`
inside the support of the cut-off and the Lean junk value `V⁻¹ = 0` breaks smoothness).
-/

open scoped ContDiff Manifold ENNReal ComplexConjugate
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil AHEndModel Models
open EndDefs
open Construction.PrequantumCert

namespace X3c

/-- the open set `{|z|² > 2}` (where `V ≠ 0`) -/
def Om : Set C2 := {z | 2 < sqNorm z}

theorem isOpen_Om : IsOpen Om := isOpen_lt continuous_const AHEndAux.sqNorm_cont

theorem Om_pos {z : C2} (hz : z ∈ Om) : 0 < sqNorm z := by
  have : 2 < sqNorm z := hz
  linarith

theorem Om_ne {z : C2} (hz : z ∈ Om) : sqNorm z ≠ 0 := ne_of_gt (Om_pos hz)

theorem cd_re1 : ContDiff ℝ ∞ (fun z : C2 => z.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
theorem cd_im1 : ContDiff ℝ ∞ (fun z : C2 => z.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
theorem cd_re2 : ContDiff ℝ ∞ (fun z : C2 => z.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
theorem cd_im2 : ContDiff ℝ ∞ (fun z : C2 => z.2.im) := Complex.imCLM.contDiff.comp contDiff_snd

theorem cd_xh (k : Fin 3) : ContDiff ℝ ∞ (fun z : C2 => xh z k) := by
  unfold xh
  have := cd_re1; have := cd_im1; have := cd_re2; have := cd_im2
  fin_cases k <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> fun_prop

theorem cd_dx (k : Fin 3) : ContDiff ℝ ∞ (dx k) := by
  unfold AHEndModel.dx
  exact (cd_xh k).fderiv_right (m := ∞) le_rfl

/-- `sndForm` as a continuous linear map -/
noncomputable def sndFormL : (C2 →L[ℝ] ℝ) →L[ℝ] EndForm 1 :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv :
    (W →L[ℝ] ℝ) →L[ℝ] EndForm 1).comp ((ContinuousLinearMap.compL ℝ W C2 ℝ).flip (ContinuousLinearMap.snd ℝ E3 C2))

theorem sndFormL_apply (f : C2 →L[ℝ] ℝ) : sndFormL f = sndForm f := rfl

theorem cd_sndForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → (C2 →L[ℝ] ℝ)} {s : Set X}
    (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (fun x => sndForm (f x)) s :=
  sndFormL.contDiff.comp_contDiffOn hf

theorem thetaCLM_eq (z : C2) : thetaCLM z = (4 / sqNorm z) • (z.1.re • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) -
    z.1.im • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
    z.2.re • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) -
    z.2.im • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp [thetaCLM, Complex.mul_im]
  ring

theorem cd_thetaCLM : ContDiffOn ℝ ∞ thetaCLM Om := by
  have h : ContDiffOn ℝ ∞ (fun z : C2 => (4 / sqNorm z) • (z.1.re • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) -
    z.1.im • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
    z.2.re • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) -
    z.2.im • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))) Om := by
    have h1 : ContDiffOn ℝ ∞ (fun z : C2 => (4 / sqNorm z)) Om :=
      contDiffOn_const.div AHEndAux.sqNorm_contDiff.contDiffOn (fun z hz => Om_ne hz)
    have h2 : ContDiff ℝ ∞ (fun z : C2 => (z.1.re • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) -
    z.1.im • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
    z.2.re • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) -
    z.2.im • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))) := by
      have := cd_re1; have := cd_im1; have := cd_re2; have := cd_im2
      fun_prop
    exact h1.smul h2.contDiffOn
  refine h.congr fun z _ => thetaCLM_eq z

theorem cd_w2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → EndForm 1} {s : Set X}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) : ContDiffOn ℝ ∞ (fun x => w2 (f x) (g x)) s :=
  by
  unfold w2
  simpa only [ContinuousAlternatingMap.wedge_def] using contDiffOn_const.pairedWedge hf hg

theorem cd_V : ContDiffOn ℝ ∞ endV Om := by
  have : ContDiffOn ℝ ∞ (fun z : C2 => 1 - 2 / sqNorm z) Om :=
    contDiffOn_const.sub (contDiffOn_const.div AHEndAux.sqNorm_contDiff.contDiffOn (fun z hz => Om_ne hz))
  exact this.congr fun z _ => rfl

theorem cd_endTheta : ContDiffOn ℝ ∞ (fun z : C2 => endTheta z) Om := cd_sndForm cd_thetaCLM

theorem cd_sndDx (k : Fin 3) : ContDiffOn ℝ ∞ (fun z : C2 => sndForm (dx k z)) Om :=
  cd_sndForm (cd_dx k).contDiffOn

theorem cd_WTN (j : Fin 3) : ContDiffOn ℝ ∞ (fun z : C2 => endWTN j z) Om := by
  unfold endWTN
  refine (cd_w2 cd_endTheta (cd_sndDx j)).sub ?_
  exact cd_V.smul (cd_w2 (cd_sndDx (j + 1)) (cd_sndDx (j + 2)))

theorem cd_Xz (j : Fin 3) : ContDiff ℝ ∞ (fun z : C2 => CoreCorrectionAux.Xz j z) := by
  fin_cases j <;> simp only [CoreCorrectionAux.Xz] <;> fun_prop

theorem cd_endXi (j : Fin 3) : ContDiff ℝ ∞ (fun z : C2 => endXi j z) :=
  contDiff_const.prodMk (cd_Xz j)

theorem cd_V_ne {z : C2} (hz : z ∈ Om) : endV z ≠ 0 := by
  have h2 : 2 < sqNorm z := hz
  rw [endV_eq]
  have : 2 / sqNorm z < 1 := by rw [div_lt_one (by linarith)]; exact h2
  linarith

theorem cd_XiFlat (j : Fin 3) : ContDiffOn ℝ ∞ (fun z : C2 => endXiFlat j z) Om := by
  unfold endXiFlat
  refine cd_sndForm ?_
  have hs : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun z : C2 => dx i z (CoreCorrectionAux.Xz j z)) Om := fun i =>
    ((cd_dx i).clm_apply (cd_Xz j)).contDiffOn
  have hth : ContDiffOn ℝ ∞ (fun z : C2 => theta z (CoreCorrectionAux.Xz j z)) Om := by
    refine (cd_thetaCLM.clm_apply (cd_Xz j).contDiffOn).congr fun z _ => ?_
    exact (thetaCLM_apply z _).symm
  refine (cd_V.smul (ContDiffOn.sum fun i _ => (hs i).smul (cd_dx i).contDiffOn)).add ?_
  exact ((cd_V.inv fun z hz => cd_V_ne hz).mul hth).smul cd_thetaCLM

theorem cd_IW (a b : Fin 3) : ContDiffOn ℝ ∞ (fun z : C2 => endIW a b z) Om := by
  have h := ((ContinuousAlternatingMap.curryLeftFlipL (𝕜 := ℝ) (E := W) (F := ℝ) (n := 1)).contDiff.comp
    (cd_endXi a)).contDiffOn.clm_apply (cd_WTN b)
  exact h.congr fun z _ => rfl

theorem cd_beta (j : Fin 3) : ContDiffOn ℝ ∞ (fun z : C2 => endBeta j z) Om := by
  unfold endBeta
  refine ContDiffOn.smul (contDiffOn_const (c := (1 / 3 : ℝ))) ?_
  refine ((cd_w2 (cd_XiFlat j) (cd_IW (j + 2) (j + 1))).add (cd_w2 (cd_XiFlat (j + 1)) (cd_IW (j + 2) j))).sub ?_
  exact cd_w2 (cd_XiFlat (j + 2)) ((cd_IW j (j + 1)).add (cd_IW (j + 1) j))

theorem cd_betaPsi : ContDiffOn ℝ ∞ (fun z : C2 => endBetaPsi z) Om := by
  unfold endBetaPsi
  exact ContDiffOn.smul (contDiffOn_const (c := (-4 : ℝ))) ((ContDiffOn.smul (contDiffOn_const (c := (2 : ℝ))) (cd_beta 0)).add (cd_beta 1))

theorem cd_wedge {k l : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → EndForm k} {g : X → EndForm l}
    {s : Set X} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => ContinuousAlternatingMap.wedge (k := k) (l := l) (f x) (g x)) s := by
  simpa only [ContinuousAlternatingMap.wedge_def] using contDiffOn_const.pairedWedge hf hg

theorem cd_coord (i : Fin 3) : ContDiff ℝ ∞ (fun n : E3 => n i) := (contDiff_piLp 2).1 contDiff_id i

theorem cd_lamEnd (P : Params) (i : Fin 3) : ContDiff ℝ ∞ (fun w : W => lamEnd P i w.1) := by
  have h1 : ContDiff ℝ ∞ (fun w : W => w.1 1) := (cd_coord 1).comp contDiff_fst
  fin_cases i
  · simp only [lamEnd]
    exact (contDiff_const (c := P.LT)).smul ((contDiff_const (c := dnW 0)).sub (h1.smul (contDiff_const (c := dnW 2))))
  · simp only [lamEnd]; exact contDiff_const
  · simp only [lamEnd]; exact contDiff_const

theorem cd_endX (P : Params) (i : Fin 3) : ContDiff ℝ ∞ (fun w : W => endX P w.2 i) := by
  have : ContDiff ℝ ∞ (fun w : W => P.gs • Xt w.2) := (nph2_contDiff_Xt.comp contDiff_snd).const_smul P.gs
  exact (cd_coord i).comp this

theorem cd_endZ (P : Params) : ContDiff ℝ ∞ (fun w : W => endZ P w.1 w.2) := by
  have h1 : ContDiff ℝ ∞ (fun w : W => w.1 1) := (cd_coord 1).comp contDiff_fst
  have e0 := cd_endX P 0
  have e1 := cd_endX P 1
  have e2 := cd_endX P 2
  unfold endZ
  refine ContDiff.prodMk ?_ contDiff_const
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    fun_prop

/-- region of `W`: `|z|² > 2` -/
def OmW : Set W := {w | w.2 ∈ Om}

theorem cd_snd_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : C2 → X} (hf : ContDiffOn ℝ ∞ f Om) :
    ContDiffOn ℝ ∞ (fun w : W => f w.2) OmW :=
  hf.comp contDiff_snd.contDiffOn (fun w hw => hw)

theorem cd_PhiTN (P : Params) : ContDiffOn ℝ ∞ (fun w : W => endPhiTN P w.1 w.2) OmW := by
  have hl := fun i => (cd_lamEnd P i).contDiffOn (s := OmW)
  have hW := fun i => cd_snd_comp (cd_WTN i)
  have h1 : ContDiffOn ℝ ∞ (fun w : W => w3 (lamEnd P 0 w.1) (lamEnd P 1 w.1) (lamEnd P 2 w.1)) OmW := by
    unfold w3
    exact cd_wedge (hl 0) (cd_wedge (hl 1) (hl 2))
  have h2 : ContDiffOn ℝ ∞ (fun w : W => ∑ i : Fin 3, ContinuousAlternatingMap.wedge (k := 1) (l := 2) (lamEnd P i w.1)
      ((P.gs ^ 2) • endWTN i w.2)) OmW :=
    ContDiffOn.sum fun i _ => cd_wedge (hl i) ((contDiffOn_const (c := P.gs ^ 2)).smul (hW i))
  exact (h1.add h2).congr fun w _ => rfl

theorem cd_GammaA (P : Params) : ContDiffOn ℝ ∞ (fun w : W => endGammaA P w.1 w.2) OmW := by
  have h := ((ContinuousAlternatingMap.curryLeftFlipL (𝕜 := ℝ) (E := W) (F := ℝ) (n := 2)).contDiff.comp
    (cd_endZ P)).contDiffOn.clm_apply (cd_PhiTN P)
  exact ((contDiffOn_const (c := Scales.mt P)).smul h).congr fun w _ => rfl

theorem cd_core (P : Params) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (ρ : ℝ) (hφ : ContDiffOn ℝ ∞ φe {p : NX | ‖p.2‖ < ρ}) :
    ContDiffOn ℝ ∞ (endGammaCore P φe) (OmW ∩ {w : W | endXmap P w ∈ {p : NX | ‖p.2‖ < ρ}}) := by
  have hK := basicPull_contDiffOn_X3 P (endRadialK φe) ρ (endRadialK_contDiffOn_X3 φe ρ hφ)
  unfold endGammaCore
  refine (((cd_GammaA P).mono Set.inter_subset_left).add ?_).add (hK.mono Set.inter_subset_right)
  exact (contDiffOn_const (c := Scales.mt P * P.gs ^ 4)).smul ((cd_snd_comp cd_betaPsi).mono Set.inter_subset_left)

theorem cd_cut (P : Params) : ContDiff ℝ ∞ (fun w : W => endCut P w.2) := by
  unfold endCut
  refine Real.smoothTransition.contDiff.comp ?_
  exact ((contDiff_const.mul (AHEndAux.sqNorm_contDiff.comp contDiff_snd)).div_const _).sub contDiff_const

theorem smul_aux {k : ℕ} (c : W → ℝ) (g : W → EndForm k) (w : W) (hc : ContDiffAt ℝ ∞ c w) (hg : ContDiffAt ℝ ∞ g w) :
    ContDiffAt ℝ ∞ (fun w => c w • g w) w := hc.smul hg

theorem isOpen_OmW : IsOpen OmW := isOpen_Om.preimage continuous_snd

/-- **Smoothness of `Γ_W`** on `{g_s|z|² < 3r₁/2}`; needs `32 g_s < r_c` (so that the support of the cut-off avoids `V = 0`,
i.e. `|z|² = 2`), which holds in the family since `16g_sR₁ < r_c`, `R₁ > 2`. -/
theorem endGammaW_smooth'_X3 (P : Params) (hr1 : P.r1 = P.LT / 4) (hfar : 32 * P.gs < Scales.rc P)
    (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (hφ : ContDiffOn ℝ ∞ φe {p : NX | ‖p.2‖ < 3 * P.LT / 8}) :
    ContDiffOn ℝ ∞ (endGammaW P φe) (x3R P) := by
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  have hopen3 : IsOpen (x3R P) := isOpen_lt (continuous_const.mul (AHEndAux.sqNorm_cont.comp continuous_snd)) continuous_const
  have hg := P.gs_pos
  by_cases h0 : P.gs * sqNorm w.2 < Scales.rc P / 8
  · have hop : IsOpen {w : W | P.gs * sqNorm w.2 < Scales.rc P / 8} :=
      isOpen_lt (continuous_const.mul (AHEndAux.sqNorm_cont.comp continuous_snd)) continuous_const
    refine (contDiffAt_const (c := (0 : EndForm 2))).congr_of_eventuallyEq ?_
    filter_upwards [hop.mem_nhds h0] with w' hw'
    exact endGammaW_zero_X3 P φe w' (le_of_lt hw')
  · have hOm : w ∈ OmW := by
      show 2 < sqNorm w.2
      by_contra hh
      have : sqNorm w.2 ≤ 2 := not_lt.1 hh
      nlinarith [not_lt.1 h0]
    have hρ : IsOpen {w : W | endXmap P w ∈ {p : NX | ‖p.2‖ < 3 * P.LT / 8}} :=
      isOpen_lt (continuous_norm.comp (continuous_snd.comp (contDiff_endXmap_X1 P).continuous)) continuous_const
    have hS : IsOpen (OmW ∩ {w : W | endXmap P w ∈ {p : NX | ‖p.2‖ < 3 * P.LT / 8}}) := isOpen_OmW.inter hρ
    have hmem : w ∈ OmW ∩ {w : W | endXmap P w ∈ {p : NX | ‖p.2‖ < 3 * P.LT / 8}} :=
      ⟨hOm, X3b.endXmap_mem P hr1 w hw⟩
    have hc := (cd_core P φe (3 * P.LT / 8) hφ).contDiffAt (hS.mem_nhds hmem)
    have e : endGammaW P φe = fun w : W => endCut P w.2 • endGammaCore P φe w := rfl
    rw [e]
    exact smul_aux (fun w : W => endCut P w.2) (endGammaCore P φe) w (cd_cut P).contDiffAt hc

end X3c
end Approx
end EinsteinSmallDiameter
