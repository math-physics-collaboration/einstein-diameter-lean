import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxNat
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxLapCoord
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxSmooth

open scoped ContDiff ComplexConjugate Matrix Manifold
open Bundle TopologicalSpace

/-!
# `lap_endMap_eq_coordLap` (helper file for `barrier_of_end`)

`lap_endMap_eq_coordLap_aux`: `Δ_Y r^{-β} (endMap z) = coordLap (pullMetric endMap) (t^{-β}) z`, from `lap_endS` (naturality of
the Laplacian along the local isometry `endS`) and `lap_opens_coord` (coordinate formula on an open subset of `ℂ²`).
-/

noncomputable section
namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

variable (AH : AtiyahHitchinData)

/-- The differential of `endS` is that of `endMap`. -/
theorem mfderiv_endS_apply (x : endOpen AH) (v : TangentSpace 𝓘(ℝ, C2) x) :
    mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) (endS AH) x v = mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap x.1 (v : C2) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap x.1 :=
    (AH.endMap_smooth.mdifferentiableOn (by simp)) x.1 x.2 |>.mdifferentiableAt
      ((endOpen AH).isOpen.mem_nhds x.2)
  have hd2 : MDifferentiableAt 𝓘(ℝ, C2) 𝓘(ℝ, C2) (Subtype.val : endOpen AH → C2) x :=
    (contMDiff_subtypeVal (I := 𝓘(ℝ, C2)) (n := ∞) (U := endOpen AH)).mdifferentiableAt (by simp)
  have : mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) (endS AH) x =
      (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap x.1).comp
        (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, C2) (Subtype.val : endOpen AH → C2) x) :=
    mfderiv_comp x hd1 hd2
  refine (congrArg (fun L => L v) this).trans ?_
  show (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap x.1) ((mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, C2) (Subtype.val : endOpen AH → C2) x) v) = _
  rw [TauCeti.Manifold.mfderiv_subtype_val]
  rfl


/-- `sqNorm` is smooth. -/
theorem sqNorm_contDiff : ContDiff ℝ ∞ sqNorm := by
  unfold sqNorm
  simp only [Complex.normSq_apply]
  have h1 : ContDiff ℝ ∞ (fun z : C2 => z.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun z : C2 => z.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ (fun z : C2 => z.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ (fun z : C2 => z.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  exact ((h1.mul h1).add (h2.mul h2)).add ((h3.mul h3).add (h4.mul h4))

/-- `t^{-β}` is smooth where `t > 0`. -/
theorem rpow_sqNorm_contDiffAt (β : ℝ) (z : C2) (hz : 0 < sqNorm z) :
    ContDiffAt ℝ ∞ (fun w => sqNorm w ^ (-β)) z :=
  (sqNorm_contDiff.contDiffAt).rpow_const_of_ne hz.ne'

/-- `r^{-β}` is smooth at `endMap z`. -/
theorem r_rpow_contMDiffAt (β : ℝ) (z : C2) (hz : AH.R₁ < sqNorm z) :
    ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ (fun y => AH.r y ^ (-β)) (AH.endMap z) := by
  have hloc := AH.endMap_localDiffeo ⟨z, hz⟩
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  have hpos : 0 < sqNorm z := by linarith [AH.two_lt_R₁]
  refine (hloc.contMDiffAt_comp_iff (m := ∞) le_rfl (g := fun y => AH.r y ^ (-β))).1 ?_
  have h := (rpow_sqNorm_contDiffAt β z hpos).contMDiffAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hz] with w hw
  simp only [Function.comp_apply]
  rw [AH.r_endMap w hw]


open TauCeti in
/-- B1. -/
theorem lap_endMap_eq_coordLap_aux (β : ℝ) (z : C2) (hz : AH.R₁ < sqNorm z) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E4) (fun y => AH.r y ^ (-β)) (AH.endMap z) =
      coordLap (pullMetric AH.endMap) (fun w => sqNorm w ^ (-β)) z := by
  let x : endOpen AH := ⟨z, hz⟩
  have hpos : 0 < sqNorm z := by linarith [AH.two_lt_R₁]
  have hu : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) 2 (fun y => AH.r y ^ (-β)) (endS AH x) :=
    (r_rpow_contMDiffAt AH β z hz).of_le (by simp)
  have h1 := lap_endS AH (fun y => AH.r y ^ (-β)) x hu
  letI : RiemannianBundle (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
    ⟨(endMetric AH).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, C2) 1 C2 (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
    (Bundle.instIsContMDiffRiemannianBundle (endMetric AH)).of_le (by simp)
  have hP : ∀ (q : endOpen AH) (a b : Fin 4), @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ (basis a) (basis b) =
      pullMetric AH.endMap q.val a b := by
    intro q a b
    show (endMetric AH).inner q (basis a) (basis b) = _
    unfold endMetric
    refine (ContMDiffRiemannianMetric.pullback_ofIsContMDiffRiemannianBundle_inner _ _ _ q _ _).trans ?_
    exact congrArg₂ (fun u v => @inner ℝ (TangentSpace 𝓘(ℝ, E4) (AH.endMap q.1)) _ u v)
      (mfderiv_endS_apply AH q (basis a)) (mfderiv_endS_apply AH q (basis b))
  have hPd : ∀ a b, DifferentiableAt ℝ (fun w => pullMetric AH.endMap w a b) x.val := by
    intro a b
    have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
    exact (((pullMetric_smooth_aux AH a b).contDiffAt (hopen.mem_nhds hz))).differentiableAt (by simp)
  have hf : ContDiffAt ℝ 2 (fun w => sqNorm w ^ (-β)) x.val :=
    (rpow_sqNorm_contDiffAt β z hpos).of_le (by simp)
  have h2 := lap_opens_coord (U := endOpen AH) (pullMetric AH.endMap) hP x hPd hf
  have hfun : ((fun y => AH.r y ^ (-β)) ∘ endS AH) = fun y : endOpen AH => sqNorm y.val ^ (-β) := by
    funext y
    simp only [Function.comp_apply, endS]
    rw [AH.r_endMap y.1 y.2]
  rw [hfun] at h1
  exact h1.symm.trans h2

end EinsteinSmallDiameter.Construction.AHEndAux
