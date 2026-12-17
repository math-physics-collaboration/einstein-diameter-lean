import EinsteinSmallDiameter.Construction.NearPlaneDoubled1
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux7
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

open scoped ContDiff Manifold
open Topology
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

/-!
# `lift` is a local diffeomorphism on the punctured tube (helper of `nu_localDiffeo`)

`npd7_lift_localDiffeo`: a `PreChart` map `lift F` is a local diffeomorphism `ℝ³ × ℂ² ⊃ tubeDom → D.P` at every point of
the tube (inverse function theorem `TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv`; the differential is injective because
`d(proj ∘ lift)` is the injective `d npd6C ∘ d(id × g_s Xt)` and `θ(d lift (0, v)) = g_s θ_model(v)` kills the remaining
kernel `ℝ·iz`, `npd7_ker`).
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert

variable {P : Params} {F' : Form2}

theorem npd7_isOpen_tubeDom (P : Params) : IsOpen (tubeDom P) := by
  have hc : Continuous (fun q : E3 × C2 => sqNorm q.2) := by
    unfold sqNorm
    fun_prop
  have h1 : IsOpen {q : E3 × C2 | 0 < sqNorm q.2} := isOpen_lt continuous_const hc
  have h2 : IsOpen {q : E3 × C2 | P.gs * sqNorm q.2 < P.r1} :=
    isOpen_lt (continuous_const.mul hc) continuous_const
  exact h1.inter h2

/-- the base map `(n, z) ↦ (n, g_s Xt z)` -/
noncomputable def npd7B (P : Params) (q : E3 × C2) : E3 × E3 := (q.1, P.gs • Xt q.2)

theorem npd7_hasFDerivAt_B (P : Params) (q : E3 × C2) :
    HasFDerivAt (npd7B P) ((ContinuousLinearMap.fst ℝ E3 C2).prod
      (P.gs • (fderiv ℝ Xt q.2).comp (ContinuousLinearMap.snd ℝ E3 C2))) q := by
  unfold npd7B
  refine HasFDerivAt.prodMk (ContinuousLinearMap.fst ℝ E3 C2).hasFDerivAt ?_
  have h1 : HasFDerivAt (fun q : E3 × C2 => Xt q.2) ((fderiv ℝ Xt q.2).comp (ContinuousLinearMap.snd ℝ E3 C2)) q :=
    (npd_Xt_diff q.2).hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ E3 C2).hasFDerivAt
  exact h1.const_smul P.gs

/-- `π̃ ∘` as a map to `ℝ⁶`: `x ↦ toE6 (proj x)` -/
noncomputable def npd7Pi6 {D : BulkDatum P F'} (x : D.P) : E6 := toE6 ((D.proj x : HcircOpens) : H)

theorem npd7_contMDiff_Pi6 (D : BulkDatum P F') :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E6) ∞ (npd7Pi6 (D := D)) := by
  have h1 : ContMDiff 𝓘(ℝ, E6) 𝓘(ℝ, E6) ∞ (fun y : HcircOpens => toE6 ((y : HcircOpens) : H)) :=
    contMDiff_toE6.comp contMDiff_subtypeVal
  exact h1.comp D.proj_smooth

theorem npd7_lift_localDiffeo (D : BulkDatum P F') (C : PreChart P D) (Fm : Fam) (w : E3 × C2)
    (hw : w ∈ tubeDom P) : IsLocalDiffeomorphAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (C.lift Fm) w := by
  have hdim : Module.finrank ℝ (E3 × C2) = Module.finrank ℝ E7 := by
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × (ℂ × ℂ)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 7))
    rw [Module.finrank_prod, Module.finrank_prod]
    simp
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (C.lift_smooth Fm) (npd7_isOpen_tubeDom P) hw
    (BoundarylessManifold.isInteriorPoint) (by simp) ?_ hdim
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv' : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (C.lift Fm) w v = 0 := hv
  have hopen := npd7_isOpen_tubeDom P
  have hlift : ContMDiffAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (C.lift Fm) w :=
    (C.lift_smooth Fm).contMDiffAt (hopen.mem_nhds hw)
  have hpi := (npd7_contMDiff_Pi6 D) (C.lift Fm w)
  -- the composite is the chart composed with the base map
  have hev : (npd7Pi6 (D := D) ∘ C.lift Fm) =ᶠ[nhds w] (npd6C P Fm ∘ npd7B P) := by
    filter_upwards [hopen.mem_nhds hw] with q hq
    simp only [Function.comp, npd7Pi6, npd6C, npd7B]
    rw [C.lift_proj Fm q hq]
  have h1 := mfderiv_comp_of_eq (x := w) (hpi.mdifferentiableAt (by simp)) (hlift.mdifferentiableAt (by simp)) rfl
  rw [hev.mfderiv_eq] at h1
  have h2 := congrArg (fun L => L v) h1
  simp only [ContinuousLinearMap.comp_apply] at h2
  rw [hv', map_zero] at h2
  have hC : DifferentiableAt ℝ (npd6C P Fm) (npd7B P w) := ((npd6_contDiff_chartE6 P Fm).differentiable (by simp)) _
  have hB := npd7_hasFDerivAt_B P w
  have h3 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (npd6C P Fm ∘ npd7B P) w =
      (fderiv ℝ (npd6C P Fm) (npd7B P w)).comp ((ContinuousLinearMap.fst ℝ E3 C2).prod
        (P.gs • (fderiv ℝ Xt w.2).comp (ContinuousLinearMap.snd ℝ E3 C2))) := by
    rw [mfderiv_eq_fderiv, fderiv_comp w hC hB.differentiableAt, hB.fderiv]
    rfl
  rw [h3] at h2
  simp only [ContinuousLinearMap.comp_apply] at h2
  have h4 := npd7_dC_inj P Fm _ _ h2
  have h5 : v.1 = 0 := congrArg Prod.fst h4
  have h6 : P.gs • fderiv ℝ Xt w.2 v.2 = 0 := congrArg Prod.snd h4
  have hgs := P.gs_pos
  have h7 : fderiv ℝ Xt w.2 v.2 = 0 := by
    rcases smul_eq_zero.1 h6 with h | h
    · exact absurd h hgs.ne'
    · exact h
  have h8 := C.lift_theta Fm w hw v
  rw [hv'] at h8
  have h9 : theta w.2 v.2 = 0 := by
    have hz : (D.θ.val (C.lift Fm w)) ![(0 : TangentSpace 𝓘(ℝ, E7) (C.lift Fm w))] = 0 := by
      have : (![(0 : TangentSpace 𝓘(ℝ, E7) (C.lift Fm w))] : Fin 1 → TangentSpace 𝓘(ℝ, E7) (C.lift Fm w)) = 0 := by
        funext i; fin_cases i; rfl
      rw [this]; exact ContinuousAlternatingMap.map_zero _
    rw [hz, h5, h7] at h8
    simp only [smul_zero, Prod.mk_zero_zero, map_zero, add_zero] at h8
    rcases mul_eq_zero.1 h8.symm with h | h
    · exact absurd h hgs.ne'
    · exact h
  have hzz : 0 < sqNorm w.2 := hw.1
  have h10 := npd7_ker w.2 v.2 hzz h7 h9
  exact Prod.ext h5 h10

end EinsteinSmallDiameter.Construction.PrequantumCert
