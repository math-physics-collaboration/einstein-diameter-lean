import EinsteinSmallDiameter.Construction.NearPlaneHard1Aux2
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux3

/-!
# Generalised lift construction, part 1 (stages H1 and H2 of the half-bundle plan)

Copy-and-generalise of `NearPlaneHard1Aux2` (`nph2_cochain_gen`, `nph2_omega_curl`, `nph2_local_cochain`) in the namespace `NPH4`:
* H1: the datum is any `GDat P F' G act w = EqPrequantumDatum 𝓘(ℝ,E6) HcircOpens F' G act w P.gs 𝓘(ℝ,E7)`: the bulk datum `D`
  (`G = Pihat`) and the half bundle `D₂` of a `DoubledBulk` (`G = Pi`) are both instances. The old `BulkDatum` versions are untouched.
* H2: a scale `κ`: the prescribed connection form is `ω_κ = κ g_s θ_model + A(n, g_s Xt z)∘(id, g_s dXt)`; the curvature
  hypothesis on `A` is `dA = formAt F' (chartF ..) + 2 κ g_s Ω`. For `κ = 1`: the old statements. For `κ = 1/2`, `A₂ = A/2`: the half bundle.
-/

open scoped ContDiff Manifold
open Topology ComplexConjugate
namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

namespace NPH4

/-- Any equivariant prequantum datum over `H°` with fibre length `2π g_s`. -/
abbrev GDat (P : Params) (F' : Form2) (G : Type) [Group G] (act : G →* Equiv.Perm HcircOpens) (w : G →* ℤˣ) :=
  EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens F' G act w P.gs 𝓘(ℝ, E7)

/-- Forget the group action of any datum (generalisation of `npdForget`). -/
noncomputable def npdForgetG {P : Params} {F' : Form2} {G : Type} [Group G] {act : G →* Equiv.Perm HcircOpens}
    {w : G →* ℤˣ} (D : GDat P F' G act w) :
    EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens F' Unit 1 1 P.gs 𝓘(ℝ, E7) where
  P := D.P
  topologicalSpace := D.topologicalSpace
  chartedSpace := D.chartedSpace
  isManifold := D.isManifold
  t2Space := D.t2Space
  secondCountable := D.secondCountable
  proj := D.proj
  proj_smooth := D.proj_smooth
  proj_surjective := D.proj_surjective
  rot := D.rot
  rot_smooth_joint := D.rot_smooth_joint
  rot_smooth := D.rot_smooth
  rot_zero := D.rot_zero
  rot_add := D.rot_add
  rot_two_pi := D.rot_two_pi
  rot_free := D.rot_free
  proj_rot := D.proj_rot
  fibre_orbit := D.fibre_orbit
  local_section := D.local_section
  θ := D.θ
  θ_generator := D.θ_generator
  θ_rot := D.θ_rot
  dθ := D.dθ
  lift := fun _ p => p
  lift_smooth := fun _ => contMDiff_id
  lift_one := fun _ => rfl
  lift_mul := fun _ _ _ => rfl
  proj_lift := fun _ _ => rfl
  lift_rot := fun _ t p => by simp
  lift_θ := fun _ => by
    apply Subtype.ext
    rw [TauCeti.SmoothForm.coe_mpullback]
    exact (TauCeti.mpullback_id (F := ℝ) (I := 𝓘(ℝ, E7)) D.θ.val).trans (by simp)

/-- the prescribed connection form with scale `κ`: `ω_κ = κ g_s θ_model + A(n, g_s Xt z)∘(id, g_s dXt)` on `ℝ³ × ℂ²`. -/
noncomputable def nphOmegaK (P : Params) (κ : ℝ) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (q v : E3 × C2) : ℝ :=
  κ * P.gs * theta q.2 v.2 + A (q.1, P.gs • Xt q.2) (v.1, P.gs • fderiv ℝ Xt q.2 v.2)

variable {G : Type} [Group G] {act : G →* Equiv.Perm HcircOpens} {w : G →* ℤˣ} {κ : ℝ}


section Bridge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Classical in
/-- **The closed cochain, flat version.** For a smooth map `Φ : U ⊂ E → H°` (read in the coordinates `toE6`) there are,
on a small ball, a lift `a = s ∘ Φ` of `Φ` to `D` (a local section of `D` composed with `Φ`) and the flat covector field
`γ(v) = θ̃(a_* v)` with `dγ = Φ^*F'` (as `fderiv γ u v - fderiv γ v u`). -/
theorem nph2_cochain_gen {P : Params} {F' : Form2} (D : GDat P F' G act w) {U : Set E} (hU : IsOpen U)
    (Φ : E → H) (hΦ : ∀ q ∈ U, Φ q ∈ Hcirc) (hs : ContDiffOn ℝ ∞ (fun q => toE6 (Φ q)) U) {q0 : E} (hq0 : q0 ∈ U) :
    ∃ ε > 0, Metric.ball q0 ε ⊆ U ∧ ∃ (a : E → D.P) (γ : E → (E →L[ℝ] ℝ)),
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E7) ∞ a (Metric.ball q0 ε) ∧
      (∀ q ∈ Metric.ball q0 ε, ((D.proj (a q) : HcircOpens) : H) = Φ q) ∧
      ContDiffOn ℝ ∞ γ (Metric.ball q0 ε) ∧
      (∀ q ∈ Metric.ball q0 ε, ∀ v : E,
        γ q v = D.θ.val (a q) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E7) a q v]) ∧
      (∀ q ∈ Metric.ball q0 ε, ∀ u v : E, fderiv ℝ γ q u v - fderiv ℝ γ q v u =
        formAt F' (Φ q) (fderiv ℝ (fun q => toE6 (Φ q)) q u) (fderiv ℝ (fun q => toE6 (Φ q)) q v)) := by
  set y0 : HcircOpens := ⟨Φ q0, hΦ q0 hq0⟩ with hy0
  obtain ⟨N₀, hN₀, s, hsm, hps⟩ := D.local_section y0
  set Φ' := nph2Lift Φ U hΦ y0 with hΦ'
  have hΦ'm := nph2Lift_contMDiffOn hU hΦ y0 hs
  have hΦ'q0 : Φ' q0 = y0 := Subtype.ext (nph2Lift_val hΦ y0 hq0)
  have hopen : IsOpen {q | q ∈ U ∧ Φ' q ∈ interior N₀} :=
    hΦ'm.continuousOn.isOpen_inter_preimage hU isOpen_interior
  have hq0m : q0 ∈ {q | q ∈ U ∧ Φ' q ∈ interior N₀} :=
    ⟨hq0, by rw [hΦ'q0]; exact mem_interior_iff_mem_nhds.2 hN₀⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen q0 hq0m
  have hbU : ∀ q ∈ Metric.ball q0 ε, q ∈ U := fun q hq => (hball hq).1
  have hbN : ∀ q ∈ Metric.ball q0 ε, Φ' q ∈ N₀ := fun q hq => interior_subset (hball hq).2
  let V : TopologicalSpace.Opens E := ⟨Metric.ball q0 ε, Metric.isOpen_ball⟩
  let a : E → D.P := fun q => s (Φ' q)
  have hΦ'V : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E6) ∞ (Φ' ∘ (Subtype.val : V → E)) :=
    hΦ'm.comp_contMDiff contMDiff_subtypeVal (fun x => hbU x.1 x.2)
  have haV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E7) ∞ (a ∘ (Subtype.val : V → E)) :=
    hsm.comp_contMDiff hΦ'V (fun x => hbN x.1 x.2)
  have hprojΦ : ∀ q ∈ Metric.ball q0 ε, D.proj (a q) = Φ' q := fun q hq => hps _ (hbN q hq)
  let γ : TauCeti.SmoothForm 𝓘(ℝ, E) V ℝ 1 := TauCeti.SmoothForm.mpullback _ haV D.θ
  have hγapply : ∀ (x : V) (v : Fin 1 → E), γ.val x v = D.θ.val (a x) (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E7) a x (v i)) :=
    fun x v => TauCeti.SmoothForm.mpullback_comp_subtypeVal_apply haV D.θ x v
  let γt : E → (E →L[ℝ] ℝ) := fun q =>
    if h : q ∈ Metric.ball q0 ε then TauCeti.RoughForm.flatOneFormEquiv V γ.val ⟨q, h⟩ else 0
  have hγt : ∀ x : V, TauCeti.RoughForm.flatOneFormEquiv V γ.val x = γt x := fun x => by
    show _ = dite _ _ _
    rw [dif_pos (show (x : E) ∈ Metric.ball q0 ε from x.2)]
  have hγsm : ContDiffOn ℝ ∞ γt (Metric.ball q0 ε) := by
    have := (TauCeti.isSmoothForm_opens_one_iff (n := ∞) hγt).1 γ.isSmoothForm
    exact this
  have hγv : ∀ q ∈ Metric.ball q0 ε, ∀ v : E,
      γt q v = D.θ.val (a q) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E7) a q v] := by
    intro q hq v
    have h1 := hγt ⟨q, hq⟩
    rw [← h1, TauCeti.RoughForm.flatOneFormEquiv_apply]
    rw [show (γ.val ⟨q, hq⟩) ![v] = _ from hγapply ⟨q, hq⟩ ![v]]
    congr 1
    funext i; fin_cases i; rfl
  have hdγ : TauCeti.mextDerivₗ 𝓘(ℝ, E) 1 γ = TauCeti.SmoothForm.mpullback _ hΦ'V F' := by
    show TauCeti.mextDerivₗ 𝓘(ℝ, E) 1 (TauCeti.SmoothForm.mpullback _ haV D.θ) = _
    rw [TauCeti.SmoothForm.mextDerivₗ_mpullback, D.dθ, TauCeti.SmoothForm.mpullback_mpullback]
    refine TauCeti.SmoothForm.mpullback_congr _ _ (funext fun x => ?_) F'
    exact hprojΦ x.1 x.2
  refine ⟨ε, hε, fun q hq => hbU q hq, a, γt, ?_, ?_, hγsm, hγv, ?_⟩
  · intro q hq
    exact ((contMDiffAt_subtype_iff (U := V) (x := ⟨q, hq⟩)).1 (haV ⟨q, hq⟩)).contMDiffWithinAt
  · intro q hq
    rw [hprojΦ q hq]
    exact nph2Lift_val hΦ y0 (hbU q hq)
  · intro q hq u v
    let x : V := ⟨q, hq⟩
    have hdiff : DifferentiableAt ℝ γt q :=
      (hγsm.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hq)
    have hω : ∀ x : V, γ.val x = ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1) (γt x) := by
      intro x
      rw [← hγt x]
      exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toLinearEquiv.apply_symm_apply (γ.val x)).symm
    have h1 : TauCeti.mextDeriv γ.val x ![u, v] = fderiv ℝ γt q u v - fderiv ℝ γt q v u := by
      rw [TauCeti.mextDeriv_opens_eq_extDeriv (ω₀ := fun y => ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1) (γt y)) hω x]
      exact TauCeti.extDeriv_ofSubsingletonLIE_apply_pair hdiff u v
    have h2 := congrArg (fun φ : TauCeti.SmoothForm 𝓘(ℝ, E) V ℝ 2 => φ.val x ![u, v]) hdγ
    simp only [TauCeti.mextDerivₗ_apply] at h2
    have hqU := hbU q hq
    have hΦq : Φ' q = ⟨Φ q, hΦ q hqU⟩ := Subtype.ext (nph2Lift_val hΦ y0 hqU)
    rw [← h1, h2, TauCeti.SmoothForm.mpullback_comp_subtypeVal_apply hΦ'V F' x ![u, v], formAt,
      dif_pos (hΦ q hqU)]
    show F'.val (Φ' q) _ = _
    rw [hΦq]
    congr 1
    funext i
    fin_cases i
    · exact nph2Lift_mfderiv hU hΦ y0 hs hqU u
    · exact nph2Lift_mfderiv hU hΦ y0 hs hqU v


end Bridge

/-- the `A`-term of `ω` -/
theorem nph2_omega_curl (P : Params) {F' : Form2} (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1}) (Fm : Fam)
    (hdA : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ A p u v - fderiv ℝ A p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * κ * P.gs * solidAngleT p u v)
    {q : E3 × C2} (hq : q ∈ tubeDom P) (u v : E3 × C2) :
    fderiv ℝ (fun q' => nphOmegaK P κ A q' v) q u - fderiv ℝ (fun q' => nphOmegaK P κ A q' u) q v =
      formAt F' (nphPhi P Fm q) (fderiv ℝ (fun q' => toE6 (nphPhi P Fm q')) q u)
        (fderiv ℝ (fun q' => toE6 (nphPhi P Fm q')) q v) := by
  have hg := P.gs_pos
  have hz : 0 < sqNorm q.2 := hq.1
  have hnorm : ‖P.gs • Xt q.2‖ = P.gs * sqNorm q.2 := by
    rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg hg.le]
  have hB1 : 0 < ‖(npd7B P q).2‖ := by
    show 0 < ‖P.gs • Xt q.2‖
    rw [hnorm]; exact mul_pos hg hz
  have hB2 : ‖(npd7B P q).2‖ < P.r1 := by
    show ‖P.gs • Xt q.2‖ < P.r1
    rw [hnorm]; exact hq.2
  have hAo : IsOpen {p : E3 × E3 | ‖p.2‖ < P.r1} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hAd : DifferentiableAt ℝ A (npd7B P q) :=
    (hA.differentiableOn (by simp)).differentiableAt (hAo.mem_nhds hB2)
  have hXt := nph2_contDiff_Xt
  have hXd : Differentiable ℝ (fderiv ℝ Xt) := (hXt.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hXdd : DifferentiableAt ℝ (fderiv ℝ Xt) q.2 := hXd q.2
  -- symmetry of the second derivative of `Xt`
  have hsym : ∀ a b : C2, fderiv ℝ (fderiv ℝ Xt) q.2 a b = fderiv ℝ (fderiv ℝ Xt) q.2 b a := by
    intro a b
    exact (hXt.contDiffAt (x := q.2)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) a b
  have hB := npd7_hasFDerivAt_B P q
  set dB : (E3 × C2) →L[ℝ] (E3 × E3) := (ContinuousLinearMap.fst ℝ E3 C2).prod
      (P.gs • (fderiv ℝ Xt q.2).comp (ContinuousLinearMap.snd ℝ E3 C2)) with hdB
  -- the derivative of `q' ↦ ω_{q'}(w)` in direction `u`
  have key : ∀ w u : E3 × C2, fderiv ℝ (fun q' => nphOmegaK P κ A q' w) q u =
      κ * P.gs * fderiv ℝ (fun z' => theta z' w.2) q.2 u.2 + fderiv ℝ A (npd7B P q) (dB u) (dB w) +
        A (npd7B P q) ((0 : E3), P.gs • fderiv ℝ (fderiv ℝ Xt) q.2 u.2 w.2) := by
    intro w u
    have hT : HasFDerivAt (fun q' : E3 × C2 => κ * P.gs * theta q'.2 w.2)
        ((κ * P.gs) • (fderiv ℝ (fun z' => theta z' w.2) q.2).comp (ContinuousLinearMap.snd ℝ E3 C2)) q :=
      ((nph_theta_diff w.2 q.2 hz).hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ E3 C2).hasFDerivAt).const_mul (κ * P.gs)
    have hAB : HasFDerivAt (fun q' => A (npd7B P q')) ((fderiv ℝ A (npd7B P q)).comp dB) q :=
      hAd.hasFDerivAt.comp q hB
    have hw0 : HasFDerivAt (fun z' : C2 => fderiv ℝ Xt z' w.2) ((fderiv ℝ (fderiv ℝ Xt) q.2).flip w.2) q.2 := by
      have h := hXdd.hasFDerivAt.clm_apply (hasFDerivAt_const w.2 q.2)
      simpa using h
    have hw1 : HasFDerivAt (fun q' : E3 × C2 => P.gs • fderiv ℝ Xt q'.2 w.2)
        (P.gs • ((fderiv ℝ (fderiv ℝ Xt) q.2).flip w.2).comp (ContinuousLinearMap.snd ℝ E3 C2)) q :=
      (hw0.comp q (ContinuousLinearMap.snd ℝ E3 C2).hasFDerivAt).const_smul P.gs
    have hw : HasFDerivAt (fun q' : E3 × C2 => ((w.1, P.gs • fderiv ℝ Xt q'.2 w.2) : E3 × E3))
        ((0 : (E3 × C2) →L[ℝ] E3).prod
          (P.gs • ((fderiv ℝ (fderiv ℝ Xt) q.2).flip w.2).comp (ContinuousLinearMap.snd ℝ E3 C2))) q :=
      (hasFDerivAt_const w.1 q).prodMk hw1
    have hS := hAB.clm_apply hw
    have hsum := hT.fun_add hS
    have hfun : (fun q' => nphOmegaK P κ A q' w) = fun q' => κ * P.gs * theta q'.2 w.2 +
        A (npd7B P q') ((w.1, P.gs • fderiv ℝ Xt q'.2 w.2)) := rfl
    rw [hfun, hsum.fderiv]
    simp [hdB]
    ring
  have hchart : HasFDerivAt (fun q' => toE6 (nphPhi P Fm q'))
      ((fderiv ℝ (chartE6 P Fm) (npd7B P q)).comp dB) q := by
    have h1 : HasFDerivAt (chartE6 P Fm) (fderiv ℝ (chartE6 P Fm) (npd7B P q)) (npd7B P q) :=
      ((npd6_contDiff_chartE6 P Fm).differentiable (by simp) _).hasFDerivAt
    exact h1.comp q hB
  have hdA' := hdA (npd7B P q) hB1 hB2 (dB u) (dB v)
  have hdt := nph_dtheta q.2 u.2 v.2 hz
  have hsc := nph2_dotcross_smul P.gs (Xt q.2) (fderiv ℝ Xt q.2 u.2) (fderiv ℝ Xt q.2 v.2)
  rw [key v u, key u v, hchart.fderiv]
  have hs2 : A (npd7B P q) ((0 : E3), P.gs • fderiv ℝ (fderiv ℝ Xt) q.2 u.2 v.2) =
      A (npd7B P q) ((0 : E3), P.gs • fderiv ℝ (fderiv ℝ Xt) q.2 v.2 u.2) := by rw [hsym u.2 v.2]
  have hsolid : solidAngleT (npd7B P q) (dB u) (dB v) =
      dotProduct (fun i => Xt q.2 i) (crossProduct (fun i => fderiv ℝ Xt q.2 u.2 i) (fun i => fderiv ℝ Xt q.2 v.2 i)) /
        sqNorm q.2 ^ 3 := by
    unfold solidAngleT
    simp only [hdB, npd7B, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_snd']
    erw [hsc]
    rw [hnorm]
    have : P.gs * sqNorm q.2 ≠ 0 := (mul_pos hg hz).ne'
    field_simp
  have hform : formAt F' (chartF P Fm (npd7B P q).1 (npd7B P q).2) (fderiv ℝ (chartE6 P Fm) (npd7B P q) (dB u))
      (fderiv ℝ (chartE6 P Fm) (npd7B P q) (dB v)) = formAt F' (nphPhi P Fm q)
      (fderiv ℝ (chartE6 P Fm) (npd7B P q) (dB u)) (fderiv ℝ (chartE6 P Fm) (npd7B P q) (dB v)) := rfl
  rw [hform, hsolid] at hdA'
  simp only [ContinuousLinearMap.comp_apply]
  rw [hs2]
  have e2 : κ * P.gs * fderiv ℝ (fun z' => theta z' v.2) q.2 u.2 - κ * P.gs * fderiv ℝ (fun z' => theta z' u.2) q.2 v.2 =
      κ * P.gs * (-2 * dotProduct (fun i => Xt q.2 i) (crossProduct (fun i => fderiv ℝ Xt q.2 u.2 i)
        (fun i => fderiv ℝ Xt q.2 v.2 i)) / sqNorm q.2 ^ 3) := by
    rw [← mul_sub, hdt]
  linear_combination e2 + hdA'


theorem nph2_omega_add (P : Params) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (q v w : E3 × C2) :
    nphOmegaK P κ A q (v + w) = nphOmegaK P κ A q v + nphOmegaK P κ A q w := by
  unfold nphOmegaK
  have h1 : theta q.2 (v + w).2 = theta q.2 v.2 + theta q.2 w.2 := by
    unfold theta
    have : (conj q.2.1 * (v + w).2.1 + conj q.2.2 * (v + w).2.2).im =
        (conj q.2.1 * v.2.1 + conj q.2.2 * v.2.2).im + (conj q.2.1 * w.2.1 + conj q.2.2 * w.2.2).im := by
      simp only [Prod.snd_add, Prod.fst_add, mul_add, Complex.add_im]; ring
    rw [this]; ring
  have h2 : ((v + w).1, P.gs • fderiv ℝ Xt q.2 (v + w).2) =
      (v.1, P.gs • fderiv ℝ Xt q.2 v.2) + (w.1, P.gs • fderiv ℝ Xt q.2 w.2) := by
    refine Prod.ext rfl ?_
    simp [smul_add]
  rw [h1, h2, map_add]; ring

theorem nph2_omega_smul (P : Params) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (q : E3 × C2) (c : ℝ) (v : E3 × C2) :
    nphOmegaK P κ A q (c • v) = c * nphOmegaK P κ A q v := by
  unfold nphOmegaK
  have h1 : theta q.2 (c • v).2 = c * theta q.2 v.2 := by
    unfold theta
    have : (conj q.2.1 * (c • v).2.1 + conj q.2.2 * (c • v).2.2).im =
        c * (conj q.2.1 * v.2.1 + conj q.2.2 * v.2.2).im := by
      simp only [Prod.smul_snd, Prod.smul_fst, Complex.real_smul, mul_add]
      simp [Complex.mul_im, Complex.mul_re]
      ring
    rw [this]; ring
  have h2 : ((c • v).1, P.gs • fderiv ℝ Xt q.2 (c • v).2) = c • (v.1, P.gs • fderiv ℝ Xt q.2 v.2) := by
    refine Prod.ext rfl ?_
    simp [smul_comm c P.gs]
  rw [h1, h2, map_smul]; simp; ring

/-- `ω_q` as a continuous linear form -/
noncomputable def nphOmegaL (P : Params) (κ : ℝ) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (q : E3 × C2) : (E3 × C2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => nphOmegaK P κ A q v
      map_add' := nph2_omega_add P A q
      map_smul' := fun c v => by simpa using nph2_omega_smul P A q c v }

theorem nphOmegaL_apply (P : Params) (κ : ℝ) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (q v : E3 × C2) :
    nphOmegaL P κ A q v = nphOmegaK P κ A q v := rfl

theorem nph2_omega_contDiffOn (P : Params) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1}) (v : E3 × C2) :
    ContDiffOn ℝ ∞ (fun q => nphOmegaK P κ A q v) (tubeDom P) := by
  have hg := P.gs_pos
  have hXt := nph2_contDiff_Xt
  have hth : ContDiffOn ℝ ∞ (fun q : E3 × C2 => theta q.2 v.2) (tubeDom P) := by
    have hnum : ContDiff ℝ ∞ (fun q : E3 × C2 => 4 * (conj q.2.1 * v.2.1 + conj q.2.2 * v.2.2).im) := by
      have h : ContDiff ℝ ∞ (fun q : E3 × C2 => conj q.2.1 * v.2.1 + conj q.2.2 * v.2.2) :=
        ((Complex.conjCLE.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul contDiff_const).add
          ((Complex.conjCLE.contDiff.comp (contDiff_snd.comp contDiff_snd)).mul contDiff_const)
      exact contDiff_const.mul (Complex.imCLM.contDiff.comp h)
    have hden : ContDiff ℝ ∞ (fun q : E3 × C2 => sqNorm q.2) := nph2_contDiff_sqNorm.comp contDiff_snd
    exact hnum.contDiffOn.div hden.contDiffOn (fun q hq => hq.1.ne')
  have hB : ContDiff ℝ ∞ (npd7B P) := contDiff_fst.prodMk ((hXt.comp contDiff_snd).const_smul P.gs)
  have hmaps : Set.MapsTo (npd7B P) (tubeDom P) {p | ‖p.2‖ < P.r1} := by
    intro q hq
    show ‖P.gs • Xt q.2‖ < P.r1
    rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg hg.le]; exact hq.2
  have hAB : ContDiffOn ℝ ∞ (fun q => A (npd7B P q)) (tubeDom P) := hA.comp hB.contDiffOn hmaps
  have hw : ContDiff ℝ ∞ (fun q : E3 × C2 => ((v.1, P.gs • fderiv ℝ Xt q.2 v.2) : E3 × E3)) := by
    refine contDiff_const.prodMk ?_
    have h1 : ContDiff ℝ ∞ (fderiv ℝ Xt) := hXt.fderiv_right (m := ∞) (by simp)
    exact ((h1.comp contDiff_snd).clm_apply contDiff_const).const_smul P.gs
  exact (hth.const_smul (κ * P.gs)).add (hAB.clm_apply hw.contDiffOn)


/-- **The closed cochain** (statement of `nph_local_cochain`). -/
theorem nph2_local_cochain (P : Params) {F' : Form2} (D : GDat P F' G act w) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1}) (Fm : Fam)
    (hdA : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ A p u v - fderiv ℝ A p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * κ * P.gs * solidAngleT p u v) :
    ∀ q0 ∈ tubeDom P, ∃ ε > 0, Metric.ball q0 ε ⊆ tubeDom P ∧
      ∃ (a : E3 × C2 → D.P) (L : E3 × C2 → (E3 × C2 →L[ℝ] ℝ)),
        ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ a (Metric.ball q0 ε) ∧
        (∀ q ∈ Metric.ball q0 ε, ((D.proj (a q) : HcircOpens) : H) = nphPhi P Fm q) ∧
        ContDiffOn ℝ ∞ L (Metric.ball q0 ε) ∧
        (∀ q ∈ Metric.ball q0 ε, ∀ u v : E3 × C2, fderiv ℝ L q u v - fderiv ℝ L q v u = 0) ∧
        (∀ q ∈ Metric.ball q0 ε, ∀ v : E3 × C2,
          D.θ.val (a q) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) a q v] + P.gs * L q v = nphOmegaK P κ A q v) := by
  intro q0 hq0
  have hg := P.gs_pos
  have hXt := nph2_contDiff_Xt
  have hB : ContDiff ℝ ∞ (npd7B P) := contDiff_fst.prodMk ((hXt.comp contDiff_snd).const_smul P.gs)
  have hs : ContDiffOn ℝ ∞ (fun q => toE6 (nphPhi P Fm q)) (tubeDom P) :=
    ((npd6_contDiff_chartE6 P Fm).comp hB).contDiffOn
  obtain ⟨ε, hε, hball, a, γ, ha, hap, hγ, hγv, hγcurl⟩ := nph2_cochain_gen D (npd7_isOpen_tubeDom P) (nphPhi P Fm)
    (fun q hq => nph_Phi_mem P Fm hq) hs hq0
  have hωc : ∀ w, ContDiffOn ℝ ∞ (fun q => nphOmegaK P κ A q w) (Metric.ball q0 ε) :=
    fun w => (nph2_omega_contDiffOn P A hA w).mono hball
  have hγc : ∀ w, ContDiffOn ℝ ∞ (fun q => γ q w) (Metric.ball q0 ε) :=
    fun w => contDiffOn_clm_apply.1 hγ w
  let L : E3 × C2 → (E3 × C2 →L[ℝ] ℝ) := fun q => P.gs⁻¹ • (nphOmegaL P κ A q - γ q)
  have hLapp : ∀ q w, L q w = P.gs⁻¹ * (nphOmegaK P κ A q w - γ q w) := fun q w => by
    simp [L, nphOmegaL_apply]
  have hLc : ContDiffOn ℝ ∞ L (Metric.ball q0 ε) := by
    refine contDiffOn_clm_apply.2 fun w => ?_
    simp only [hLapp]
    exact contDiffOn_const.mul ((hωc w).sub (hγc w))
  refine ⟨ε, hε, hball, a, L, ha, hap, hLc, ?_, ?_⟩
  · intro q hq u v
    have hqo : Metric.ball q0 ε ∈ 𝓝 q := Metric.isOpen_ball.mem_nhds hq
    have hLd : DifferentiableAt ℝ L q := (hLc.differentiableOn (by simp)).differentiableAt hqo
    have hγd : DifferentiableAt ℝ γ q := (hγ.differentiableOn (by simp)).differentiableAt hqo
    have hωd : ∀ w, DifferentiableAt ℝ (fun q => nphOmegaK P κ A q w) q := fun w =>
      ((hωc w).differentiableOn (by simp)).differentiableAt hqo
    have hγwd : ∀ w, DifferentiableAt ℝ (fun q => γ q w) q := fun w =>
      ((hγc w).differentiableOn (by simp)).differentiableAt hqo
    have e : ∀ x w : E3 × C2, fderiv ℝ L q x w = P.gs⁻¹ * (fderiv ℝ (fun y => nphOmegaK P κ A y w) q x - fderiv ℝ γ q x w) := by
      intro x w
      rw [nph2_fderiv_apply L q hLd, nph2_fderiv_apply γ q hγd]
      have hf : (fun y => L y w) = fun y => P.gs⁻¹ * (nphOmegaK P κ A y w - γ y w) := funext fun y => hLapp y w
      have hh := (((hωd w).hasFDerivAt.fun_sub (hγwd w).hasFDerivAt).const_mul P.gs⁻¹).fderiv
      rw [hf, hh]
      simp
    rw [e u v, e v u]
    have h1 := nph2_omega_curl P A hA Fm hdA (q := q) (hball hq) u v
    have h2 := hγcurl q hq u v
    have : fderiv ℝ (fun y => nphOmegaK P κ A y v) q u - fderiv ℝ γ q u v -
        (fderiv ℝ (fun y => nphOmegaK P κ A y u) q v - fderiv ℝ γ q v u) = 0 := by
      linarith
    linear_combination P.gs⁻¹ * this
  · intro q hq v
    rw [hLapp, ← hγv q hq v]
    field_simp
    ring


end NPH4

end EinsteinSmallDiameter.Construction.PrequantumCert
