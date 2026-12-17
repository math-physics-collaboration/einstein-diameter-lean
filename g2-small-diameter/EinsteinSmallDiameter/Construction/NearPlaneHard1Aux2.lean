import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux8
import EinsteinSmallDiameter.Construction.NearPlaneAux1
import EinsteinSmallDiameter.Construction.PrequantumAnalyticAux2
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux2
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux7
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient

/-!
# Helpers of `NearPlaneHard1`: the closed cochain `g_s L = ω − a^*θ̃`

* `nph2_cochain_gen`: for a smooth map `Φ : U ⊂ E → H°` (any real normed space `E`) there are, on a small ball, a lift
  `a = s ∘ Φ` to a bundle datum and the flat covector field `γ(v) = θ̃(a_* v)` with `dγ = Φ^*F'`
  (bridge from the manifold exterior derivative on the open sets of `E` and `H°`, `mextDeriv_opens_eq_extDeriv`).
* `nph2_omega_curl`: `d ω = Φ_F^*F'` for the prescribed form `ω` (uses `nph_dtheta`, `hdA`, symmetry of `D²Xt`).
* `nph2_local_cochain`: the statement of `NearPlaneHard1.nph_local_cochain`.
The definitions `nphPhi`, `nphOmega` and the lemmas `nph_theta_diff`, `nph_fderiv_theta`, `nph_dXt_comp`, `nph_dtheta`,
`nph_Phi_mem` are used by `NearPlaneHard1` (same namespace).
-/

open scoped ContDiff Manifold
open Topology ComplexConjugate
namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

/-- `Φ_F(n, g_s X_t(z))`: the base map of the near-plane charts. -/
noncomputable def nphPhi (P : Params) (Fm : Fam) (q : E3 × C2) : H := chartF P Fm q.1 (P.gs • Xt q.2)

/-- the prescribed connection form `ω = g_s θ_model + A(n, g_s Xt z)∘(id, g_s dXt)` on `ℝ³ × ℂ²`. -/
noncomputable def nphOmega (P : Params) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (q v : E3 × C2) : ℝ :=
  P.gs * theta q.2 v.2 + A (q.1, P.gs • Xt q.2) (v.1, P.gs • fderiv ℝ Xt q.2 v.2)


theorem nph_Phi_mem (P : Params) (Fm : Fam) {q : E3 × C2} (hq : q ∈ tubeDom P) : nphPhi P Fm q ∈ Hcirc := by
  have hg := P.gs_pos
  have hn : ‖P.gs • Xt q.2‖ = P.gs * sqNorm q.2 := by
    rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg hg.le]
  exact npd6_chartF_mem_Hcirc P Fm _ _ (by rw [hn]; exact mul_pos hg hq.1) (by rw [hn]; exact hq.2)


/-- `dθ_model = −2 Xt^*Ω` as an identity of directional derivatives (sign as in the file header of `NearPlaneDoubled1`). -/
theorem nph_theta_diff (w : C2) (z : C2) (hz : 0 < sqNorm z) :
    DifferentiableAt ℝ (fun z' : C2 => theta z' w) z := by
  have h1 : Differentiable ℝ (fun z' : C2 => (conj z'.1 * w.1 + conj z'.2 * w.2).im) := by fun_prop
  have h2 : Differentiable ℝ (fun z' : C2 => sqNorm z') := by
    unfold sqNorm; simp only [Complex.normSq_apply]; fun_prop
  have hinv : DifferentiableAt ℝ (fun z' : C2 => (sqNorm z')⁻¹) z := (h2 z).inv hz.ne'
  have : (fun z' : C2 => theta z' w) = fun z' : C2 => (4 * (conj z'.1 * w.1 + conj z'.2 * w.2).im) * (sqNorm z')⁻¹ := by
    funext z'; unfold theta; ring
  rw [this]
  exact ((h1.const_mul 4) z).mul hinv

/-- directional derivative of `θ_model(·)(w)` -/
theorem nph_fderiv_theta (z v w : C2) (hz : 0 < sqNorm z) :
    fderiv ℝ (fun z' : C2 => theta z' w) z v =
      4 * (conj v.1 * w.1 + conj v.2 * w.2).im / sqNorm z -
        4 * (conj z.1 * w.1 + conj z.2 * w.2).im * (2 * (conj z.1 * v.1 + conj z.2 * v.2).re) / sqNorm z ^ 2 := by
  have hd := nph_theta_diff w z hz
  have h := hd.lineDeriv_eq_fderiv (v := v)
  rw [← h]
  unfold lineDeriv
  have hs : ∀ t : ℝ, sqNorm (z + t • v) = sqNorm z + t * (2 * (conj z.1 * v.1 + conj z.2 * v.2).re) + t ^ 2 * sqNorm v := by
    intro t
    simp [sqNorm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hn : ∀ t : ℝ, (conj (z + t • v).1 * w.1 + conj (z + t • v).2 * w.2).im =
      (conj z.1 * w.1 + conj z.2 * w.2).im + t * (conj v.1 * w.1 + conj v.2 * w.2).im := by
    intro t
    simp [Complex.mul_im, Complex.mul_re]
    ring
  have key : (fun t : ℝ => theta (z + t • v) w) = fun t : ℝ =>
      4 * ((conj z.1 * w.1 + conj z.2 * w.2).im + t * (conj v.1 * w.1 + conj v.2 * w.2).im) /
        (sqNorm z + t * (2 * (conj z.1 * v.1 + conj z.2 * v.2).re) + t ^ 2 * sqNorm v) := by
    funext t
    unfold theta
    rw [hs, hn]
  rw [key]
  set a := (conj z.1 * w.1 + conj z.2 * w.2).im
  set b := (conj v.1 * w.1 + conj v.2 * w.2).im
  set c := 2 * (conj z.1 * v.1 + conj z.2 * v.2).re
  set s := sqNorm z
  set e := sqNorm v
  have hN : HasDerivAt (fun t : ℝ => 4 * (a + t * b)) (4 * b) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a |>.const_mul 4
    simpa using this
  have hS : HasDerivAt (fun t : ℝ => s + t * c + t ^ 2 * e) c 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t * c) c 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const c
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * e) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0:ℝ)).mul_const e)
    have := (h1.const_add s).add h2
    rw [add_zero] at this
    exact this
  have hne : (s + 0 * c + 0 ^ 2 * e) ≠ 0 := by simp [s]; exact hz.ne'
  have := hN.div hS hne
  rw [show (fun t : ℝ => 4 * (a + t * b) / (s + t * c + t ^ 2 * e)) = (fun t : ℝ => 4 * (a + t * b)) / (fun t : ℝ => s + t * c + t ^ 2 * e) from rfl, this.deriv]
  simp
  field_simp

theorem nph_dXt_comp (z w : C2) :
    (fun i => fderiv ℝ Xt z w i) =
      ![2 * (w.1 * conj z.2 + z.1 * conj w.2).im * (-1) ,
        -(2 * (conj z.1 * w.1).re - 2 * (conj z.2 * w.2).re),
        2 * (w.1 * conj z.2 + z.1 * conj w.2).re] := by
  funext i
  rw [npd7_fderiv_Xt_apply]
  fin_cases i
  · show fderiv ℝ (fun z : C2 => xh z 1) z w = _
    rw [npd7_fderiv_xh]; simp
  · show fderiv ℝ (fun z : C2 => -xh z 2) z w = _
    rw [fderiv_fun_neg]; simp [npd7_fderiv_xh]
  · show fderiv ℝ (fun z : C2 => xh z 0) z w = _
    rw [npd7_fderiv_xh]; simp

theorem nph_dtheta (z v w : C2) (hz : 0 < sqNorm z) :
    fderiv ℝ (fun z' : C2 => theta z' w) z v - fderiv ℝ (fun z' : C2 => theta z' v) z w =
      -2 * dotProduct (fun i => Xt z i)
        (crossProduct (fun i => fderiv ℝ Xt z v i) (fun i => fderiv ℝ Xt z w i)) / sqNorm z ^ 3 := by
  rw [nph_fderiv_theta z v w hz, nph_fderiv_theta z w v hz, nph_dXt_comp, nph_dXt_comp]
  have hs : sqNorm z ≠ 0 := hz.ne'
  simp only [dotProduct, crossProduct, Fin.sum_univ_three, LinearMap.mk₂_apply]
  simp [Xt, xh, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  field_simp
  simp only [sqNorm, Complex.normSq_apply]
  ring


section Bridge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Classical in
/-- the map `Φ`, corestricted to `H°` (junk value `y0` off `U`). -/
noncomputable def nph2Lift (Φ : E → H) (U : Set E) (hΦ : ∀ q ∈ U, Φ q ∈ Hcirc) (y0 : HcircOpens) :
    E → HcircOpens :=
  fun q => if h : q ∈ U then ⟨Φ q, hΦ q h⟩ else y0

theorem nph2Lift_val {Φ : E → H} {U : Set E} (hΦ : ∀ q ∈ U, Φ q ∈ Hcirc) (y0 : HcircOpens) {q : E}
    (hq : q ∈ U) : ((nph2Lift Φ U hΦ y0 q : HcircOpens) : H) = Φ q := by
  simp [nph2Lift, hq]

theorem nph2Lift_contMDiffOn {Φ : E → H} {U : Set E} (hU : IsOpen U) (hΦ : ∀ q ∈ U, Φ q ∈ Hcirc)
    (y0 : HcircOpens) (hs : ContDiffOn ℝ ∞ (fun q => toE6 (Φ q)) U) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E6) ∞ (nph2Lift Φ U hΦ y0) U := by
  rw [contMDiffOn_iff]
  refine ⟨?_, fun x y => ?_⟩
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have : ContinuousOn (fun q => toE6.symm (toE6 (Φ q))) U :=
      continuous_toE6_symm.comp_continuousOn hs.continuousOn
    refine this.congr fun q hq => ?_
    simp [Function.comp, nph2Lift_val hΦ y0 hq]
  · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, Function.comp_id,
      Set.preimage_id, modelWithCornersSelf_coe, id_eq]
    refine (hs.mono ?_).congr ?_
    · rintro q ⟨-, hq, -⟩; exact hq
    · rintro q ⟨-, hq, -⟩
      show extChartAt 𝓘(ℝ, E6) y (nph2Lift Φ U hΦ y0 q) = _
      rw [extChartOpens, nph2Lift_val hΦ y0 hq]

theorem nph2Lift_mfderiv {Φ : E → H} {U : Set E} (hU : IsOpen U) (hΦ : ∀ q ∈ U, Φ q ∈ Hcirc)
    (y0 : HcircOpens) (hs : ContDiffOn ℝ ∞ (fun q => toE6 (Φ q)) U) {q : E} (hq : q ∈ U) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E6) (nph2Lift Φ U hΦ y0) q v = fderiv ℝ (fun q => toE6 (Φ q)) q v := by
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E6) (nph2Lift Φ U hΦ y0) q :=
    ((nph2Lift_contMDiffOn hU hΦ y0 hs).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
  have hev : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E6) q (nph2Lift Φ U hΦ y0) =ᶠ[𝓝 q] fun q => toE6 (Φ q) := by
    filter_upwards [hU.mem_nhds hq] with z hz
    simp only [writtenInExtChartAt, Function.comp, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id_eq]
    rw [extChartOpens, nph2Lift_val hΦ y0 hz]
  rw [mfderiv, if_pos hmd, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  rw [hev.fderiv_eq]
  rfl

open Classical in
/-- **The closed cochain, flat version.** For a smooth map `Φ : U ⊂ E → H°` (read in the coordinates `toE6`) there are,
on a small ball, a lift `a = s ∘ Φ` of `Φ` to `D` (a local section of `D` composed with `Φ`) and the flat covector field
`γ(v) = θ̃(a_* v)` with `dγ = Φ^*F'` (as `fderiv γ u v - fderiv γ v u`). -/
theorem nph2_cochain_gen {P : Params} {F' : Form2} (D : BulkDatum P F') {U : Set E} (hU : IsOpen U)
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

theorem nph2_contDiff_xh (j : Fin 3) : ContDiff ℝ ∞ (fun z : C2 => xh z j) := by
  have h1 : ContDiff ℝ ∞ (fun z : C2 => z.1) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun z : C2 => z.2) := contDiff_snd
  have c2 : ContDiff ℝ ∞ (fun z : C2 => conj z.2) := Complex.conjCLE.contDiff.comp h2
  have n1 : ∀ w : C2 → ℂ, ContDiff ℝ ∞ w → ContDiff ℝ ∞ (fun z => Complex.normSq (w z)) := by
    intro w hw
    have : (fun z => Complex.normSq (w z)) = fun z => (w z).re * (w z).re + (w z).im * (w z).im := by
      funext z; simp [Complex.normSq_apply]
    rw [this]
    exact ((Complex.reCLM.contDiff.comp hw).mul (Complex.reCLM.contDiff.comp hw)).add
      ((Complex.imCLM.contDiff.comp hw).mul (Complex.imCLM.contDiff.comp hw))
  fin_cases j
  · simp only [xh]; show ContDiff ℝ ∞ (fun z : C2 => 2 * (z.1 * conj z.2).re)
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp (h1.mul c2))
  · simp only [xh]; show ContDiff ℝ ∞ (fun z : C2 => -2 * (z.1 * conj z.2).im)
    exact contDiff_const.mul (Complex.imCLM.contDiff.comp (h1.mul c2))
  · simp only [xh]; show ContDiff ℝ ∞ (fun z : C2 => Complex.normSq z.1 - Complex.normSq z.2)
    exact (n1 _ h1).sub (n1 _ h2)

theorem nph2_contDiff_Xt : ContDiff ℝ ∞ Xt := by
  have : Xt = fun z => (WithLp.toLp 2 ![xh z 1, -xh z 2, xh z 0] : E3) := rfl
  rw [this, contDiff_piLp]
  intro i
  fin_cases i
  · exact nph2_contDiff_xh 1
  · exact (nph2_contDiff_xh 2).neg
  · exact nph2_contDiff_xh 0

theorem nph2_dotcross_smul (c : ℝ) (a b d : E3) :
    dotProduct (fun i => (c • a) i) (crossProduct (fun i => (c • b) i) (fun i => (c • d) i)) =
      c ^ 3 * dotProduct (fun i => a i) (crossProduct (fun i => b i) (fun i => d i)) := by
  simp only [dotProduct, crossProduct, Fin.sum_univ_three, LinearMap.mk₂_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  ring

/-- the `A`-term of `ω` -/
theorem nph2_omega_curl (P : Params) {F' : Form2} (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1}) (Fm : Fam)
    (hdA : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ A p u v - fderiv ℝ A p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * P.gs * solidAngleT p u v)
    {q : E3 × C2} (hq : q ∈ tubeDom P) (u v : E3 × C2) :
    fderiv ℝ (fun q' => nphOmega P A q' v) q u - fderiv ℝ (fun q' => nphOmega P A q' u) q v =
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
  have key : ∀ w u : E3 × C2, fderiv ℝ (fun q' => nphOmega P A q' w) q u =
      P.gs * fderiv ℝ (fun z' => theta z' w.2) q.2 u.2 + fderiv ℝ A (npd7B P q) (dB u) (dB w) +
        A (npd7B P q) ((0 : E3), P.gs • fderiv ℝ (fderiv ℝ Xt) q.2 u.2 w.2) := by
    intro w u
    have hT : HasFDerivAt (fun q' : E3 × C2 => P.gs * theta q'.2 w.2)
        (P.gs • (fderiv ℝ (fun z' => theta z' w.2) q.2).comp (ContinuousLinearMap.snd ℝ E3 C2)) q :=
      ((nph_theta_diff w.2 q.2 hz).hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ E3 C2).hasFDerivAt).const_mul P.gs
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
    have hfun : (fun q' => nphOmega P A q' w) = fun q' => P.gs * theta q'.2 w.2 +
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
  have e2 : P.gs * fderiv ℝ (fun z' => theta z' v.2) q.2 u.2 - P.gs * fderiv ℝ (fun z' => theta z' u.2) q.2 v.2 =
      P.gs * (-2 * dotProduct (fun i => Xt q.2 i) (crossProduct (fun i => fderiv ℝ Xt q.2 u.2 i)
        (fun i => fderiv ℝ Xt q.2 v.2 i)) / sqNorm q.2 ^ 3) := by
    rw [← mul_sub, hdt]
  linear_combination e2 + hdA'


theorem nph2_contDiff_sqNorm : ContDiff ℝ ∞ sqNorm := by
  have n1 : ∀ w : C2 → ℂ, ContDiff ℝ ∞ w → ContDiff ℝ ∞ (fun z => Complex.normSq (w z)) := by
    intro w hw
    have : (fun z => Complex.normSq (w z)) = fun z => (w z).re * (w z).re + (w z).im * (w z).im := by
      funext z; simp [Complex.normSq_apply]
    rw [this]
    exact ((Complex.reCLM.contDiff.comp hw).mul (Complex.reCLM.contDiff.comp hw)).add
      ((Complex.imCLM.contDiff.comp hw).mul (Complex.imCLM.contDiff.comp hw))
  exact (n1 _ contDiff_fst).add (n1 _ contDiff_snd)

theorem nph2_omega_add (P : Params) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (q v w : E3 × C2) :
    nphOmega P A q (v + w) = nphOmega P A q v + nphOmega P A q w := by
  unfold nphOmega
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
    nphOmega P A q (c • v) = c * nphOmega P A q v := by
  unfold nphOmega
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
noncomputable def nphOmegaL (P : Params) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (q : E3 × C2) : (E3 × C2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => nphOmega P A q v
      map_add' := nph2_omega_add P A q
      map_smul' := fun c v => by simpa using nph2_omega_smul P A q c v }

theorem nphOmegaL_apply (P : Params) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (q v : E3 × C2) :
    nphOmegaL P A q v = nphOmega P A q v := rfl

theorem nph2_omega_contDiffOn (P : Params) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1}) (v : E3 × C2) :
    ContDiffOn ℝ ∞ (fun q => nphOmega P A q v) (tubeDom P) := by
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
  exact (hth.const_smul P.gs).add (hAB.clm_apply hw.contDiffOn)

theorem nph2_fderiv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E → (E →L[ℝ] ℝ)) (q : E)
    (hL : DifferentiableAt ℝ L q) (u v : E) :
    fderiv ℝ L q u v = fderiv ℝ (fun y => L y v) q u := by
  have := (hL.hasFDerivAt.clm_apply (hasFDerivAt_const v q)).fderiv
  rw [this]
  simp

/-- **The closed cochain** (statement of `nph_local_cochain`). -/
theorem nph2_local_cochain (P : Params) {F' : Form2} (D : BulkDatum P F') (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1}) (Fm : Fam)
    (hdA : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ A p u v - fderiv ℝ A p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * P.gs * solidAngleT p u v) :
    ∀ q0 ∈ tubeDom P, ∃ ε > 0, Metric.ball q0 ε ⊆ tubeDom P ∧
      ∃ (a : E3 × C2 → D.P) (L : E3 × C2 → (E3 × C2 →L[ℝ] ℝ)),
        ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ a (Metric.ball q0 ε) ∧
        (∀ q ∈ Metric.ball q0 ε, ((D.proj (a q) : HcircOpens) : H) = nphPhi P Fm q) ∧
        ContDiffOn ℝ ∞ L (Metric.ball q0 ε) ∧
        (∀ q ∈ Metric.ball q0 ε, ∀ u v : E3 × C2, fderiv ℝ L q u v - fderiv ℝ L q v u = 0) ∧
        (∀ q ∈ Metric.ball q0 ε, ∀ v : E3 × C2,
          D.θ.val (a q) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) a q v] + P.gs * L q v = nphOmega P A q v) := by
  intro q0 hq0
  have hg := P.gs_pos
  have hXt := nph2_contDiff_Xt
  have hB : ContDiff ℝ ∞ (npd7B P) := contDiff_fst.prodMk ((hXt.comp contDiff_snd).const_smul P.gs)
  have hs : ContDiffOn ℝ ∞ (fun q => toE6 (nphPhi P Fm q)) (tubeDom P) :=
    ((npd6_contDiff_chartE6 P Fm).comp hB).contDiffOn
  obtain ⟨ε, hε, hball, a, γ, ha, hap, hγ, hγv, hγcurl⟩ := nph2_cochain_gen D (npd7_isOpen_tubeDom P) (nphPhi P Fm)
    (fun q hq => nph_Phi_mem P Fm hq) hs hq0
  have hωc : ∀ w, ContDiffOn ℝ ∞ (fun q => nphOmega P A q w) (Metric.ball q0 ε) :=
    fun w => (nph2_omega_contDiffOn P A hA w).mono hball
  have hγc : ∀ w, ContDiffOn ℝ ∞ (fun q => γ q w) (Metric.ball q0 ε) :=
    fun w => contDiffOn_clm_apply.1 hγ w
  let L : E3 × C2 → (E3 × C2 →L[ℝ] ℝ) := fun q => P.gs⁻¹ • (nphOmegaL P A q - γ q)
  have hLapp : ∀ q w, L q w = P.gs⁻¹ * (nphOmega P A q w - γ q w) := fun q w => by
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
    have hωd : ∀ w, DifferentiableAt ℝ (fun q => nphOmega P A q w) q := fun w =>
      ((hωc w).differentiableOn (by simp)).differentiableAt hqo
    have hγwd : ∀ w, DifferentiableAt ℝ (fun q => γ q w) q := fun w =>
      ((hγc w).differentiableOn (by simp)).differentiableAt hqo
    have e : ∀ x w : E3 × C2, fderiv ℝ L q x w = P.gs⁻¹ * (fderiv ℝ (fun y => nphOmega P A y w) q x - fderiv ℝ γ q x w) := by
      intro x w
      rw [nph2_fderiv_apply L q hLd, nph2_fderiv_apply γ q hγd]
      have hf : (fun y => L y w) = fun y => P.gs⁻¹ * (nphOmega P A y w - γ y w) := funext fun y => hLapp y w
      have hh := (((hωd w).hasFDerivAt.fun_sub (hγwd w).hasFDerivAt).const_mul P.gs⁻¹).fderiv
      rw [hf, hh]
      simp
    rw [e u v, e v u]
    have h1 := nph2_omega_curl P A hA Fm hdA (q := q) (hball hq) u v
    have h2 := hγcurl q hq u v
    have : fderiv ℝ (fun y => nphOmega P A y v) q u - fderiv ℝ γ q u v -
        (fderiv ℝ (fun y => nphOmega P A y u) q v - fderiv ℝ γ q v u) = 0 := by
      linarith
    linear_combination P.gs⁻¹ * this
  · intro q hq v
    rw [hLapp, ← hγv q hq v]
    field_simp
    ring

end EinsteinSmallDiameter.Construction.PrequantumCert
