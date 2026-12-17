import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux1
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux5
import EinsteinSmallDiameter.Construction.PrequantumEngineAFlat
import EinsteinSmallDiameter.Construction.PrequantumAnalyticAux0
import EinsteinSmallDiameter.Construction.FluxSolidAngle
import EinsteinSmallDiameter.Construction.PrequantumDoubling
import EinsteinSmallDiameter.Construction.Stabiliser

open scoped ContDiff Manifold
open Topology
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

/-!
# Model connection of the near-plane charts: analytic helpers

Helpers of `exists_modelConnection` (`NearPlaneDoubled1.lean`): the pull-back `G'` of the smooth part `G` of the curvature by
the product chart `npd6C P Fm = toE6 ∘ chartF` (smooth, `npd6_contDiff_chartE6`), the transverse coordinates (smooth,
`npd6_contDiff_Xf`, `npd6_XplF_chartF`), closedness of `G'` on the tube (`npd6_closed_punct`, from `d F' = 0` and
`d Ω = 0`), oddness from the reflection (`npd6_odd_punct`, `npd6_reflection`), and the assembly `npd6_model` using the
partial radial primitive `NPD6.primA` of `NearPlaneDoubledAux5.lean`.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert

theorem npd6_toE6_coord (y : H) : toE6 y = WithLp.toLp 2 ![y.y1, y.y2, y.y3, y.y4, y.y5, y.y6] := rfl

/-- `chartE6` is smooth -/
theorem npd6_contDiff_chartE6 (P : Params) (Fm : Fam) :
    ContDiff ℝ ∞ (fun p : E3 × E3 => toE6 (chartF P Fm p.1 p.2)) := by
  have hc : ∀ (k : Fin 3), ContDiff ℝ ∞ (fun p : E3 × E3 => p.1 k) := fun k =>
    ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff).comp contDiff_fst
  have hd : ∀ (k : Fin 3), ContDiff ℝ ∞ (fun p : E3 × E3 => p.2 k) := fun k =>
    ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff).comp contDiff_snd
  rw [contDiff_piLp]
  intro i
  cases Fm <;> fin_cases i <;>
    simp [chartF, Phi, Phi3_apply, Phi1_apply, Phi2_apply, prodChart, npd6_toE6_coord] <;>
    fun_prop

/-- `XplF ∘ chartF = X` -/
theorem npd6_XplF_chartF (P : Params) (Fm : Fam) (n X : E3) (i : Fin 3) :
    XplF P Fm (chartF P Fm n X) i = X i := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  fin_cases i <;>
  simp [XplF, Xpl_fst, Xpl_snd, Xpl_thd, chartF, prodChart] <;> field_simp <;> ring

/-- the transverse coordinates are smooth in the chart `toE6` -/
theorem npd6_contDiff_Xf (P : Params) (Fm : Fam) :
    ContDiff ℝ ∞ (fun z : E6 => XplF P Fm (toE6.symm z)) := by
  have hc : ∀ (k : Fin 6), ContDiff ℝ ∞ (fun z : E6 => z k) := fun k =>
    (EuclideanSpace.proj k : E6 →L[ℝ] ℝ).contDiff
  have e1 : ∀ z : E6, (toE6.symm z).y1 = z 0 := fun _ => rfl
  have e2 : ∀ z : E6, (toE6.symm z).y2 = z 1 := fun _ => rfl
  have e3 : ∀ z : E6, (toE6.symm z).y3 = z 2 := fun _ => rfl
  have e4 : ∀ z : E6, (toE6.symm z).y4 = z 3 := fun _ => rfl
  have e5 : ∀ z : E6, (toE6.symm z).y5 = z 4 := fun _ => rfl
  have e6 : ∀ z : E6, (toE6.symm z).y6 = z 5 := fun _ => rfl
  rw [contDiff_pi]
  intro i
  cases Fm <;> fin_cases i <;>
    simp [XplF, Xpl_fst, Xpl_snd, Xpl_thd, Phi_inv_F0, Phi_inv_F1, Phi_inv_F2, Phi_inv_F3,
      Phi1inv, Phi2inv, Phi3inv, e1, e2, e3, e4, e5, e6] <;>
    fun_prop

/-- the chart `(n, X) ↦ toE6 (chartF n X)` -/
noncomputable def npd6C (P : Params) (Fm : Fam) (p : E3 × E3) : E6 := toE6 (chartF P Fm p.1 p.2)

/-- the linear map `(n, X) ↦ X` into `Fin 3 → ℝ` -/
noncomputable def npd6Lsnd : E3 × E3 →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi (fun i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E3 E3))

theorem npd6Lsnd_apply (p : E3 × E3) : npd6Lsnd p = fun i => p.2 i := rfl

theorem npd6_fderiv_Xf_C (P : Params) (Fm : Fam) (p w : E3 × E3) :
    fderiv ℝ (fun z : E6 => XplF P Fm (toE6.symm z)) (npd6C P Fm p) (fderiv ℝ (npd6C P Fm) p w) =
      fun i => w.2 i := by
  have hC : DifferentiableAt ℝ (npd6C P Fm) p := ((npd6_contDiff_chartE6 P Fm).differentiable (by simp)) p
  have hX : DifferentiableAt ℝ (fun z : E6 => XplF P Fm (toE6.symm z)) (npd6C P Fm p) :=
    ((npd6_contDiff_Xf P Fm).differentiable (by simp)) _
  have hcomp : (fun z : E6 => XplF P Fm (toE6.symm z)) ∘ (npd6C P Fm) = npd6Lsnd := by
    funext q; funext i
    simp only [Function.comp, npd6C, Equiv.symm_apply_apply, npd6_XplF_chartF, npd6Lsnd_apply]
  have h1 := fderiv_comp p hX hC
  rw [hcomp, npd6Lsnd.fderiv] at h1
  have := congrArg (fun L => L w) h1
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [← this]; rfl

theorem npd6_monoVal (P : Params) (Fm : Fam) (p u v : E3 × E3) :
    monoVal (XplF P Fm) (chartF P Fm p.1 p.2) (fderiv ℝ (npd6C P Fm) p u) (fderiv ℝ (npd6C P Fm) p v) =
      dotProduct (fun i => p.2 i) (crossProduct (fun i => u.2 i) (fun i => v.2 i)) / ‖p.2‖ ^ 3 := by
  unfold monoVal
  have e : toE6 (chartF P Fm p.1 p.2) = npd6C P Fm p := rfl
  simp only [e, Function.comp_def]
  rw [npd6_fderiv_Xf_C, npd6_fderiv_Xf_C]
  have hX : XplF P Fm (chartF P Fm p.1 p.2) = fun i => p.2 i := funext (npd6_XplF_chartF P Fm p.1 p.2)
  rw [hX]
  congr 2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [dotProduct, Fin.sum_univ_three, sq]

theorem npd6_chartF_mem_Hcirc (P : Params) (Fm : Fam) (n X : E3) (h0 : 0 < ‖X‖) (h1 : ‖X‖ < P.r1) :
    chartF P Fm n X ∈ Hcirc := by
  rw [← rmin_pos_iff P.L2_pos P.L3_pos P.LT_pos, npd_rmin_chartF P Fm n X h1]
  exact h0

/-- the pull-back of `G` by the chart -/
noncomputable def npd6G' (P : Params) (Fm : Fam) (G : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ) (p : E3 × E3) :
    (E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ :=
  (G (npd6C P Fm p)).compContinuousLinearMap (fderiv ℝ (npd6C P Fm) p)

theorem npd6_contDiff_G' (P : Params) (Fm : Fam) {G : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (npd6G' P Fm G) := by
  have hC := npd6_contDiff_chartE6 P Fm
  have hdC : ContDiff ℝ ∞ (fderiv ℝ (npd6C P Fm)) := hC.fderiv_right (by simp)
  have h := ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (E := E3 × E3) (F := E6)
    (G := ℝ) (ι := Fin 2) ∞).comp hdC).clm_apply (hG.comp hC)
  exact h

theorem npd6_G'_apply (P : Params) {F' : Form2} (Fm : Fam) {G : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ}
    (hGF : ∀ y (hy : y ∈ Hcirc), rPlane P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ y < P.r1 →
      ∀ u v : E6, F'.val ⟨y, hy⟩ ![u, v] = G (toE6 y) ![u, v] - 2 * P.gs * monoVal (XplF P Fm) y u v)
    (p : E3 × E3) (h0 : 0 < ‖p.2‖) (h1 : ‖p.2‖ < P.r1) (u v : E3 × E3) :
    npd6G' P Fm G p ![u, v] = formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (npd6C P Fm) p u) (fderiv ℝ (npd6C P Fm) p v) +
      2 * P.gs * (dotProduct (fun i => p.2 i) (crossProduct (fun i => u.2 i) (fun i => v.2 i)) / ‖p.2‖ ^ 3) := by
  have hy := npd6_chartF_mem_Hcirc P Fm p.1 p.2 h0 h1
  have hr : rPlane P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ (chartF P Fm p.1 p.2) < P.r1 := by
    rw [npd_rPlane_chartF]; exact h1
  have := hGF _ hy hr (fderiv ℝ (npd6C P Fm) p u) (fderiv ℝ (npd6C P Fm) p v)
  rw [← npd6_monoVal P Fm p u v]
  simp only [formAt, dif_pos hy, this]
  have e : toE6 (chartF P Fm p.1 p.2) = npd6C P Fm p := rfl
  rw [e]
  simp only [npd6G', ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have e2 : (⇑(fderiv ℝ (npd6C P Fm) p) ∘ ![u, v]) = ![fderiv ℝ (npd6C P Fm) p u, fderiv ℝ (npd6C P Fm) p v] := by
    funext i; fin_cases i <;> rfl
  rw [e2]; ring

/-- the pull-back of the flat coefficient field of `F'` by the chart -/
noncomputable def npd6W1 (P : Params) (Fm : Fam) (F' : Form2) (p : E3 × E3) : (E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ :=
  (engineA_flat F' (npd6C P Fm p)).compContinuousLinearMap (fderiv ℝ (npd6C P Fm) p)

/-- the pull-back of the solid angle form by `(n, X) ↦ X` -/
noncomputable def npd6OmT : E3 × E3 → (E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ := fun p =>
  (Flux.solidForm (fun _ => 1) (npd6Lsnd p)).compContinuousLinearMap npd6Lsnd

theorem npd6OmT_apply (p u v : E3 × E3) :
    npd6OmT p ![u, v] = dotProduct (fun i => p.2 i) (crossProduct (fun i => u.2 i) (fun i => v.2 i)) / ‖p.2‖ ^ 3 := by
  simp only [npd6OmT, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have e2 : (⇑npd6Lsnd ∘ ![u, v]) = ![npd6Lsnd u, npd6Lsnd v] := by
    funext i; fin_cases i <;> rfl
  rw [e2, Flux.solidForm_apply]
  have : Flux.euc3 (npd6Lsnd p) = ‖p.2‖ := Flux.fsa_euc3_eq_norm p.2
  rw [this]
  simp [npd6Lsnd_apply]

theorem npd6W1_apply (P : Params) (Fm : Fam) (F' : Form2) (p u v : E3 × E3) :
    npd6W1 P Fm F' p ![u, v] = formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (npd6C P Fm) p u) (fderiv ℝ (npd6C P Fm) p v) := by
  simp only [npd6W1, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have e2 : (⇑(fderiv ℝ (npd6C P Fm) p) ∘ ![u, v]) = ![fderiv ℝ (npd6C P Fm) p u, fderiv ℝ (npd6C P Fm) p v] := by
    funext i; fin_cases i <;> rfl
  rw [e2, engineA_formAt_eq]
  rfl

theorem npd6_alt_ext {a b : (E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ} (h : ∀ u v, a ![u, v] = b ![u, v]) : a = b := by
  ext w
  have : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  rw [this]; exact h _ _

theorem npd6_closed_punct (P : Params) {F' : Form2} (Fm : Fam) {G : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ}
    (hcl : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F' = 0)
    (hGF : ∀ y (hy : y ∈ Hcirc), rPlane P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ y < P.r1 →
      ∀ u v : E6, F'.val ⟨y, hy⟩ ![u, v] = G (toE6 y) ![u, v] - 2 * P.gs * monoVal (XplF P Fm) y u v)
    (p : E3 × E3) (h0 : 0 < ‖p.2‖) (h1 : ‖p.2‖ < P.r1) :
    extDeriv (npd6G' P Fm G) p = 0 := by
  have hz : npd6C P Fm p ∈ engineA_U6 := by
    show toE6.symm (npd6C P Fm p) ∈ Hcirc
    have := npd6_chartF_mem_Hcirc P Fm p.1 p.2 h0 h1
    simpa [npd6C] using this
  have hflat : ContDiffAt ℝ ∞ (engineA_flat F') (npd6C P Fm p) :=
    (engineA_flat_contDiffOn F').contDiffAt (engineA_isOpen_U6.mem_nhds hz)
  have hC := npd6_contDiff_chartE6 P Fm
  have hdC : ContDiff ℝ ∞ (fderiv ℝ (npd6C P Fm)) := hC.fderiv_right (by simp)
  have hCLM := (ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (E := E3 × E3) (F := E6)
    (G := ℝ) (ι := Fin 2) ∞)
  have hW1 : DifferentiableAt ℝ (npd6W1 P Fm F') p :=
    ((hCLM.comp hdC).contDiffAt.clm_apply (hflat.comp p hC.contDiffAt)).differentiableAt (by simp)
  have hW1c : extDeriv (npd6W1 P Fm F') p = 0 := by
    have := _root_.extDeriv_pullback (f := npd6C P Fm) (x := p) (hflat.differentiableAt (by simp)) hC.contDiffAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
    have e := engineA_flat_closed hcl _ hz
    simp only [e] at this
    refine this.trans ?_
    ext; simp
  have hOm : extDeriv npd6OmT p = 0 := by
    have hne : npd6Lsnd p ≠ 0 := by
      intro h
      have : p.2 = 0 := by
        ext i; have := congrFun h i; simpa [npd6Lsnd_apply] using this
      rw [this] at h0; simp at h0
    have hdiff : DifferentiableAt ℝ (Flux.solidForm (fun _ => 1)) (npd6Lsnd p) :=
      (Flux.contDiffAt_solidForm (contDiff_const) hne).differentiableAt (by simp)
    have := ContinuousLinearMap.extDeriv_pullback_eq_zero npd6Lsnd hdiff (by
      rw [Flux.extDeriv_solidForm contDiff_const (Or.inl hne)]; simp)
    exact this
  have hOmd : DifferentiableAt ℝ npd6OmT p := by
    have hne : npd6Lsnd p ≠ 0 := by
      intro h
      have : p.2 = 0 := by
        ext i; have := congrFun h i; simpa [npd6Lsnd_apply] using this
      rw [this] at h0; simp at h0
    exact TauCeti.differentiableAt_pullback_continuousLinearMap npd6Lsnd
      ((Flux.contDiffAt_solidForm (contDiff_const) hne).differentiableAt (by simp))
  have hev : npd6G' P Fm G =ᶠ[nhds p] fun q => npd6W1 P Fm F' q + (2 * P.gs) • npd6OmT q := by
    have hopen : IsOpen ({q : E3 × E3 | 0 < ‖q.2‖} ∩ {q : E3 × E3 | ‖q.2‖ < P.r1}) :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with q hq
    apply npd6_alt_ext
    intro u v
    rw [npd6_G'_apply P Fm hGF q hq.1 hq.2 u v]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, npd6W1_apply, npd6OmT_apply,
      smul_eq_mul]
  have hadd := extDeriv_fun_add (ω₁ := npd6W1 P Fm F') (ω₂ := fun q => (2 * P.gs) • npd6OmT q) hW1
    (hOmd.const_smul (2 * P.gs))
  have hsm : extDeriv (fun q => (2 * P.gs) • npd6OmT q) p = (2 * P.gs) • extDeriv npd6OmT p :=
    extDeriv_smul (2 * P.gs) npd6OmT
  rw [Filter.EventuallyEq.extDeriv_eq hev, hadd, hsm, hW1c, hOm]
  simp

/-- the reflection `(n, X) ↦ (n, -X)` as a continuous linear map -/
noncomputable def npd6Sg : E3 × E3 →L[ℝ] E3 × E3 :=
  (ContinuousLinearMap.fst ℝ E3 E3).prod (-(ContinuousLinearMap.snd ℝ E3 E3))

theorem npd6Sg_apply (p : E3 × E3) : npd6Sg p = (p.1, -p.2) := rfl

theorem npd6_solid_neg (p u v : E3 × E3) :
    dotProduct (fun i => (-p.2) i) (crossProduct (fun i => (-u.2) i) (fun i => (-v.2) i)) / ‖-p.2‖ ^ 3 =
      - (dotProduct (fun i => p.2 i) (crossProduct (fun i => u.2 i) (fun i => v.2 i)) / ‖p.2‖ ^ 3) := by
  have e : ∀ q : E3, (fun i => (-q) i) = -(fun i => q i) := fun q => by funext i; simp
  rw [e, e, e]
  simp only [map_neg, LinearMap.neg_apply, neg_neg, neg_dotProduct, norm_neg, neg_div]

/-- Equivariance of `F'` under an element of `Π̂` of weight `-1`, in coordinates. -/
theorem npd6_formAt_refl {F' : Form2} (heq : FormEquivariant F') (g : Pihat) (hw : wPihat g = -1)
    {A : E6 →L[ℝ] E6} (hd : ∀ (y : HcircOpens) (v : E6), mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat g) y v = A v)
    (y : H) (hy : y ∈ Hcirc) (a b : E6) :
    formAt F' (g.1 y) (A a) (A b) = - formAt F' y a b := by
  have h := heq g ⟨y, hy⟩ ![a, b]
  have hgy : g.1 y ∈ Hcirc := (Pihat_mem_Hcirc_iff g.2 y).1 hy
  have e1 : (fun i => mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat g) ⟨y, hy⟩ (![a, b] i)) = ![A a, A b] := by
    funext i; fin_cases i
    · exact hd _ a
    · exact hd _ b
  rw [e1, hw] at h
  have h2 : F'.val ⟨g.1 y, hgy⟩ ![A a, A b] = ((((-1 : ℤˣ) : ℤ) : ℝ)) * F'.val ⟨y, hy⟩ ![a, b] := h
  simp only [formAt, dif_pos hy, dif_pos hgy]
  simpa using h2

theorem npd6_odd_punct (P : Params) {F' : Form2} (Fm : Fam) {G : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ}
    (heq : FormEquivariant F')
    (hGF : ∀ y (hy : y ∈ Hcirc), rPlane P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ y < P.r1 →
      ∀ u v : E6, F'.val ⟨y, hy⟩ ![u, v] = G (toE6 y) ![u, v] - 2 * P.gs * monoVal (XplF P Fm) y u v)
    (g : Pihat) (hw : wPihat g = -1) (hg : ∀ n X : E3, g.1 (chartF P Fm n X) = chartF P Fm n (-X))
    (p : E3 × E3) (h0 : 0 < ‖p.2‖) (h1 : ‖p.2‖ < P.r1) (u v : E3 × E3) :
    npd6G' P Fm G (p.1, -p.2) ![(u.1, -u.2), (v.1, -v.2)] = - npd6G' P Fm G p ![u, v] := by
  obtain ⟨A, b, hz, hd⟩ := actPihat_mfderiv g
  have hC : ∀ q : E3 × E3, npd6C P Fm (q.1, -q.2) = A (npd6C P Fm q) + b := by
    intro q
    show toE6 (chartF P Fm q.1 (-q.2)) = _
    rw [← hg, hz]; rfl
  have hCd := (npd6_contDiff_chartE6 P Fm).differentiable (by simp)
  have hfd : ∀ w : E3 × E3, fderiv ℝ (npd6C P Fm) (p.1, -p.2) (npd6Sg w) = A (fderiv ℝ (npd6C P Fm) p w) := by
    intro w
    have e1 : (npd6C P Fm) ∘ (npd6Sg) = fun q => A (npd6C P Fm q) + b := by
      funext q; exact hC q
    have hs : DifferentiableAt ℝ (npd6C P Fm) (npd6Sg p) := hCd _
    have h1' := fderiv_comp p hs npd6Sg.differentiableAt
    have h2' : fderiv ℝ (fun q => A (npd6C P Fm q) + b) p = A.comp (fderiv ℝ (npd6C P Fm) p) := by
      have : HasFDerivAt (fun q => A (npd6C P Fm q) + b) (A.comp (fderiv ℝ (npd6C P Fm) p)) p :=
        (A.hasFDerivAt.comp p (hCd p).hasFDerivAt).add_const b
      exact this.fderiv
    rw [e1, h2', npd6Sg.fderiv] at h1'
    have := congrArg (fun L => L w) h1'
    simp only [ContinuousLinearMap.comp_apply] at this
    exact this.symm
  have hy := npd6_chartF_mem_Hcirc P Fm p.1 p.2 h0 h1
  have h0' : 0 < ‖(p.1, -p.2).2‖ := by simpa using h0
  have h1' : ‖(p.1, -p.2).2‖ < P.r1 := by simpa using h1
  rw [npd6_G'_apply P Fm hGF (p.1, -p.2) h0' h1' _ _, npd6_G'_apply P Fm hGF p h0 h1 u v]
  have e2 : (u.1, -u.2) = npd6Sg u := rfl
  have e3 : (v.1, -v.2) = npd6Sg v := rfl
  rw [e2, e3, hfd, hfd]
  have e4 : chartF P Fm (p.1, -p.2).1 (p.1, -p.2).2 = g.1 (chartF P Fm p.1 p.2) := (hg _ _).symm
  rw [e4, npd6_formAt_refl heq g hw hd _ hy]
  have := npd6_solid_neg p u v
  simp only [npd6Sg_apply]
  rw [this]; ring

/-- a continuous function vanishing on the punctured region vanishes on the plane `X = 0` too -/
theorem npd6_extend {β : Type*} [TopologicalSpace β] [T2Space β] [Zero β] (Ψ : E3 × E3 → β) (hΨ : Continuous Ψ)
    {r : ℝ} (hr : 0 < r) (h : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < r → Ψ p = 0) :
    ∀ p : E3 × E3, ‖p.2‖ < r → Ψ p = 0 := by
  intro p hp
  by_cases hp0 : p.2 = 0
  · set e : E3 := EuclideanSpace.single 0 1 with he
    have hen : ‖e‖ = 1 := by simp [he]
    have hcont : Continuous fun ε : ℝ => Ψ (p.1, ε • e) :=
      hΨ.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
    have h1 : Filter.Tendsto (fun ε : ℝ => Ψ (p.1, ε • e)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Ψ p)) := by
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hz : (p.1, (0 : ℝ) • e) = p := Prod.ext rfl (by simp [hp0])
      rw [hz] at this
      exact this
    have h2 : Filter.Tendsto (fun ε : ℝ => Ψ (p.1, ε • e)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      have : Set.Ioo (0 : ℝ) r ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hr
      filter_upwards [this] with ε hε
      symm
      apply h
      · simp [norm_smul, hen, abs_of_pos hε.1, hε.1]
      · simp [norm_smul, hen, abs_of_pos hε.1, hε.2]
    exact tendsto_nhds_unique h1 h2
  · exact h p (norm_pos_iff.2 hp0) hp

theorem npd6_model (P : Params) {F' : Form2} (Fm : Fam) {G : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ} (hG : ContDiff ℝ ∞ G)
    (hcl : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F' = 0) (heq : FormEquivariant F')
    (hGF : ∀ y (hy : y ∈ Hcirc), rPlane P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ y < P.r1 →
      ∀ u v : E6, F'.val ⟨y, hy⟩ ![u, v] = G (toE6 y) ![u, v] - 2 * P.gs * monoVal (XplF P Fm) y u v)
    (g : Pihat) (hw : wPihat g = -1) (hg : ∀ n X : E3, g.1 (chartF P Fm n X) = chartF P Fm n (-X)) :
    ∃ A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ), ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1} ∧
      (∀ n X, A (n, X) (0, X) = 0) ∧
      (∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ A p u v - fderiv ℝ A p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (npd6C P Fm) p u) (fderiv ℝ (npd6C P Fm) p v) +
            2 * P.gs * (dotProduct (fun i => p.2 i) (crossProduct (fun i => u.2 i) (fun i => v.2 i)) / ‖p.2‖ ^ 3)) ∧
      (∀ n X : E3, ∀ w : E3 × E3, ‖X‖ < P.r1 → A (n, -X) (w.1, -w.2) = - A (n, X) w) := by
  have hG' := npd6_contDiff_G' P Fm hG
  have hr : 0 < P.r1 := P.r1_pos
  have hcl' : ∀ p ∈ NPD6.sBall E3 E3 P.r1, extDeriv (npd6G' P Fm G) p = 0 := by
    have hc : Continuous (extDeriv (npd6G' P Fm G)) := by
      have : extDeriv (npd6G' P Fm G) = fun p => ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E3 × E3) ℝ
          (fderiv ℝ (npd6G' P Fm G) p) := rfl
      rw [this]
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E3 × E3) ℝ).continuous.comp
        (hG'.continuous_fderiv (by simp))
    exact npd6_extend _ hc hr (fun p h0 h1 => npd6_closed_punct P Fm hcl hGF p h0 h1)
  have hodd' : ∀ p ∈ NPD6.sBall E3 E3 P.r1, ∀ w z : E3 × E3,
      npd6G' P Fm G (p.1, -p.2) ![(w.1, -w.2), (z.1, -z.2)] = - npd6G' P Fm G p ![w, z] := by
    intro p hp w z
    have hc : Continuous fun q : E3 × E3 => npd6G' P Fm G (q.1, -q.2) ![(w.1, -w.2), (z.1, -z.2)] +
        npd6G' P Fm G q ![w, z] := by
      have h1 := (ContinuousAlternatingMap.apply ℝ (E3 × E3) ℝ ![(w.1, -w.2), (z.1, -z.2)]).continuous
      have h2 := (ContinuousAlternatingMap.apply ℝ (E3 × E3) ℝ ![w, z]).continuous
      exact (h1.comp (hG'.continuous.comp (continuous_fst.prodMk continuous_snd.neg))).add
        (h2.comp hG'.continuous)
    have := npd6_extend _ hc hr (fun q h0 h1 => by
      simp only [npd6_odd_punct P Fm heq hGF g hw hg q h0 h1 w z]; ring) p hp
    linarith
  refine ⟨NPD6.primA (npd6G' P Fm G), NPD6.primA_contDiffOn hG' _, fun n X => ?_, ?_, ?_⟩
  · exact NPD6.primA_radial hG' (n, X)
  · intro p h0 h1 u v
    rw [NPD6.primA_deriv hG' hcl' hodd' p h1 u v, npd6_G'_apply P Fm hGF p h0 h1 u v]
  · intro n X w hX
    exact NPD6.primA_odd hG' hodd' (n, X) hX w

/-- `Φ_F π Φ_F⁻¹ ∈ Π̂` for `π ∈ Π̂` (copy of `nearPlane_phiConj_mem`, needed before `NearPlaneDoubled1`). -/
theorem npd6_phiConj_mem {π : Equiv.Perm H} (hπ : π ∈ Pihat) (F : Fam) :
    Phi F * π * (Phi F)⁻¹ ∈ Pihat := by
  cases F
  · simpa [Phi] using hπ
  · exact (Phi3_normalises.2.2 π hπ).1
  · exact (Phi1_normalises.2.2 π hπ).1
  · exact (Phi2_normalises.2.2 π hπ).1

/-- `Φ_F⁻¹ π Φ_F ∈ Π` for `π ∈ Π`. -/
theorem npd6_phiConj_mem_Pi {π : Equiv.Perm H} (hπ : π ∈ Pi) (F : Fam) :
    (Phi F)⁻¹ * π * Phi F ∈ Pi := by
  cases F
  · simpa [Phi] using hπ
  · exact (Phi3_normalises.2.1 π hπ).2
  · exact (Phi1_normalises.2.1 π hπ).2
  · exact (Phi2_normalises.2.1 π hπ).2

/-- The reflection in the base plane of `Fm` (copy of `exists_reflection`, which lives downstream). -/
theorem npd6_reflection (P : Params) (Fm : Fam) :
    ∃ g : Pihat, wPihat g = -1 ∧ ∀ n X : E3, g.1 (chartF P Fm n X) = chartF P Fm n (-X) := by
  have hmem : Phi Fm * sigma * (Phi Fm)⁻¹ ∈ Pihat := npd6_phiConj_mem sigmaHat.2 Fm
  refine ⟨⟨_, hmem⟩, ?_, fun n X => ?_⟩
  · have hn : Phi Fm * sigma * (Phi Fm)⁻¹ ∉ Pi := by
      intro h
      apply sigma_not_mem_Pi
      have := npd6_phiConj_mem_Pi h Fm
      simpa [mul_assoc] using this
    simp [wPihat, hn]
  · show (Phi Fm * sigma * (Phi Fm)⁻¹) (Phi Fm _) = Phi Fm _
    have h1 : ∀ y : H, (Phi Fm)⁻¹ (Phi Fm y) = y := fun y => by simp
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, sigma_prodChart]
    congr 1
    simp [neg_div]

end EinsteinSmallDiameter.Construction.PrequantumCert
