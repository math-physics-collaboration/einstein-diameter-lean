import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesGAux2
import EinsteinSmallDiameter.Approx.CurvatureEquiv

/-!
# `exists_gaugeExt`: helper file 3: transport of `gaugeG` under `Π̂`-compatible maps (lemmas NG4, NG5)

`I.F` is `Π̂`-equivariant with the character `w` (`curvF_equivariant`, `eta_equivariant`: `η²⁴`, `η³⁵` are multiplied by
`w` by every element of `Π̂`, in particular by the reflection `σ̂`, `w = -1`, and by `Π`, `w = 1`). Hence `chartF^*I.F`
transforms with `w` under any map `T` of `NX` with `chartF ∘ T = h ∘ chartF`, `h ∈ Π̂`, and `Ω` transforms with the
same sign when `T` is the reflection or the stabiliser rotation. `gaugeG = chartF^*I.F + 2g_sΩ` on the punctured wide tube;
`X = 0` by continuity.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs AHEndModel

/-- `I.F` is `Π̂`-equivariant (`F = curvF - 2(a'η²⁴ + b'η³⁵)`, all three equivariant with the same character). -/
theorem ngC_F_equivariant (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (a b : ℝ) (hab : CurvAB I a b) :
    FormEquivariant I.F := by
  obtain ⟨ω24, ω35, h24, h35, -, -, hFeq⟩ := hab
  obtain ⟨e24, e35, -, -⟩ := eta_equivariant h24 h35
  have h := formEquivariant_lin3 (curvF_equivariant I.P h23) e24 e35 (1 : ℝ)
    (-(2 * (2 * Real.pi * I.P.gs * a))) (-(2 * (2 * Real.pi * I.P.gs * b)))
  have e : I.F = (1 : ℝ) • curvF I.P + (-(2 * (2 * Real.pi * I.P.gs * a))) • ω24 +
      (-(2 * (2 * Real.pi * I.P.gs * b))) • ω35 := by
    rw [hFeq]; module
  rw [e]; exact h

/-- Equivariance of `formAt` with a general weight. -/
theorem ngC_formAt_equiv {F' : Form2} (heq : FormEquivariant F') (g : Pihat)
    {A : E6 →L[ℝ] E6} (hd : ∀ (y : HcircOpens) (v : E6), mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat g) y v = A v)
    (y : H) (hy : y ∈ Hcirc) (a b : E6) :
    formAt F' (g.1 y) (A a) (A b) = ((wPihat g : ℤ) : ℝ) * formAt F' y a b := by
  have h := heq g ⟨y, hy⟩ ![a, b]
  have hgy : g.1 y ∈ Hcirc := (Pihat_mem_Hcirc_iff g.2 y).1 hy
  have e1 : (fun i => mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat g) ⟨y, hy⟩ (![a, b] i)) = ![A a, A b] := by
    funext i; fin_cases i
    · exact hd _ a
    · exact hd _ b
  rw [e1] at h
  have h2 : F'.val ⟨g.1 y, hgy⟩ ![A a, A b] = ((wPihat g : ℤ) : ℝ) * F'.val ⟨y, hy⟩ ![a, b] := h
  simp only [formAt, dif_pos hy, dif_pos hgy]
  exact h2

/-- **Transport.** For a differentiable map `T` of `NX` with `chartF ∘ T = h ∘ chartF` (`h ∈ Π̂`), preserving `|X|`, with
`T^*Ω = c Ω` and `c = w(h)`: `T^*gaugeG = c · gaugeG` on `0 < |X| < 3L_T/8`, evaluated on a pair of vectors. -/
theorem ngC_transport (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (Fm : Fam) (a b : ℝ) (hab : CurvAB I a b)
    (T : NX → NX) (h : Pihat) (c : ℝ) (hc : ((wPihat h : ℤ) : ℝ) = c) (hT : Differentiable ℝ T)
    (hchart : ∀ p : NX, chartF I.P Fm (T p).1 (T p).2 = h.1 (chartF I.P Fm p.1 p.2))
    (hnorm : ∀ p : NX, ‖(T p).2‖ = ‖p.2‖)
    (hΩ : ∀ p u v : NX, solidAngleT (T p) (fderiv ℝ T p u) (fderiv ℝ T p v) = c * solidAngleT p u v)
    (p : NX) (h0 : 0 < ‖p.2‖) (h1 : ‖p.2‖ < 3 * I.P.LT / 8) (u v : NX) :
    gaugeG I.P Fm a b (T p) ![fderiv ℝ T p u, fderiv ℝ T p v] = c * gaugeG I.P Fm a b p ![u, v] := by
  obtain ⟨A, b0, hz, hd⟩ := actPihat_mfderiv h
  have hC : ∀ q : NX, npd6C I.P Fm (T q) = A (npd6C I.P Fm q) + b0 := by
    intro q
    show toE6 (chartF I.P Fm (T q).1 (T q).2) = _
    rw [hchart, hz]; rfl
  have hCd := (npd6_contDiff_chartE6 I.P Fm).differentiable (by simp)
  have hfd : ∀ w : NX, fderiv ℝ (npd6C I.P Fm) (T p) (fderiv ℝ T p w) = A (fderiv ℝ (npd6C I.P Fm) p w) := by
    intro w
    have e1 : (npd6C I.P Fm) ∘ T = fun q => A (npd6C I.P Fm q) + b0 := by
      funext q; exact hC q
    have hs : DifferentiableAt ℝ (npd6C I.P Fm) (T p) := hCd _
    have h1' := fderiv_comp p hs (hT p)
    have h2' : fderiv ℝ (fun q => A (npd6C I.P Fm q) + b0) p = A.comp (fderiv ℝ (npd6C I.P Fm) p) := by
      have : HasFDerivAt (fun q => A (npd6C I.P Fm q) + b0) (A.comp (fderiv ℝ (npd6C I.P Fm) p)) p :=
        (A.hasFDerivAt.comp p (hCd p).hasFDerivAt).add_const b0
      exact this.fderiv
    rw [e1, h2'] at h1'
    have := congrArg (fun L => L w) h1'
    simp only [ContinuousLinearMap.comp_apply] at this
    exact this.symm
  have hy := ngB_mem_Hcirc I.P Fm p.1 p.2 h0 h1
  have h0' : 0 < ‖(T p).2‖ := by rw [hnorm]; exact h0
  have h1' : ‖(T p).2‖ < 3 * I.P.LT / 8 := by rw [hnorm]; exact h1
  rw [ngB_formula I h23 Fm a b hab (T p) h0' h1', ngB_formula I h23 Fm a b hab p h0 h1 u v, hfd, hfd, hchart,
    ngC_formAt_equiv (ngC_F_equivariant I h23 a b hab) h hd _ hy, hc, hΩ]
  ring

/-- A form-valued function continuous on the tube and zero on the punctured tube is zero on the tube. -/
theorem ngC_extend (Ψ : NX → NX [⋀^Fin 2]→L[ℝ] ℝ) {r : ℝ} (hr : 0 < r)
    (hΨ : ContinuousOn Ψ {p : NX | ‖p.2‖ < r}) (h : ∀ p : NX, 0 < ‖p.2‖ → ‖p.2‖ < r → Ψ p = 0) :
    ∀ p : NX, ‖p.2‖ < r → Ψ p = 0 := by
  intro p hp
  by_cases hp0 : p.2 = 0
  · set e : E3 := EuclideanSpace.single 0 1 with he
    have hen : ‖e‖ = 1 := by simp [he]
    have hopen : IsOpen {p : NX | ‖p.2‖ < r} := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
    have hz : (p.1, (0 : ℝ) • e) = p := Prod.ext rfl (by simp [hp0])
    have hca : ContinuousAt Ψ (p.1, (0 : ℝ) • e) := by
      rw [hz]; exact hΨ.continuousAt (hopen.mem_nhds hp)
    have hf : ContinuousAt (fun ε : ℝ => ((p.1, ε • e) : NX)) 0 :=
      (continuous_const.prodMk (continuous_id.smul continuous_const)).continuousAt
    have hcont : ContinuousAt (fun ε : ℝ => Ψ (p.1, ε • e)) 0 := hca.comp (f := fun ε : ℝ => ((p.1, ε • e) : NX)) hf
    have h1 : Filter.Tendsto (fun ε : ℝ => Ψ (p.1, ε • e)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Ψ p)) := by
      have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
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

/-- **Invariance on the whole tube.** Same hypotheses as `ngC_transport` with `T` smooth: the pulled-back form
`(gaugeG ∘ T) ∘ dT` equals `c • gaugeG` on `|X| < 3L_T/8` (the point `X = 0` by continuity). -/
theorem ngC_invariance (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (Fm : Fam) (a b : ℝ) (hab : CurvAB I a b)
    (T : NX → NX) (h : Pihat) (c : ℝ) (hc : ((wPihat h : ℤ) : ℝ) = c) (hT : ContDiff ℝ ∞ T)
    (hchart : ∀ p : NX, chartF I.P Fm (T p).1 (T p).2 = h.1 (chartF I.P Fm p.1 p.2))
    (hnorm : ∀ p : NX, ‖(T p).2‖ = ‖p.2‖)
    (hΩ : ∀ p u v : NX, solidAngleT (T p) (fderiv ℝ T p u) (fderiv ℝ T p v) = c * solidAngleT p u v)
    (p : NX) (hp : ‖p.2‖ < 3 * I.P.LT / 8) :
    (gaugeG I.P Fm a b (T p)).compContinuousLinearMap (fderiv ℝ T p) = c • gaugeG I.P Fm a b p := by
  have hr : 0 < 3 * I.P.LT / 8 := by have := I.P.LT_pos; positivity
  set Ψ : NX → NX [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    (gaugeG I.P Fm a b (T q)).compContinuousLinearMap (fderiv ℝ T q) - c • gaugeG I.P Fm a b q with hΨ
  have hmaps : Set.MapsTo T {q : NX | ‖q.2‖ < 3 * I.P.LT / 8} {q : NX | ‖q.2‖ < 3 * I.P.LT / 8} := by
    intro q hq
    show ‖(T q).2‖ < _
    rw [hnorm]; exact hq
  have hG : ContDiffOn ℝ ∞ (gaugeG I.P Fm a b) {q : NX | ‖q.2‖ < 3 * I.P.LT / 8} := fun q hq =>
    (ngA_smoothAt I.P h23 Fm a b q hq).contDiffWithinAt
  have hdT : ContDiff ℝ ∞ (fderiv ℝ T) := hT.fderiv_right (by simp)
  have hcl := (ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (E := NX) (F := NX)
    (G := ℝ) (ι := Fin 2) ∞)
  have hc1 : ContinuousOn (fun q : NX => (gaugeG I.P Fm a b (T q)).compContinuousLinearMap (fderiv ℝ T q))
      {q : NX | ‖q.2‖ < 3 * I.P.LT / 8} := by
    have h1 : ContinuousOn (fun q : NX => (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ T q) :
        (NX [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ))) {q : NX | ‖q.2‖ < 3 * I.P.LT / 8} :=
      (hcl.continuous.comp hdT.continuous).continuousOn
    have h2 : ContinuousOn (fun q : NX => gaugeG I.P Fm a b (T q)) {q : NX | ‖q.2‖ < 3 * I.P.LT / 8} :=
      hG.continuousOn.comp hT.continuous.continuousOn hmaps
    exact h1.clm_apply h2
  have hcont : ContinuousOn Ψ {q : NX | ‖q.2‖ < 3 * I.P.LT / 8} :=
    hc1.sub (hG.continuousOn.const_smul c)
  have h0 := ngC_extend Ψ hr hcont (fun q hq0 hq1 => by
    have : Ψ q = 0 := by
      refine sub_eq_zero.2 (npd6_alt_ext fun u v => ?_)
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      have e : (⇑(fderiv ℝ T q) ∘ ![u, v]) = ![fderiv ℝ T q u, fderiv ℝ T q v] := by
        funext i; fin_cases i <;> rfl
      rw [e]
      exact ngC_transport I h23 Fm a b hab T h c hc (hT.differentiable (by simp)) hchart hnorm hΩ q hq0 hq1 u v
    exact this) p hp
  exact sub_eq_zero.1 h0

end GaugeExtX
end Approx
end EinsteinSmallDiameter
