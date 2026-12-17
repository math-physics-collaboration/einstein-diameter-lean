import EinsteinSmallDiameter.Construction.NearPlaneDoubled1
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux1
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux3
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux4
import EinsteinSmallDiameter.Construction.PrequantumDoubling
import EinsteinSmallDiameter.Construction.Stabiliser

/-!
# Near-plane charts of the doubled bulk, part 2: the reflection and the sign `χ = +1`

Steps (3) and (4) of the plan of `nearPlaneData'_of_doubled`.
-/

open scoped ContDiff Manifold
open Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

/-- `Φ_F π Φ_F⁻¹ ∈ Π̂` for `π ∈ Π̂` (`Phi*_normalises`). -/
theorem nearPlane_phiConj_mem {π : Equiv.Perm H} (hπ : π ∈ Pihat) (F : Fam) :
    Phi F * π * (Phi F)⁻¹ ∈ Pihat := by
  cases F
  · simpa [Phi] using hπ
  · exact (Phi3_normalises.2.2 π hπ).1
  · exact (Phi1_normalises.2.2 π hπ).1
  · exact (Phi2_normalises.2.2 π hπ).1

/-- `Φ_F⁻¹ π Φ_F ∈ Π` for `π ∈ Π`. -/
theorem nearPlane_phiConj_mem_Pi {π : Equiv.Perm H} (hπ : π ∈ Pi) (F : Fam) :
    (Phi F)⁻¹ * π * Phi F ∈ Pi := by
  cases F
  · simpa [Phi] using hπ
  · exact (Phi3_normalises.2.1 π hπ).2
  · exact (Phi1_normalises.2.1 π hπ).2
  · exact (Phi2_normalises.2.1 π hπ).2

/-- The reflection in the base plane of `Fm` is an element of `Π̂ ∖ Π` (namely `Φ_F σ Φ_F⁻¹`; `σ` is
`(n, x) ↦ (n, −x)` in the product chart, `sigma_prodChart`, and `Φ_F` normalises `Π` and `Π̂`,
`Phi3_normalises` etc., so `Φ_F σ Φ_F⁻¹ ∈ Π̂ ∖ Π`). It is unique (the chart `chartF` is onto `H`). -/
theorem exists_reflection (P : Params) (Fm : Fam) :
    ∃ g : Pihat, wPihat g = -1 ∧ ∀ n X : E3, g.1 (chartF P Fm n X) = chartF P Fm n (-X) := by
  have hmem : Phi Fm * sigma * (Phi Fm)⁻¹ ∈ Pihat := nearPlane_phiConj_mem sigmaHat.2 Fm
  refine ⟨⟨_, hmem⟩, ?_, fun n X => ?_⟩
  · have hn : Phi Fm * sigma * (Phi Fm)⁻¹ ∉ Pi := by
      intro h
      apply sigma_not_mem_Pi
      have := nearPlane_phiConj_mem_Pi h Fm
      simpa [mul_assoc] using this
    simp [wPihat, hn]
  · show (Phi Fm * sigma * (Phi Fm)⁻¹) (Phi Fm _) = Phi Fm _
    have h1 : ∀ y : H, (Phi Fm)⁻¹ (Phi Fm y) = y := fun y => by simp
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, sigma_prodChart]
    congr 1
    simp [neg_div]


/-- The punctured tube `{0 < g_s|z|² < r₁} ⊂ ℝ³ × ℂ²` is preconnected (a product of `ℝ³` and a shell
`{a < |z|² < b}` of `ℂ² = ℝ⁴`, which is connected because `ℝ⁴ ∖ 0` is: image of `S³ × (a, b)`). -/
theorem tubeDom_isPreconnected (P : Params) : IsPreconnected (tubeDom P) := by
  exact npd_tubeDom_isPreconnected P

/-- **`lift` is the reflection-compatibility `lift(n, Jz) = σ̂ lift(n, z)`.** -/
def LiftSigma (P : Params) {F' : Form2} (D : BulkDatum P F') (lift : Fam → E3 × C2 → D.P) : Prop :=
  ∀ Fm (g : Pihat), (∀ n X : E3, g.1 (chartF P Fm n X) = chartF P Fm n (-X)) →
    ∀ q, q ∈ tubeDom P → lift Fm (q.1, Jq q.2) = D.lift g (lift Fm q)

/-- **Equivariance of the chart for the stabiliser** (`ν_invariant` in the chart; the sign `χ = +1`): for
`g ∈ Π_σ` and `L ∈ SU(2)` (a real-linear isometry of `ℂ²` commuting with `i` and `J`) covering `rho g`, the chart
satisfies `lift(coreN g n, L z) = lifted action of Φ_F g Φ_F⁻¹ on lift(n, z)` (no rotation constant). -/
def LiftPi (P : Params) {F' : Form2} (D : BulkDatum P F') (lift : Fam → E3 × C2 → D.P) : Prop :=
  ∀ Fm (g : coreGroup) (L : C2 →L[ℝ] C2), (∀ z, sqNorm (L z) = sqNorm z) →
    (∀ z, L (Complex.I • z) = Complex.I • L z) → (∀ z, L (Jq z) = Jq (L z)) →
    (∀ z, xh (L z) = Matrix.mulVec ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z)) →
    ∀ q, q ∈ tubeDom P → ∃ h : Pihat, h.1 = Phi Fm * g.1 * (Phi Fm)⁻¹ ∧
      lift Fm (coreN g.1 q.1, L q.2) = D.lift h (lift Fm q)

/-- **A chart system** (all the chart fields of `NearPlaneData'`, without `ν`). -/
structure ChartSystem (P : Params) {F' : Form2} (D : BulkDatum P F') extends PreChart P D where
  lift_sigma : LiftSigma P D lift
  lift_pi : LiftPi P D lift

theorem npd_isOpen_tubeDom (P : Params) : IsOpen (tubeDom P) := by
  have hc : Continuous (fun q : E3 × C2 => sqNorm q.2) := by
    unfold sqNorm
    fun_prop
  have h1 : IsOpen {q : E3 × C2 | 0 < sqNorm q.2} := isOpen_lt continuous_const hc
  have h2 : IsOpen {q : E3 × C2 | P.gs * sqNorm q.2 < P.r1} :=
    isOpen_lt (continuous_const.mul hc) continuous_const
  exact h1.inter h2

/-- derivative of a `C^∞` real function on `E3 × C2`, in terms of `mfderiv`, vanishes iff `fderiv` does. -/
theorem npd_const_near {V : Set (E3 × C2)} (hV : IsOpen V) {τ : E3 × C2 → ℝ}
    (hτ : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, ℝ) ∞ τ V)
    (hd : ∀ m ∈ V, ∀ v : E3 × C2, mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, ℝ) τ m v = 0) {m₁ : E3 × C2} (h1 : m₁ ∈ V) :
    ∃ ε > 0, Metric.ball m₁ ε ⊆ V ∧ ∀ q ∈ Metric.ball m₁ ε, τ q = τ m₁ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV m₁ h1
  refine ⟨ε, hε, hball, fun q hq => ?_⟩
  have hτ' : ContDiffOn ℝ ∞ τ V := contMDiffOn_iff_contDiffOn.1 hτ
  have hdiff : DifferentiableOn ℝ τ (Metric.ball m₁ ε) :=
    (hτ'.differentiableOn (by simp)).mono hball
  have hder : ∀ x ∈ Metric.ball m₁ ε, fderivWithin ℝ τ (Metric.ball m₁ ε) x = 0 := by
    intro x hx
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
    refine ContinuousLinearMap.ext fun v => ?_
    have := hd x (hball hx) v
    rw [mfderiv_eq_fderiv] at this
    exact this
  exact (convex_ball m₁ ε).is_const_of_fderivWithin_eq_zero hdiff hder hq (Metric.mem_ball_self hε)

/-- **Two charts with the same projection and the same connection differ by a constant rotation** over the connected
tube: `f, g : ℝ³ × ℂ² → P̃` smooth on `tubeDom`, `proj ∘ f = proj ∘ g`, `f^*θ̃ = g^*θ̃`; then `g = rot_c ∘ f`.
(Proof: `g q = rot_{c(q)} (f q)` by `fibre_orbit`; `c` is smooth modulo `2π` locally (local sections), `dc = 0` by
`θ_generator`, `θ_rot` and the equality of the pull-backs; `tubeDom_isPreconnected`.) -/
theorem charts_differ_by_rotation (P : Params) {F' : Form2} (D : BulkDatum P F')
    (f g : E3 × C2 → D.P)
    (hf : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ f (tubeDom P))
    (hg : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ g (tubeDom P))
    (hp : ∀ q, q ∈ tubeDom P → D.proj (g q) = D.proj (f q))
    (hθ : ∀ q, q ∈ tubeDom P → ∀ v : E3 × C2,
      D.θ.val (g q) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) g q v] =
        D.θ.val (f q) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) f q v]) :
    ∃ c : ℝ, ∀ q, q ∈ tubeDom P → g q = D.rot c (f q) := by
  classical
  have hgs : P.gs ≠ 0 := P.gs_pos.ne'
  let D0 := npdForget D
  have hS := npd_isOpen_tubeDom P
  rcases (tubeDom P).eq_empty_or_nonempty with hE | ⟨q0, hq0⟩
  · exact ⟨0, by simp [hE]⟩
  obtain ⟨c0, hc0⟩ := D.fibre_orbit (f q0) (g q0) (hp q0 hq0).symm
  have hloc : ∀ q1 ∈ tubeDom P, ∃ ε > 0, ∃ c : ℝ,
      ∀ q ∈ Metric.ball q1 ε, q ∈ tubeDom P ∧ g q = D.rot c (f q) := by
    intro q1 hq1
    obtain ⟨V, hVo, hq1V, hVS, τ, hτ, hτs⟩ := NPDiv.div_local D0 hgs hS (a := f) (b := g) hf hg
      (fun m hm => (hp m hm).symm) hq1
    have hd : ∀ m ∈ V, ∀ v : E3 × C2, mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, ℝ) τ m v = 0 := by
      intro m hm v
      have hb : ∀ᶠ m' in 𝓝 m, g m' = D.rot (τ m') (f m') := by
        filter_upwards [hVo.mem_nhds hm] with m' hm' using hτ m' hm'
      have h1 : D.θ.val (g m) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) g m v] =
          P.gs * (show ℝ from mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, ℝ) τ m v) +
            D.θ.val (f m) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) f m v] :=
        NPDT.theta_rot_comp D0 (a := f) (τ := τ) (m := m)
          (hf.contMDiffAt (hS.mem_nhds (hVS hm))) (hτs.contMDiffAt (hVo.mem_nhds hm)) (b := g) hb v
      have h2 := hθ m (hVS hm) v
      have h3 : P.gs * (show ℝ from mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, ℝ) τ m v) = 0 := by
        have := h1.symm.trans h2
        linarith
      exact (mul_eq_zero.1 h3).resolve_left hgs
    obtain ⟨ε, hε, hball, hc⟩ := npd_const_near hVo hτs hd hq1V
    exact ⟨ε, hε, τ q1, fun q hq => ⟨hVS (hball hq), by rw [hτ q (hball hq), hc q hq]; rfl⟩⟩
  -- the clopen argument
  let A : Set (E3 × C2) := {q | q ∈ tubeDom P ∧ g q = D.rot c0 (f q)}
  let B : Set (E3 × C2) := {q | q ∈ tubeDom P ∧ g q ≠ D.rot c0 (f q)}
  have hAo : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro q1 ⟨hq1, hq1g⟩
    obtain ⟨ε, hε, c, hc⟩ := hloc q1 hq1
    refine ⟨ε, hε, fun q hq => ?_⟩
    obtain ⟨hqS, hqg⟩ := hc q hq
    refine ⟨hqS, ?_⟩
    have h1 := (hc q1 (Metric.mem_ball_self hε)).2
    have h2 : D.rot c (f q1) = D.rot c0 (f q1) := h1.symm.trans hq1g
    obtain ⟨n, hn⟩ := NPDiv.rot_eq_iff D0 (q := f q1) h2
    rw [hqg, hn, D.rot_add]
    congr 1
    exact NPDiv.rot_int' D0 n _
  have hBo : IsOpen B := by
    have hcont : ContinuousOn (fun q => (g q, D.rot c0 (f q))) (tubeDom P) :=
      hg.continuousOn.prodMk ((D.rot_smooth c0).continuous.comp_continuousOn hf.continuousOn)
    have := hcont.isOpen_inter_preimage hS (isClosed_diagonal (X := D.P)).isOpen_compl
    convert this using 1
    ext q
    simp [B, Set.mem_diagonal_iff]
  have hsub : tubeDom P ⊆ A ∪ B := by
    intro q hq
    by_cases h : g q = D.rot c0 (f q)
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, h⟩
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro q ⟨-, h1⟩ ⟨-, h2⟩
    exact h2 h1
  have hAs : tubeDom P ⊆ A :=
    (npd_tubeDom_isPreconnected P).subset_left_of_subset_union hAo hBo hdis hsub
      ⟨q0, hq0, hq0, by rw [hc0]⟩
  exact ⟨c0, fun q hq => (hAs hq).2⟩

theorem npd_chartF_surj (P : Params) (Fm : Fam) (y : H) : ∃ n X : E3, chartF P Fm n X = y := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  set z := (Phi Fm)⁻¹ y with hz
  let n : E3 := WithLp.toLp 2 ![z.y1, z.y2, z.y3]
  let X : E3 := WithLp.toLp 2 ![P.L2 * z.y4, P.L3 * z.y5, P.LT * (z.y6 - z.y2 * z.y5 - z.y3 * z.y4)]
  refine ⟨n, X, ?_⟩
  have : prodChart (n 0) (n 1) (n 2) (X 0 / P.L2) (X 1 / P.L3) (X 2 / P.LT) = z := by
    ext <;> simp [prodChart, n, X] <;> field_simp <;> ring
  simp only [chartF, this, hz]
  simp

/-- `θ` under a lift of `Π̂`: `(lift g)^*θ = w(g) θ`, at a point. -/
theorem npd_theta_lift {P : Params} {F' : Form2} (D : BulkDatum P F') (g : Pihat) (p : D.P)
    (u : TangentSpace 𝓘(ℝ, E7) p) :
    D.θ.val (D.lift g p) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.lift g) p u] =
      ((wPihat g : ℤ) : ℝ) * D.θ.val p ![u] := by
  have h := congrArg (fun φ : TauCeti.SmoothForm 𝓘(ℝ, E7) D.P ℝ 1 => φ.val p ![u]) (D.lift_θ g)
  simp only [NearPlaneAux.mpb_one] at h
  rw [h]
  rfl

theorem npd_theta_rot {P : Params} {F' : Form2} (D : BulkDatum P F') (t : ℝ) (p : D.P)
    (u : TangentSpace 𝓘(ℝ, E7) p) :
    D.θ.val (D.rot t p) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.rot t) p u] = D.θ.val p ![u] := by
  have h := congrArg (fun φ : TauCeti.SmoothForm 𝓘(ℝ, E7) D.P ℝ 1 => φ.val p ![u]) (D.θ_rot t)
  simp only [NearPlaneAux.mpb_one] at h
  exact h

/-- the full reflection `(n, z) ↦ (n, J z)` on `E3 × C2`. -/
noncomputable def npdJf : E3 × C2 →L[ℝ] E3 × C2 := (ContinuousLinearMap.id ℝ E3).prodMap npdJl

theorem npdJf_apply (q : E3 × C2) : npdJf q = (q.1, Jq q.2) := rfl

theorem npd_Jf_maps (P : Params) {q : E3 × C2} (hq : q ∈ tubeDom P) : npdJf q ∈ tubeDom P := by
  rw [npdJf_apply]
  refine ⟨?_, ?_⟩
  · show 0 < sqNorm (Jq q.2); rw [npd_sqNorm_Jq0]; exact hq.1
  · show P.gs * sqNorm (Jq q.2) < P.r1; rw [npd_sqNorm_Jq0]; exact hq.2

theorem npd_sigma_rel (P : Params) {F' : Form2} (D : BulkDatum P F') (C : PreChart P D)
    (hodd : ∀ (Fm : Fam) (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 →
      C.A Fm (n, -X) (w.1, -w.2) = - C.A Fm (n, X) w)
    (Fm : Fam) (g0 : Pihat) (hw0 : wPihat g0 = -1)
    (hg0 : ∀ n X : E3, g0.1 (chartF P Fm n X) = chartF P Fm n (-X)) :
    ∃ c : ℝ, ∀ q, q ∈ tubeDom P → C.lift Fm (q.1, Jq q.2) = D.rot c (D.lift g0 (C.lift Fm q)) := by
  have hS := npd_isOpen_tubeDom P
  have hlift := C.lift_smooth Fm
  have hat : ∀ q ∈ tubeDom P, ContMDiffAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (C.lift Fm) q :=
    fun q hq => hlift.contMDiffAt (hS.mem_nhds hq)
  have hf : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (fun q => D.lift g0 (C.lift Fm q)) (tubeDom P) :=
    (D.lift_smooth g0).comp_contMDiffOn hlift
  have hg : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (fun q : E3 × C2 => C.lift Fm (q.1, Jq q.2)) (tubeDom P) :=
    hlift.comp npdJf.contMDiff.contMDiffOn (fun q hq => npd_Jf_maps P hq)
  refine charts_differ_by_rotation P D (fun q => D.lift g0 (C.lift Fm q))
    (fun q : E3 × C2 => C.lift Fm (q.1, Jq q.2)) hf hg ?_ ?_
  · intro q hq
    apply Subtype.ext
    have h1 := C.lift_proj Fm (npdJf q) (npd_Jf_maps P hq)
    have h2 := C.lift_proj Fm q hq
    show ((D.proj (C.lift Fm (npdJf q)) : HcircOpens) : H) = ((D.proj (D.lift g0 (C.lift Fm q)) : HcircOpens) : H)
    rw [h1, D.proj_lift, actPihat_apply_coe, h2, hg0]
    show chartF P Fm q.1 (P.gs • Xt (Jq q.2)) = chartF P Fm q.1 (-(P.gs • Xt q.2))
    rw [npd_Xt_J, smul_neg]
  · intro q hq v
    have hJc : ContMDiff 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E3 × C2) ∞ npdJf := npdJf.contMDiff
    have hJ : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E3 × C2) npdJf q :=
      (hJc q).mdifferentiableAt (by simp)
    have hJd : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E3 × C2) npdJf q v = npdJf v := by
      rw [mfderiv_eq_fderiv, npdJf.fderiv]; rfl
    have hL : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (C.lift Fm) (npdJf q) :=
      (hat _ (npd_Jf_maps P hq)).mdifferentiableAt (by simp)
    have hL' : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (C.lift Fm) q :=
      (hat _ hq).mdifferentiableAt (by simp)
    have hD : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.lift g0) (C.lift Fm q) :=
      ((D.lift_smooth g0) _).mdifferentiableAt (by simp)
    -- the left side
    have e1 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q : E3 × C2 => C.lift Fm (q.1, Jq q.2)) q v =
        mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (C.lift Fm) (npdJf q) (npdJf v) := by
      have := mfderiv_comp (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘(ℝ, E3 × C2)) (I'' := 𝓘(ℝ, E7)) q hL hJ
      have h2 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q : E3 × C2 => C.lift Fm (q.1, Jq q.2)) q v =
          mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (C.lift Fm) (npdJf q) (mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E3 × C2) npdJf q v) :=
        congrArg (fun L => L v) this
      rw [hJd] at h2
      exact h2
    have e2 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => D.lift g0 (C.lift Fm q)) q v =
        mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.lift g0) (C.lift Fm q) (mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (C.lift Fm) q v) := by
      have := mfderiv_comp (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E7)) q hD hL'
      exact congrArg (fun L => L v) this
    have L1 := C.lift_theta Fm (npdJf q) (npd_Jf_maps P hq) (npdJf v)
    have R1 := C.lift_theta Fm q hq v
    have hX : ‖P.gs • Xt q.2‖ < P.r1 := by
      rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg P.gs_pos.le]; exact hq.2
    have hodd' := hodd Fm q.1 (P.gs • Xt q.2) (v.1, P.gs • fderiv ℝ Xt q.2 v.2) hX
    show D.θ.val (C.lift Fm (q.1, Jq q.2)) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q : E3 × C2 => C.lift Fm (q.1, Jq q.2)) q v] =
      D.θ.val (D.lift g0 (C.lift Fm q)) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => D.lift g0 (C.lift Fm q)) q v]
    rw [e1, e2]
    refine L1.trans ?_
    refine Eq.trans ?_ (npd_theta_lift D g0 _ _).symm
    rw [hw0, R1]
    simp only [npdJf_apply, npd_theta_J, npd_Xt_J, npd_fderiv_Xt_J, smul_neg, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one] 
    simp only [] at hodd'
    rw [show (v.1, -(P.gs • fderiv ℝ Xt q.2 v.2)) = (v.1, -(P.gs • fderiv ℝ Xt q.2 v.2)) from rfl]
    rw [hodd']
    ring

/-- **Lemma: the reflection normalisation** (the hypothesis `hodd` (oddness of
`A`, which is not a field of `PreChart`) is necessary). A `PreChart` can be replaced by one with the same
`A` that satisfies `LiftSigma`.

Proof plan: (i) `A` is odd, `A(n,−X)(v₁,−v₂) = −A(n,X)(v₁,v₂)` (radial gauge: `A = K(dA)` as `ι_E A = 0` and `ι₀^*A = 0`,
`dA = chartF^*F' + 2 g_sΩ` is odd by `σ̂^*F' = −F'`). (ii) `lift ∘ J` and `σ̂ ∘ lift` (with
`exists_reflection`) lie over the same base map (`lift_proj`, `Xt (Jz) = −Xt z`) and pull `θ̃` back to the same form
(`J^*θ_model = −θ_model` — `σ̂^*θ̃ = −θ̃`, (i)); so `charts_differ_by_rotation` gives
`lift(n, Jz) = rot_c σ̂ lift(n,z)` with `c` constant (apply the lemma to `g = lift ∘ J`, `f = σ̂ ∘ lift`). (iii) `rot_{−c/2} ∘ lift` is
normalised, since `σ̂ rot_t = rot_{−t} σ̂` (`lift_rot`, `w σ̂ = −1`); it keeps `lift_proj`, `lift_circle`, `lift_theta`
(`θ_rot`). -/
theorem chart_sigma_fix (P : Params) {F' : Form2} (D : BulkDatum P F') (C : PreChart P D)
    (hodd : ∀ (Fm : Fam) (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 →
      C.A Fm (n, -X) (w.1, -w.2) = - C.A Fm (n, X) w) :
    ∃ C' : PreChart P D, C'.A = C.A ∧ LiftSigma P D C'.lift := by
  classical
  choose g0 hw0 hg0 using fun Fm => exists_reflection P Fm
  choose c hc using fun Fm => npd_sigma_rel P D C hodd Fm (g0 Fm) (hw0 Fm) (hg0 Fm)
  have hS := npd_isOpen_tubeDom P
  refine ⟨{
    lift := fun Fm q => D.rot (-(c Fm) / 2) (C.lift Fm q)
    lift_smooth := fun Fm => (D.rot_smooth _).comp_contMDiffOn (C.lift_smooth Fm)
    lift_proj := fun Fm q hq => by
      show ((D.proj (D.rot _ (C.lift Fm q)) : HcircOpens) : H) = _
      rw [D.proj_rot]; exact C.lift_proj Fm q hq
    lift_circle := fun Fm q α hq => by
      show D.rot _ (C.lift Fm _) = D.rot _ (D.rot _ (C.lift Fm q))
      rw [C.lift_circle Fm q α hq, ← D.rot_add, ← D.rot_add, add_comm]
    A := C.A
    A_smooth := C.A_smooth
    A_radial := C.A_radial
    lift_theta := fun Fm q hq v => by
      have hd : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (C.lift Fm) q :=
        ((C.lift_smooth Fm).contMDiffAt (hS.mem_nhds hq)).mdifferentiableAt (by simp)
      have hr : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.rot (-(c Fm) / 2)) (C.lift Fm q) :=
        ((D.rot_smooth _) _).mdifferentiableAt (by simp)
      have e : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => D.rot (-(c Fm) / 2) (C.lift Fm q)) q v =
          mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.rot (-(c Fm) / 2)) (C.lift Fm q) (mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (C.lift Fm) q v) := by
        have := mfderiv_comp (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E7)) q hr hd
        exact congrArg (fun L => L v) this
      show D.θ.val (D.rot _ (C.lift Fm q)) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => D.rot (-(c Fm) / 2) (C.lift Fm q)) q v] = _
      rw [e]
      exact (npd_theta_rot D _ _ _).trans (C.lift_theta Fm q hq v) }, rfl, ?_⟩
  intro Fm g hg q hq
  have hgg : g = g0 Fm := Subtype.ext (Equiv.ext fun y => by
    obtain ⟨n, X, rfl⟩ := npd_chartF_surj P Fm y
    exact (hg n X).trans (hg0 Fm n X).symm)
  subst hgg
  show D.rot (-(c Fm) / 2) (C.lift Fm (q.1, Jq q.2)) = D.lift (g0 Fm) (D.rot (-(c Fm) / 2) (C.lift Fm q))
  rw [hc Fm q hq, ← D.rot_add, D.lift_rot, hw0]
  congr 1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  ring

end EinsteinSmallDiameter.Construction.PrequantumCert
