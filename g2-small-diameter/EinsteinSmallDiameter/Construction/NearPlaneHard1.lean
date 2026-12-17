import EinsteinSmallDiameter.Construction.NearPlaneDoubled2
import EinsteinSmallDiameter.Construction.NearPlaneAux1
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux2
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux7
import EinsteinSmallDiameter.Construction.NearPlaneHard1Aux1
import EinsteinSmallDiameter.Construction.NearPlaneHard1Aux2
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient

/-!
# Lemma 1: `exists_preChart_of_connection`

**Plan (primed theorem `exists_preChart_of_connection'` at the end).**
Instead of the model bundle `ℝ³ × (ℂ² ∖ 0)/μ₄ → T` and a pull-back datum (two manifold structures to build), the
chart is constructed directly on the punctured tube `U = tubeDom P ⊂ ℝ³ × ℂ²` as a *lift of the map*
`Φ_F(n, z) = chartF F (n, g_s Xt z)` to the bulk bundle `D` with prescribed connection pull-back
`ω = g_s θ_model + A(n, g_s Xt z)∘(id, g_s dXt)` (`LSol`).
* `nph_solution_unique`: two solutions on an open preconnected set differ by a constant rotation.
* `nph_glue` (from `pu_glue`): local solutions on balls + `SimplyConnectedSpace (tubeDom P)` give a global one.
* `nph_dtheta`: `dθ_model = −2 Xt^*Ω`.
* `nph_solution_circle`: equivariance from `nph_unique_gen` (uniqueness on an open subset of a normed space, applied on `ℝ`).
* `nph_local_of_cochain`: a closed cochain `g_s L = ω − a^*θ̃` gives a local lift `rot_S ∘ a` (Tau Ceti star-convex Poincaré lemma).
* Sub-lemmas: `nph_tube_simplyConnected` (Mathlib has no `π₁(Sⁿ) = 1`; the tube is `ℝ³ × S³ × interval`),
  `nph_local_cochain` (the closed cochain; uses `nph_dtheta`).
* `exists_preChart_of_connection'` is assembled from them.
-/

open scoped ContDiff Manifold
open Topology ComplexConjugate
namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel


/-- `f` is a lift of `Φ_F` with `f^*θ̃ = ω` on `V`. -/
def LSol (P : Params) {F' : Form2} (D : BulkDatum P F') (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (Fm : Fam)
    (V : Set (E3 × C2)) (f : E3 × C2 → D.P) : Prop :=
  ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ f V ∧
  (∀ q ∈ V, ((D.proj (f q) : HcircOpens) : H) = nphPhi P Fm q) ∧
  ∀ q ∈ V, ∀ v : E3 × C2, D.θ.val (f q) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) f q v] = nphOmega P A q v

/-- **Uniqueness of solutions** on an open preconnected set: two lifts of the same map with the same pulled-back
connection differ by a constant rotation (`charts_differ_by_rotation` for an arbitrary open preconnected `V`). -/
theorem nph_solution_unique (P : Params) {F' : Form2} (D : BulkDatum P F') {A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)}
    {Fm : Fam} {V : Set (E3 × C2)} (hVo : IsOpen V) (hVc : IsPreconnected V) {f g : E3 × C2 → D.P}
    (hf : LSol P D A Fm V f) (hg : LSol P D A Fm V g) : ∃ c : ℝ, ∀ q ∈ V, g q = D.rot c (f q) := by
  classical
  have hgs : P.gs ≠ 0 := P.gs_pos.ne'
  let D0 := npdForget D
  rcases V.eq_empty_or_nonempty with hE | ⟨q0, hq0⟩
  · exact ⟨0, by simp [hE]⟩
  have hp : ∀ q ∈ V, D.proj (g q) = D.proj (f q) := fun q hq =>
    Subtype.ext ((hg.2.1 q hq).trans (hf.2.1 q hq).symm)
  obtain ⟨c0, hc0⟩ := D.fibre_orbit (f q0) (g q0) (hp q0 hq0).symm
  have hloc : ∀ q1 ∈ V, ∃ ε > 0, ∃ c : ℝ,
      ∀ q ∈ Metric.ball q1 ε, q ∈ V ∧ g q = D.rot c (f q) := by
    intro q1 hq1
    obtain ⟨V', hVo', hq1V, hVS, τ, hτ, hτs⟩ := NPDiv.div_local D0 hgs hVo (a := f) (b := g) hf.1 hg.1
      (fun m hm => (hp m hm).symm) hq1
    have hd : ∀ m ∈ V', ∀ v : E3 × C2, mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, ℝ) τ m v = 0 := by
      intro m hm v
      have hb : ∀ᶠ m' in 𝓝 m, g m' = D.rot (τ m') (f m') := by
        filter_upwards [hVo'.mem_nhds hm] with m' hm' using hτ m' hm'
      have h1 : D.θ.val (g m) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) g m v] =
          P.gs * (show ℝ from mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, ℝ) τ m v) +
            D.θ.val (f m) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) f m v] :=
        NPDT.theta_rot_comp D0 (a := f) (τ := τ) (m := m)
          (hf.1.contMDiffAt (hVo.mem_nhds (hVS hm))) (hτs.contMDiffAt (hVo'.mem_nhds hm)) (b := g) hb v
      have h2 := hg.2.2 m (hVS hm) v
      have h3 := hf.2.2 m (hVS hm) v
      have h4 : P.gs * (show ℝ from mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, ℝ) τ m v) = 0 := by
        linarith
      exact (mul_eq_zero.1 h4).resolve_left hgs
    obtain ⟨ε, hε, hball, hc⟩ := npd_const_near hVo' hτs hd hq1V
    exact ⟨ε, hε, τ q1, fun q hq => ⟨hVS (hball hq), by rw [hτ q (hball hq), hc q hq]; rfl⟩⟩
  let A' : Set (E3 × C2) := {q | q ∈ V ∧ g q = D.rot c0 (f q)}
  let B' : Set (E3 × C2) := {q | q ∈ V ∧ g q ≠ D.rot c0 (f q)}
  have hAo : IsOpen A' := by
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
  have hBo : IsOpen B' := by
    have hcont : ContinuousOn (fun q => (g q, D.rot c0 (f q))) V :=
      hg.1.continuousOn.prodMk ((D.rot_smooth c0).continuous.comp_continuousOn hf.1.continuousOn)
    have := hcont.isOpen_inter_preimage hVo (isClosed_diagonal (X := D.P)).isOpen_compl
    convert this using 1
    ext q
    simp [B', Set.mem_diagonal_iff]
  have hsub : V ⊆ A' ∪ B' := by
    intro q hq
    by_cases h : g q = D.rot c0 (f q)
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, h⟩
  have hdis : Disjoint A' B' := by
    rw [Set.disjoint_left]
    rintro q ⟨-, h1⟩ ⟨-, h2⟩
    exact h2 h1
  have hAs : V ⊆ A' :=
    hVc.subset_left_of_subset_union hAo hBo hdis hsub ⟨q0, hq0, hq0, by rw [hc0]⟩
  exact ⟨c0, fun q hq => (hAs hq).2⟩

theorem LSol.mono {P : Params} {F' : Form2} {D : BulkDatum P F'} {A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)} {Fm : Fam}
    {V V' : Set (E3 × C2)} {f : E3 × C2 → D.P} (h : LSol P D A Fm V f) (hV : V' ⊆ V) : LSol P D A Fm V' f :=
  ⟨h.1.mono hV, fun q hq => h.2.1 q (hV hq), fun q hq v => h.2.2 q (hV hq) v⟩

theorem LSol.rot {P : Params} {F' : Form2} {D : BulkDatum P F'} {A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)} {Fm : Fam}
    {V : Set (E3 × C2)} {f : E3 × C2 → D.P} (hVo : IsOpen V) (h : LSol P D A Fm V f) (c : ℝ) :
    LSol P D A Fm V (fun q => D.rot c (f q)) := by
  refine ⟨(D.rot_smooth c).comp_contMDiffOn h.1, fun q hq => ?_, fun q hq v => ?_⟩
  · rw [D.proj_rot]; exact h.2.1 q hq
  · have hd : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) f q :=
      (h.1.contMDiffAt (hVo.mem_nhds hq)).mdifferentiableAt (by simp)
    have hr : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.rot c) (f q) :=
      ((D.rot_smooth c) _).mdifferentiableAt (by simp)
    have e : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => D.rot c (f q)) q v =
        mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.rot c) (f q) (mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) f q v) := by
      have := mfderiv_comp (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E7)) q hr hd
      exact congrArg (fun L => L v) this
    rw [e]
    exact (npd_theta_rot D c _ _).trans (h.2.2 q hq v)



/-- a point of `D.P` over `Φ(q)`. -/
theorem nph_sect (P : Params) {F' : Form2} (D : BulkDatum P F') (Fm : Fam) {q : E3 × C2} (hq : q ∈ tubeDom P) :
    ∃ p : D.P, ((D.proj p : HcircOpens) : H) = nphPhi P Fm q := by
  obtain ⟨p, hp⟩ := D.proj_surjective ⟨nphPhi P Fm q, nph_Phi_mem P Fm hq⟩
  exact ⟨p, by rw [hp]⟩

/-- **Gluing the local lifts over the (simply connected) tube.** -/
theorem nph_glue (P : Params) {F' : Form2} (D : BulkDatum P F') (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (Fm : Fam)
    {W : Set (E3 × C2)} (hW : IsOpen W) (hWsub : W ⊆ tubeDom P)
    (hsc : SimplyConnectedSpace W) (hne : W.Nonempty)
    (hloc : ∀ q0 ∈ W, ∃ ε > 0, Metric.ball q0 ε ⊆ W ∧
      ∃ f, LSol P D A Fm (Metric.ball q0 ε) f) :
    ∃ f, LSol P D A Fm W f := by
  classical
  have hlpc : LocallyPathConnectedSpace (W) := hW.locallyPathConnectedSpace
  let Y : Type := {p : W × D.P // ((D.proj p.2 : HcircOpens) : H) = nphPhi P Fm p.1.1}
  let rotY : ℝ → Y → Y := fun t p => ⟨(p.1.1, D.rot t p.1.2), by rw [D.proj_rot]; exact p.2⟩
  let Sol : Set (W) → (W → Y) → Prop := fun V Ψ =>
    IsOpen V ∧ ∃ f, LSol P D A Fm (Subtype.val '' V) f ∧ ∀ x ∈ V, (Ψ x).1.1 = x ∧ (Ψ x).1.2 = f x.1
  have himg : ∀ V : Set (W), IsOpen V → IsOpen (Subtype.val '' V) :=
    fun V hV => hW.isOpenMap_subtypeVal V hV
  obtain ⟨Ψ, hΨ⟩ := NearPlaneAux.pu_glue (B := W) (X := W) (Y := Y) id (fun p : Y => p.1.1) rotY
    (fun y => Subtype.ext (Prod.ext rfl (D.rot_zero _)))
    (fun s t y => Subtype.ext (Prod.ext rfl (D.rot_add _ _ _)))
    (fun y => Subtype.ext (Prod.ext rfl (D.rot_two_pi _)))
    (fun t y h => D.rot_free t y.1.2 (congrArg (fun y' : Y => y'.1.2) h))
    (fun t y => rfl) Function.surjective_id Sol
    (fun V V' Ψ hV'V hV' ⟨_, f, hf, hx⟩ => ⟨hV', f, hf.mono (Set.image_mono hV'V), fun x hx' => hx x (hV'V hx')⟩)
    (fun V Ψ c ⟨hV, f, hf, hx⟩ => ⟨hV, fun q => D.rot c (f q), LSol.rot (himg V hV) hf c,
      fun x hx' => ⟨(hx x hx').1, by simp only [rotY]; rw [(hx x hx').2]⟩⟩)
    (fun V Ψ x ⟨_, f, hf, hx⟩ hxV => (hx x hxV).1)
    (fun b => by
      obtain ⟨ε, hε, hball, f, hf⟩ := hloc b.1 b.2
      let V : Set (W) := Subtype.val ⁻¹' Metric.ball b.1 ε
      have hVo : IsOpen V := Metric.isOpen_ball.preimage continuous_subtypeVal
      have hVimg : Subtype.val '' V = Metric.ball b.1 ε := by
        ext q; constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hq; exact ⟨⟨q, hball hq⟩, hq, rfl⟩
      refine ⟨V, hVo, Metric.mem_ball_self hε, ?_, ?_⟩
      · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hVimg]
        exact (convex_ball b.1 ε).isPreconnected
      · refine ⟨fun x => if h : x.1 ∈ Metric.ball b.1 ε then ⟨(x, f x.1), hf.2.1 x.1 h⟩
            else ⟨(x, (nph_sect P D Fm (hWsub x.2)).choose), (nph_sect P D Fm (hWsub x.2)).choose_spec⟩,
          hVo, f, by rw [hVimg]; exact hf, fun x hx => ?_⟩
        have hx' : x.1 ∈ Metric.ball b.1 ε := hx
        simp [hx'])
    (fun V Ψ Ψ' hVo hVc ⟨_, f, hf, hx⟩ ⟨_, g, hg, hx'⟩ => by
      have hVimg := himg V hVo
      have hc : IsPreconnected (Subtype.val '' V) := hVc.image _ continuous_subtypeVal.continuousOn
      obtain ⟨c, hc'⟩ := nph_solution_unique P D hVimg hc hf hg
      refine ⟨c, fun x hxV => ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · exact ((hx' x hxV).1).trans (hx x hxV).1.symm
      · show (Ψ' x).1.2 = D.rot c (Ψ x).1.2
        rw [(hx' x hxV).2, (hx x hxV).2]
        exact hc' x.1 ⟨x, hxV, rfl⟩)
  -- assemble
  obtain ⟨q0, hq0⟩ := hne
  obtain ⟨p0, hp0⟩ := nph_sect P D Fm (hWsub hq0)
  let f : E3 × C2 → D.P := fun q => if h : q ∈ W then (Ψ ⟨q, h⟩).1.2 else p0
  have hloc2 : ∀ q (hq : q ∈ W), ∃ N : Set (E3 × C2), IsOpen N ∧ q ∈ N ∧ N ⊆ W ∧
      ∃ g, LSol P D A Fm N g ∧ ∀ q' ∈ N, f q' = g q' := by
    intro q hq
    obtain ⟨U, hUo, hbU, Ψb, ⟨-, g, hg, hx⟩, hΨb⟩ := hΨ ⟨q, hq⟩
    refine ⟨Subtype.val '' U, himg U hUo, ⟨⟨q, hq⟩, hbU, rfl⟩, ?_, g, hg, ?_⟩
    · rintro _ ⟨x, -, rfl⟩; exact x.2
    · rintro _ ⟨x, hxU, rfl⟩
      have h1 : Ψ x = Ψb x := hΨb x hxU
      show (if h : x.1 ∈ W then (Ψ ⟨x.1, h⟩).1.2 else p0) = g x.1
      rw [dif_pos x.2]
      have : (⟨x.1, x.2⟩ : W) = x := rfl
      rw [this, h1]
      exact (hx x hxU).2
  have hfloc : ∀ q ∈ W, ∃ N : Set (E3 × C2), IsOpen N ∧ q ∈ N ∧ N ⊆ W ∧
      ∃ g, LSol P D A Fm N g ∧ ∀ q' ∈ N, f q' = g q' := fun q hq => hloc2 q hq
  refine ⟨f, ?_, ?_, ?_⟩
  · refine contMDiffOn_of_locally_contMDiffOn fun q hq => ?_
    obtain ⟨N, hNo, hqN, hNW, g, hg, hfg⟩ := hfloc q hq
    refine ⟨N, hNo, hqN, ?_⟩
    exact (hg.1.mono Set.inter_subset_right).congr fun x hx => hfg x hx.2
  · intro q hq
    obtain ⟨N, hNo, hqN, hNW, g, hg, hfg⟩ := hfloc q hq
    rw [hfg q hqN]
    exact hg.2.1 q hqN
  · intro q hq v
    obtain ⟨N, hNo, hqN, hNW, g, hg, hfg⟩ := hfloc q hq
    have ev : f =ᶠ[𝓝 q] g := by
      filter_upwards [hNo.mem_nhds hqN] with x hx using hfg x hx
    rw [ev.mfderiv_eq, hfg q hqN]
    exact hg.2.2 q hqN v


theorem nph_tube_nonempty (P : Params) : (tubeDom P).Nonempty := by
  have hg := P.gs_pos
  set s0 : ℝ := P.r1 / (2 * P.gs) with hs0
  have hs0pos : 0 < s0 := by have := P.r1_pos; positivity
  refine ⟨((0 : E3), (((Real.sqrt s0 : ℝ) : ℂ), (0 : ℂ))), ?_, ?_⟩
  · show 0 < sqNorm (((Real.sqrt s0 : ℝ) : ℂ), (0 : ℂ))
    simp [sqNorm, Complex.normSq_ofReal, Real.mul_self_sqrt hs0pos.le, hs0pos]
  · show P.gs * sqNorm (((Real.sqrt s0 : ℝ) : ℂ), (0 : ℂ)) < P.r1
    have : sqNorm (((Real.sqrt s0 : ℝ) : ℂ), (0 : ℂ)) = s0 := by
      simp [sqNorm, Complex.normSq_ofReal, Real.mul_self_sqrt hs0pos.le]
    rw [this, hs0]
    have := P.r1_pos
    field_simp
    linarith

theorem nph_alt_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E [⋀^Fin 2]→L[ℝ] ℝ} (h : ∀ u v, a ![u, v] = b ![u, v]) : a = b := by
  refine ContinuousAlternatingMap.ext fun x => ?_
  have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rw [hx]; exact h _ _

/-- **Local lift from a closed cochain.** -/
theorem nph_local_of_cochain (P : Params) {F' : Form2} (D : BulkDatum P F') (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (Fm : Fam) {q0 : E3 × C2} {ε : ℝ} (hε : 0 < ε)
    (a : E3 × C2 → D.P) (L : E3 × C2 → (E3 × C2 →L[ℝ] ℝ))
    (ha : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ a (Metric.ball q0 ε))
    (hap : ∀ q ∈ Metric.ball q0 ε, ((D.proj (a q) : HcircOpens) : H) = nphPhi P Fm q)
    (hL : ContDiffOn ℝ ∞ L (Metric.ball q0 ε))
    (hcl : ∀ q ∈ Metric.ball q0 ε, ∀ u v : E3 × C2, fderiv ℝ L q u v - fderiv ℝ L q v u = 0)
    (hθ : ∀ q ∈ Metric.ball q0 ε, ∀ v : E3 × C2,
      D.θ.val (a q) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) a q v] + P.gs * L q v = nphOmega P A q v) :
    ∃ f, LSol P D A Fm (Metric.ball q0 ε) f := by
  have hB : IsOpen (Metric.ball q0 ε) := Metric.isOpen_ball
  have hcl' : ∀ c ∈ Metric.ball q0 ε,
      extDeriv (fun y => ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (L y)) c = 0 := by
    intro c hc
    have hLd : DifferentiableAt ℝ L c :=
      (hL.differentiableOn (by simp)).differentiableAt (hB.mem_nhds hc)
    refine nph_alt_ext fun u v => ?_
    rw [TauCeti.extDeriv_ofSubsingletonLIE_apply_pair hLd u v]
    simpa using hcl c hc u v
  obtain ⟨S, hS, hSd⟩ := ((convex_ball q0 ε).starConvex (Metric.mem_ball_self hε)).exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero
    (r := ⊤) hB (by simp) hL hcl'
  have hS' : ContDiffOn ℝ ∞ S (Metric.ball q0 ε) := hS.of_le (by simp)
  have hSm : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, ℝ) ∞ S (Metric.ball q0 ε) := contMDiffOn_iff_contDiffOn.2 hS'
  let D0 := npdForget D
  refine ⟨fun q => D.rot (S q) (a q), ?_, ?_, ?_⟩
  · exact D.rot_smooth_joint.comp_contMDiffOn (hSm.prodMk ha)
  · intro q hq
    rw [D.proj_rot]; exact hap q hq
  · intro q hq v
    have h := NPDT.theta_rot_comp D0 (a := a) (τ := S) (m := q) (ha.contMDiffAt (hB.mem_nhds hq))
      (hSm.contMDiffAt (hB.mem_nhds hq)) (b := fun q => D.rot (S q) (a q)) (Filter.Eventually.of_forall (fun _ => rfl)) v
    have h2 : (show ℝ from mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, ℝ) S q v) = L q v := by
      rw [mfderiv_eq_fderiv]
      exact congrArg (fun T => T v) (hSd q hq).fderiv
    have h3 : D.θ.val (D.rot (S q) (a q)) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => D.rot (S q) (a q)) q v] =
        P.gs * L q v + D.θ.val (a q) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) a q v] := by
      refine h.trans ?_
      rw [h2]; rfl
    refine h3.trans ?_
    rw [← hθ q hq v]; ring


/-- **Open (analytic, the main content): the local closed cochain.** Near every point of the tube there is a ball
`B`, a smooth lift `a` of `Φ_F` to `D` (a local section `s` of `D` composed with `Φ_F`; no condition on `θ̃`) and a smooth
covector field `L` on `B` such that `θ̃(a_* v) + g_s L(v) = ω(v)` (i.e. `g_s L = ω − a^*θ̃`) and `dL = 0`
(`fderiv L q u v = fderiv L q v u`).
Proof plan: `L = g_s⁻¹ (ω − a^*θ̃)`. `d(a^*θ̃) = a^*π̃^*F' = Φ_F^*F'` (`mextDerivₗ_mpullback`, `D.dθ`; transport of the
manifold exterior derivative on `D.P` to `fderiv` of the covector field `q ↦ θ̃(a_* ·)`), and `dω = g_s dθ_model + (A∘B)`-part
`= g_s·(−2 Xt^*Ω) + (dA)(B_*·,B_*·) = Φ_F^*F'` by `nph_dtheta` (`dθ_model = −2 Xt^*Ω`; `Ω` is invariant under
`X ↦ g_s X`), the hypothesis `hdA` and the symmetry of the second derivative of `B(n,z) = (n, g_s Xt z)`;
`formAt F' (chartF ..) (dchartE6 ..)(dchartE6 ..)` is the common value. -/
theorem nph_local_cochain (P : Params) {F' : Form2} (D : BulkDatum P F') (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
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
  exact nph2_local_cochain P D A hA Fm hdA

/-- Local existence of a lift (from the closed cochain `nph_local_cochain` by the Poincaré lemma
`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero` and `nph_local_of_cochain`). -/
theorem nph_local_solution (P : Params) {F' : Form2} (D : BulkDatum P F') (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1}) (Fm : Fam)
    (hdA : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ A p u v - fderiv ℝ A p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * P.gs * solidAngleT p u v) :
    ∀ q0 ∈ tubeDom P, ∃ ε > 0, Metric.ball q0 ε ⊆ tubeDom P ∧ ∃ f, LSol P D A Fm (Metric.ball q0 ε) f := by
  intro q0 hq0
  obtain ⟨ε, hε, hball, a, L, ha, hap, hL, hcl, hθ⟩ := nph_local_cochain P D A hA Fm hdA q0 hq0
  exact ⟨ε, hε, hball, nph_local_of_cochain P D A Fm hε a L ha hap hL hcl hθ⟩

theorem nph_theta_I (w : C2) (hw : 0 < sqNorm w) : theta w (Complex.I • w) = 4 := by
  unfold theta
  have : (conj w.1 * (Complex.I • w).1 + conj w.2 * (Complex.I • w).2).im = sqNorm w := by
    simp [Complex.mul_im, Complex.mul_re, sqNorm, Complex.normSq_apply]
  rw [this]; field_simp

theorem nph_hasDerivAt_phase (w : C2) (α : ℝ) :
    HasDerivAt (fun β : ℝ => Complex.exp (β * Complex.I) • w) (Complex.I • (Complex.exp (α * Complex.I) • w)) α := by
  have h1 : HasDerivAt (fun β : ℝ => Complex.exp (β * Complex.I)) (Complex.I * Complex.exp (α * Complex.I)) α := by
    have := ((hasDerivAt_id (α : ℝ)).ofReal_comp.mul_const Complex.I).cexp
    simpa [mul_comm] using this
  have := h1.smul_const w
  simpa [smul_smul] using this

theorem nph_dXt_I (w : C2) : fderiv ℝ Xt w (Complex.I • w) = 0 := by
  have h1 := nph_hasDerivAt_phase w 0
  have e : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) • w = w := by simp
  have hX : HasFDerivAt Xt (fderiv ℝ Xt w) (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) • w) := by
    rw [e]; exact (npd_Xt_diff w).hasFDerivAt
  have h2 := hX.comp_hasDerivAt (0 : ℝ) h1
  have h3 : (Xt ∘ fun β : ℝ => Complex.exp (β * Complex.I) • w) = fun _ => Xt w := by
    funext β; exact npd_Xt_phase β w
  rw [h3] at h2
  have h4 := h2.unique (hasDerivAt_const _ _)
  simpa [e] using h4

theorem nph_hasDerivAt_rho (n : E3) (z : C2) (α : ℝ) :
    HasDerivAt (fun α : ℝ => ((n, Complex.exp (α * Complex.I) • z) : E3 × C2))
      ((0 : E3), Complex.I • (Complex.exp (α * Complex.I) • z)) α := by
  have h1 : HasDerivAt (fun _ : ℝ => n) (0 : E3) α := hasDerivAt_const α n
  have h2 := nph_hasDerivAt_phase z α
  exact h1.prodMk h2

theorem nph_const_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E} (hV : IsOpen V)
    {τ : E → ℝ} (hτ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ τ V)
    (hd : ∀ m ∈ V, ∀ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) τ m v = 0) {m₁ : E} (h1 : m₁ ∈ V) :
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

/-- **Uniqueness of lifts, general domain**: on an open preconnected subset `V` of a normed space, two smooth maps into the bundle
over the same base map with the same pulled-back connection form differ by a constant rotation. -/
theorem nph_unique_gen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Params) {F' : Form2} (D : BulkDatum P F') {V : Set E} (hVo : IsOpen V) (hVc : IsPreconnected V)
    {f g : E → D.P} (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E7) ∞ f V) (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E7) ∞ g V)
    (hp : ∀ q ∈ V, D.proj (g q) = D.proj (f q))
    (hθ : ∀ q ∈ V, ∀ v : E, D.θ.val (g q) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E7) g q v] =
      D.θ.val (f q) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E7) f q v]) :
    ∃ c : ℝ, ∀ q ∈ V, g q = D.rot c (f q) := by
  classical
  have hgs : P.gs ≠ 0 := P.gs_pos.ne'
  let D0 := npdForget D
  rcases V.eq_empty_or_nonempty with hE | ⟨q0, hq0⟩
  · exact ⟨0, by simp [hE]⟩
  obtain ⟨c0, hc0⟩ := D.fibre_orbit (f q0) (g q0) (hp q0 hq0).symm
  have hloc : ∀ q1 ∈ V, ∃ ε > 0, ∃ c : ℝ,
      ∀ q ∈ Metric.ball q1 ε, q ∈ V ∧ g q = D.rot c (f q) := by
    intro q1 hq1
    obtain ⟨V', hVo', hq1V, hVS, τ, hτ, hτs⟩ := NPDiv.div_local D0 hgs hVo (a := f) (b := g) hf hg
      (fun m hm => (hp m hm).symm) hq1
    have hd : ∀ m ∈ V', ∀ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) τ m v = 0 := by
      intro m hm v
      have hb : ∀ᶠ m' in 𝓝 m, g m' = D.rot (τ m') (f m') := by
        filter_upwards [hVo'.mem_nhds hm] with m' hm' using hτ m' hm'
      have h1 : D.θ.val (g m) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E7) g m v] =
          P.gs * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) τ m v) +
            D.θ.val (f m) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E7) f m v] :=
        NPDT.theta_rot_comp D0 (a := f) (τ := τ) (m := m)
          (hf.contMDiffAt (hVo.mem_nhds (hVS hm))) (hτs.contMDiffAt (hVo'.mem_nhds hm)) (b := g) hb v
      have h2 := hθ m (hVS hm) v
      have h4 : P.gs * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) τ m v) = 0 := by
        linarith
      exact (mul_eq_zero.1 h4).resolve_left hgs
    obtain ⟨ε, hε, hball, hc⟩ := nph_const_near hVo' hτs hd hq1V
    exact ⟨ε, hε, τ q1, fun q hq => ⟨hVS (hball hq), by rw [hτ q (hball hq), hc q hq]; rfl⟩⟩
  let A' : Set E := {q | q ∈ V ∧ g q = D.rot c0 (f q)}
  let B' : Set E := {q | q ∈ V ∧ g q ≠ D.rot c0 (f q)}
  have hAo : IsOpen A' := by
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
  have hBo : IsOpen B' := by
    have hcont : ContinuousOn (fun q => (g q, D.rot c0 (f q))) V :=
      hg.continuousOn.prodMk ((D.rot_smooth c0).continuous.comp_continuousOn hf.continuousOn)
    have := hcont.isOpen_inter_preimage hVo (isClosed_diagonal (X := D.P)).isOpen_compl
    convert this using 1
    ext q
    simp [B', Set.mem_diagonal_iff]
  have hsub : V ⊆ A' ∪ B' := by
    intro q hq
    by_cases h : g q = D.rot c0 (f q)
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, h⟩
  have hdis : Disjoint A' B' := by
    rw [Set.disjoint_left]
    rintro q ⟨-, h1⟩ ⟨-, h2⟩
    exact h2 h1
  have hAs : V ⊆ A' :=
    hVc.subset_left_of_subset_union hAo hBo hdis hsub ⟨q0, hq0, hq0, by rw [hc0]⟩
  exact ⟨c0, fun q hq => (hAs hq).2⟩

theorem nph_mfderiv_four (α v : ℝ) :
    (show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun α : ℝ => 4 * α) α v) = 4 * v := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun α : ℝ => 4 * α)  α ((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id α).const_smul (4 : ℝ)).hasMFDerivAt
  have := congrArg (fun L => L v) h.mfderiv
  exact this.trans (show ((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) v = 4 * v by simp)

theorem nph_mfderiv_rho {n : E3} {z : C2} (α v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3 × C2) (fun α : ℝ => ((n, Complex.exp (α * Complex.I) • z) : E3 × C2)) α v =
      v • ((0 : E3), Complex.I • (Complex.exp (α * Complex.I) • z)) := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E3 × C2) (fun α : ℝ => ((n, Complex.exp (α * Complex.I) • z) : E3 × C2)) α
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((0 : E3), Complex.I • (Complex.exp (α * Complex.I) • z))) :=
    (nph_hasDerivAt_rho n z α).hasFDerivAt.hasMFDerivAt
  have := congrArg (fun L => L v) h.mfderiv
  exact this.trans (show (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    ((0 : E3), Complex.I • (Complex.exp (α * Complex.I) • z))) v = v • ((0 : E3), Complex.I • (Complex.exp (α * Complex.I) • z)) by simp)


/-- **Circle equivariance.** Circle equivariance of any solution: `f(n, e^{iα}z) = rot_{4α} f(n, z)`. Proof plan: on the open
preconnected set `ℝ × U`, `(α, q) ↦ f(n, e^{iα}z)` and `(α, q) ↦ rot_{4α}(f q)` lie over the same map (`Xt` is phase invariant)
and have the same `θ̃`-pull-back (`θ_model(iz) = 4`, `ω` is phase invariant: `dXt(e^{iα}z)(e^{iα}w) = dXt z w`,
`θ_generator`); generalise `nph_solution_unique` to an arbitrary open subset of a normed space, get a constant `c`, and `c = 0 mod 2π`
at `α = 0` (`rot_free`). -/
theorem nph_solution_circle (P : Params) {F' : Form2} (D : BulkDatum P F') (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (Fm : Fam) {f : E3 × C2 → D.P} (hf : LSol P D A Fm (tubeDom P) f) :
    ∀ q ∈ tubeDom P, ∀ α : ℝ, f (q.1, Complex.exp (α * Complex.I) • q.2) = D.rot (4 * α) (f q) := by
  intro q0 hq0 α0
  have hS := npd_isOpen_tubeDom P
  have hg := P.gs_pos
  let ρ : ℝ → E3 × C2 := fun α => (q0.1, Complex.exp (α * Complex.I) • q0.2)
  have hρmem : ∀ α : ℝ, ρ α ∈ tubeDom P := fun α => by
    refine ⟨?_, ?_⟩
    · show 0 < sqNorm (Complex.exp (α * Complex.I) • q0.2)
      rw [npd_sqNorm_phase]; exact hq0.1
    · show P.gs * sqNorm (Complex.exp (α * Complex.I) • q0.2) < P.r1
      rw [npd_sqNorm_phase]; exact hq0.2
  have hρsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E3 × C2) ∞ ρ := by
    rw [contMDiff_iff_contDiff]
    refine contDiff_const.prodMk ?_
    have h1 : ContDiff ℝ ∞ (fun α : ℝ => Complex.exp ((α : ℂ) * Complex.I)) := by
      have : ContDiff ℝ ∞ (fun α : ℝ => ((α : ℂ) * Complex.I)) :=
        Complex.ofRealCLM.contDiff.mul contDiff_const
      exact Complex.contDiff_exp.comp this
    exact h1.smul contDiff_const
  let γ : ℝ → D.P := fun α => f (ρ α)
  let δ : ℝ → D.P := fun α => D.rot (4 * α) (f q0)
  have hrc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ (fun t : ℝ => D.rot t (f q0)) :=
    D.rot_smooth_joint.comp (contMDiff_id.prodMk contMDiff_const)
  have h4s : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun α : ℝ => 4 * α) := contMDiff_const.mul contMDiff_id
  have hδsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ δ := hrc.comp h4s
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ γ Set.univ :=
    (hf.1.comp_contMDiff hρsm hρmem).contMDiffOn
  have hp : ∀ α ∈ (Set.univ : Set ℝ), D.proj (γ α) = D.proj (δ α) := by
    intro α _
    apply Subtype.ext
    show ((D.proj (f (ρ α)) : HcircOpens) : H) = ((D.proj (D.rot (4 * α) (f q0)) : HcircOpens) : H)
    rw [D.proj_rot, (hf.2.1 _ (hρmem α)), hf.2.1 _ hq0]
    show chartF P Fm q0.1 (P.gs • Xt (Complex.exp (α * Complex.I) • q0.2)) = chartF P Fm q0.1 (P.gs • Xt q0.2)
    rw [npd_Xt_phase]
  let D0 := npdForget D
  have hdelta : ∀ (α v : ℝ), D.θ.val (δ α) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) δ α v] = P.gs * (4 * v) := by
    intro α v
    have ha : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ (fun _ : ℝ => f q0) α := contMDiffAt_const
    have hb : ∀ᶠ m' in 𝓝 α, δ m' = D.rot ((fun α : ℝ => 4 * α) m') ((fun _ : ℝ => f q0) m') :=
      Filter.Eventually.of_forall (fun _ => rfl)
    have h := NPDT.theta_rot_comp D0 ha (h4s α) hb v
    have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun _ : ℝ => f q0) α v = 0 := by
      rw [mfderiv_const]; rfl
    have h0 : D.θ.val (f q0) ![(0 : TangentSpace 𝓘(ℝ, E7) (f q0))] = 0 :=
      (D.θ.val (f q0)).map_coord_zero (0 : Fin 1) rfl
    have h' : D.θ.val (δ α) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) δ α v] =
        P.gs * (show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun α : ℝ => 4 * α) α v) +
          D.θ.val (f q0) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun _ : ℝ => f q0) α v] := h
    rw [h', nph_mfderiv_four, hc, h0]
    ring
  have hgamma : ∀ (α v : ℝ), D.θ.val (γ α) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ α v] = P.gs * (4 * v) := by
    intro α v
    have hw0 : 0 < sqNorm (Complex.exp (α * Complex.I) • q0.2) := by
      rw [npd_sqNorm_phase]; exact hq0.1
    have hfd : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) f (ρ α) :=
      (hf.1.contMDiffAt (hS.mem_nhds (hρmem α))).mdifferentiableAt (by simp)
    have hρd' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E3 × C2) ρ α := (hρsm α).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E3 × C2)) (I'' := 𝓘(ℝ, E7)) α hfd hρd'
    have e1 := nph_mfderiv_rho (n := q0.1) (z := q0.2) α v
    have e2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ α v =
        v • mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) f (ρ α) ((0 : E3), Complex.I • (Complex.exp (α * Complex.I) • q0.2)) := by
      have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ α v =
          mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) f (ρ α) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3 × C2) ρ α v) :=
        congrArg (fun L => L v) hcomp
      refine h.trans ?_
      rw [e1]
      exact map_smul _ _ _
    rw [e2]
    have h6 := NPDT.theta_smul D0 (γ α) v
      (mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) f (ρ α) ((0 : E3), Complex.I • (Complex.exp (α * Complex.I) • q0.2)))
    refine h6.trans ?_
    have h8 := hf.2.2 (ρ α) (hρmem α) ((0 : E3), Complex.I • (Complex.exp (α * Complex.I) • q0.2))
    have h9 : theta (ρ α).2 (Complex.I • (Complex.exp (α * Complex.I) • q0.2)) = 4 :=
      nph_theta_I _ hw0
    have h10 : fderiv ℝ Xt (ρ α).2 (Complex.I • (Complex.exp (α * Complex.I) • q0.2)) = 0 :=
      nph_dXt_I _
    have h11 : D.θ.val (f (ρ α)) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) f (ρ α)
        ((0 : E3), Complex.I • (Complex.exp (α * Complex.I) • q0.2))] = P.gs * 4 := by
      refine h8.trans ?_
      unfold nphOmega
      simp only [h9, h10, smul_zero, Prod.mk_zero_zero, map_zero, add_zero]
    show v * D.θ.val (f (ρ α)) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) f (ρ α)
        ((0 : E3), Complex.I • (Complex.exp (α * Complex.I) • q0.2))] = _
    rw [h11]; ring
  have hθ : ∀ α ∈ (Set.univ : Set ℝ), ∀ v : ℝ, D.θ.val (γ α) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ α v] =
      D.θ.val (δ α) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) δ α v] := by
    intro α _ v
    rw [hgamma α v, hdelta α v]
  obtain ⟨c, hc⟩ := nph_unique_gen P D isOpen_univ isPreconnected_univ hδsm.contMDiffOn hγ hp hθ
  have h0 := hc 0 trivial
  have e0 : γ 0 = f q0 := by
    show f (q0.1, Complex.exp (((0 : ℝ) : ℂ) * Complex.I) • q0.2) = f q0
    simp
  have e0' : δ 0 = f q0 := by
    show D.rot (4 * 0) (f q0) = f q0
    simp [D.rot_zero]
  rw [e0, e0'] at h0
  obtain ⟨n, hn⟩ := D.rot_free c (f q0) h0.symm
  have hcn : D.rot c = fun p => p := by
    funext p
    rw [hn, show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
    exact rot_int_mul_two_pi D n p
  have := hc α0 trivial
  rw [hcn] at this
  exact this

/-- LSol on a union of two open sets from LSol on each and a function agreeing with them. -/
theorem LSol.of_union {P : Params} {F' : Form2} {D : BulkDatum P F'} {A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)} {Fm : Fam}
    {V₁ V₂ : Set (E3 × C2)} {f₁ f₂ : E3 × C2 → D.P} (h1 : IsOpen V₁) (h2 : IsOpen V₂)
    (hf₁ : LSol P D A Fm V₁ f₁) (hf₂ : LSol P D A Fm V₂ f₂) (F : E3 × C2 → D.P)
    (hF1 : ∀ q ∈ V₁, F q = f₁ q) (hF2 : ∀ q ∈ V₂, F q = f₂ q) :
    LSol P D A Fm (V₁ ∪ V₂) F := by
  have hloc : ∀ q ∈ V₁ ∪ V₂, ∃ N : Set (E3 × C2), IsOpen N ∧ q ∈ N ∧ N ⊆ V₁ ∪ V₂ ∧
      ∃ g, LSol P D A Fm N g ∧ ∀ q' ∈ N, F q' = g q' := by
    rintro q (hq | hq)
    · exact ⟨V₁, h1, hq, Set.subset_union_left, f₁, hf₁, hF1⟩
    · exact ⟨V₂, h2, hq, Set.subset_union_right, f₂, hf₂, hF2⟩
  refine ⟨?_, ?_, ?_⟩
  · refine contMDiffOn_of_locally_contMDiffOn fun q hq => ?_
    obtain ⟨N, hNo, hqN, hNW, g, hg, hfg⟩ := hloc q hq
    refine ⟨N, hNo, hqN, ?_⟩
    exact (hg.1.mono Set.inter_subset_right).congr fun x hx => hfg x hx.2
  · intro q hq
    obtain ⟨N, hNo, hqN, hNW, g, hg, hfg⟩ := hloc q hq
    rw [hfg q hqN]
    exact hg.2.1 q hqN
  · intro q hq v
    obtain ⟨N, hNo, hqN, hNW, g, hg, hfg⟩ := hloc q hq
    have ev : F =ᶠ[𝓝 q] g := by
      filter_upwards [hNo.mem_nhds hqN] with x hx using hfg x hx
    rw [ev.mfderiv_eq, hfg q hqN]
    exact hg.2.2 q hqN v

/-- A lift over an open set `W ⊆ tube` which is simply connected, from the local lifts. -/
theorem nph_piece (P : Params) {F' : Form2} (D : BulkDatum P F') (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (Fm : Fam)
    {W : Set (E3 × C2)} (hW : IsOpen W) (hWsub : W ⊆ tubeDom P)
    (hsc : SimplyConnectedSpace W) (hne : W.Nonempty)
    (hloc : ∀ q0 ∈ tubeDom P, ∃ ε > 0, Metric.ball q0 ε ⊆ tubeDom P ∧ ∃ f, LSol P D A Fm (Metric.ball q0 ε) f) :
    ∃ f, LSol P D A Fm W f := by
  refine nph_glue P D A Fm hW hWsub hsc hne fun q0 hq0 => ?_
  obtain ⟨ε, hε, -, f, hf⟩ := hloc q0 (hWsub hq0)
  obtain ⟨ε', hε', hb'⟩ := Metric.isOpen_iff.1 hW q0 hq0
  refine ⟨min ε ε', lt_min hε hε', (Metric.ball_subset_ball (min_le_right _ _)).trans hb', f,
    hf.mono (Metric.ball_subset_ball (min_le_left _ _))⟩

/-- **Per-family lift**: the fields of `PreChart` for one family. The tube is the union of the two star-convex pieces
`z ∉ ℝ_{≤0} e`, `z ∉ ℝ_{≥0} e` (`NearPlaneHard1Aux1`): lifts exist on each (contractible, hence simply connected),
differ by a constant rotation on the (preconnected) intersection, and glue after rotating one of them. -/
theorem nph_exists_lift (P : Params) {F' : Form2} (D : BulkDatum P F') (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1}) (Fm : Fam)
    (hdA : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ A p u v - fderiv ℝ A p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * P.gs * solidAngleT p u v) :
    ∃ f : E3 × C2 → D.P, LSol P D A Fm (tubeDom P) f ∧
      ∀ q ∈ tubeDom P, ∀ α : ℝ, f (q.1, Complex.exp (α * Complex.I) • q.2) = D.rot (4 * α) (f q) := by
  have hloc := nph_local_solution P D A hA Fm hdA
  obtain ⟨a, ha, ha'⟩ := nph1_exists_a P
  have hnp : (nphWpos P).Nonempty :=
    ⟨((0 : E3), (((a : ℝ) : ℂ), (0 : ℂ))), by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [nph1_sqNorm_eq, ha]
      · simp [nph1_sqNorm_eq]; exact ha'
      · rintro ⟨-, -, h⟩; simp at h; linarith⟩
  have hnn : (nphWneg P).Nonempty :=
    ⟨((0 : E3), (((-a : ℝ) : ℂ), (0 : ℂ))), by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [nph1_sqNorm_eq, ha]
      · simp [nph1_sqNorm_eq]; exact ha'
      · rintro ⟨-, -, h⟩; simp at h; linarith⟩
  obtain ⟨f₁, hf₁⟩ := nph_piece P D A Fm (nph1_isOpen_Wpos P) (fun q hq => hq.1) (nph1_Wpos_simplyConnected P) hnp hloc
  obtain ⟨f₂, hf₂⟩ := nph_piece P D A Fm (nph1_isOpen_Wneg P) (fun q hq => hq.1) (nph1_Wneg_simplyConnected P) hnn hloc
  have hIo : IsOpen (nphWpos P ∩ nphWneg P) := (nph1_isOpen_Wpos P).inter (nph1_isOpen_Wneg P)
  obtain ⟨c, hc⟩ := nph_solution_unique P D hIo (nph1_inter_preconnected P)
    (hf₁.mono Set.inter_subset_left) (hf₂.mono Set.inter_subset_right)
  have hg₂ : LSol P D A Fm (nphWneg P) (fun q => D.rot (-c) (f₂ q)) := LSol.rot (nph1_isOpen_Wneg P) hf₂ (-c)
  classical
  let F : E3 × C2 → D.P := fun q => if q ∈ nphWpos P then f₁ q else D.rot (-c) (f₂ q)
  have hF : LSol P D A Fm (tubeDom P) F := by
    rw [nph1_union P]
    refine LSol.of_union (nph1_isOpen_Wpos P) (nph1_isOpen_Wneg P) hf₁ hg₂ F (fun q hq => if_pos hq) fun q hq => ?_
    by_cases h : q ∈ nphWpos P
    · simp only [F, if_pos h]
      rw [hc q ⟨h, hq⟩, ← D.rot_add]; simp [D.rot_zero]
    · simp only [F, if_neg h]
  exact ⟨F, hF, nph_solution_circle P D A Fm hF⟩

/-- **The connection charts** (`NearPlaneDoubled1.exists_preChart_of_connection`, primed copy proved from the lemmas above;
same statement). -/
theorem exists_preChart_of_connection' (P : Params) {F' : Form2} (D : BulkDatum P F')
    (A : Fam → E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (hA : ∀ Fm, ContDiffOn ℝ ∞ (A Fm) {p | ‖p.2‖ < P.r1})
    (hrad : ∀ Fm n X, A Fm (n, X) (0, X) = 0)
    (hdA : ∀ Fm, ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ (A Fm) p u v - fderiv ℝ (A Fm) p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * P.gs * solidAngleT p u v) :
    ∃ C : PreChart P D, C.A = A := by
  choose f hf hcirc using fun Fm => nph_exists_lift P D (A Fm) (hA Fm) Fm (hdA Fm)
  exact ⟨{
    lift := f
    lift_smooth := fun Fm => (hf Fm).1
    lift_proj := fun Fm q hq => (hf Fm).2.1 q hq
    lift_circle := fun Fm q α hq => hcirc Fm q hq α
    A := A
    A_smooth := hA
    A_radial := hrad
    lift_theta := fun Fm q hq v => (hf Fm).2.2 q hq v }, rfl⟩

end EinsteinSmallDiameter.Construction.PrequantumCert
