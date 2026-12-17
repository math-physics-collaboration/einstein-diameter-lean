import EinsteinSmallDiameter.Construction.NearPlaneDoubled2
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux1
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux2
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux8
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux9
import EinsteinSmallDiameter.Construction.NearPlaneHard3

/-!
# Near-plane charts of the doubled bulk, part 3: from a chart system to `NearPlaneData'`

Step (5) of the plan of `nearPlaneData'_of_doubled`: define `ν F (n, endMap z) := [lift F (n, z)]` and deduce the fields
of `NearPlaneData`. The properties of `ν` are separate lemmas, each taking `ν` with the overlap formula `NuLift` and the
convention `NuJunk` (the constant value off `{R < g_s r_Y}`, where `ν` is not meaningful but `ν_invariant` is required
for all `q`) as hypotheses.
-/

open scoped ContDiff Manifold
open Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

variable {P : Params} {AH : AtiyahHitchinData} {F' : Form2}

/-- **Lemma: the curvature of a prequantum datum over `H°` is closed.** `d(dθ) = 0` and `dθ = proj^*F'`
give `proj^*(dF') = 0`; pulling back by a local section `s` (`local_section`, `proj ∘ s = id`) gives `dF' = 0` on its domain,
and every point of `H°` has one. -/
theorem form_closed_of_datum (D : BulkDatum P F') : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F' = 0 := by
  have h0 : TauCeti.SmoothForm.mpullback D.proj D.proj_smooth
      (TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F') = 0 := by
    rw [← TauCeti.SmoothForm.mextDerivₗ_mpullback, ← D.dθ]
    exact (TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1
      (TauCeti.SmoothForm.isClosed_mextDerivₗ _)
  apply Subtype.ext
  funext b
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨U, hU, s, hs, hsec⟩ := D.local_section b
  have hsb : ContMDiffAt 𝓘(ℝ, E6) 𝓘(ℝ, E7) ∞ s b := hs.contMDiffAt hU
  have hev : (D.proj ∘ s) =ᶠ[𝓝 b] id := by
    filter_upwards [hU] with x hx using hsec x hx
  have hcomp : (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) D.proj (s b)).comp (mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E7) s b) =
      ContinuousLinearMap.id ℝ _ := by
    have h1 := mfderiv_comp b ((D.proj_smooth (s b)).mdifferentiableAt (by simp))
      (hsb.mdifferentiableAt (by simp))
    rw [← h1, hev.mfderiv_eq]
    exact mfderiv_id
  have key := congrArg (fun φ => φ.val (s b) (fun i => mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E7) s b (v i))) h0
  simp only [TauCeti.SmoothForm.mpullback_apply] at key
  have hb : D.proj (s b) = b := hsec b (mem_of_mem_nhds hU)
  have hv : ∀ i, mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) D.proj (s b) (mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E7) s b (v i)) = v i :=
    fun i => by
      have := congrArg (fun L => L (v i)) hcomp
      exact this
  simp only [hv] at key
  have tr : ∀ (c : HcircOpens) (hc : c = b) (G : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ (2 + 1)),
      G.val c (fun i => v i) = G.val b v := by
    intro c hc G
    subst hc
    rfl
  have := (tr _ hb (TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F')).symm.trans key
  simpa using this

/-- The overlap formula `ν F (n, endMap z) = [lift F (n, z)]` on `{R₁ < |z|², R < g_s|z|²}`. -/
def NuLift (D : BulkDatum P F') (lift : Fam → E3 × C2 → D.P) (ν : Fam → CoreCover P AH → Bulk D) : Prop :=
  ∀ Fm (q : CoreCover P AH) z, q.1.2 = AH.endMap z → AH.R₁ < sqNorm z → P.R < P.gs * sqNorm z →
    ∃ p : BulkCover D, (p : D.P) = lift Fm (q.1.1, z) ∧ ν Fm q = Quotient.mk _ p

/-- `ν` is constant (one junk value) off `{R < g_s r_Y}`. -/
def NuJunk (D : BulkDatum P F') (ν : Fam → CoreCover P AH → Bulk D) : Prop :=
  ∃ x₀ : Bulk D, ∀ Fm (q : CoreCover P AH), ¬ P.R < P.gs * AH.r q.1.2 → ν Fm q = x₀

/-- a point of `CoreCover` with `R < g_s r` is `(n, endMap z)` with `z` in the overlap. -/
theorem npd_core_pre (hR : P.gs * AH.R₁ < P.R) (q : CoreCover P AH) (h : P.R < P.gs * AH.r q.1.2) :
    ∃ z, q.1.2 = AH.endMap z ∧ AH.R₁ < sqNorm z ∧ P.R < P.gs * sqNorm z ∧
      (q.1.1, z) ∈ tubeDom P ∧ AH.r q.1.2 = sqNorm z := by
  have hg := P.gs_pos
  have hr : AH.R₁ < AH.r q.1.2 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  obtain ⟨z, hz, hez⟩ := AH.endMap_surj _ hr
  have hrz : AH.r q.1.2 = sqNorm z := by rw [← hez, AH.r_endMap z hz]
  refine ⟨z, hez.symm, hz, by rw [← hrz]; exact h, ⟨by linarith [AH.two_lt_R₁], ?_⟩, hrz⟩
  rw [← hrz]; exact q.2

theorem npd_sqNorm_nonneg (z : C2) : 0 ≤ sqNorm z :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- `r(π̃ lift(n, z)) = g_s |z|²` on the tube. -/
theorem npd_rTot_lift (D : BulkDatum P F') (C : ChartSystem P D) (Fm : Fam) (q : E3 × C2)
    (hq : q ∈ tubeDom P) : rTot D (C.lift Fm q) = P.gs * sqNorm q.2 := by
  unfold rTot
  rw [C.lift_proj Fm q hq]
  have hn : ‖P.gs • Xt q.2‖ = P.gs * sqNorm q.2 := by
    rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg P.gs_pos.le]
  rw [npd_rmin_chartF P Fm _ _ (by rw [hn]; exact hq.2), hn]

theorem npd_I_pow (k : ℕ) :
    Complex.I ^ k = Complex.exp (((k : ℝ) * (Real.pi / 2) : ℝ) * Complex.I) := by
  have h : Complex.I ^ k = Complex.exp (Real.pi / 2 * Complex.I) ^ k := by
    rw [Complex.exp_pi_div_two_mul_I]
  rw [h, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem npd_sqNorm_Jq (z : C2) : sqNorm (Jq z) = sqNorm z := by
  simp [sqNorm, Jq, EndModel.J, add_comm]

theorem npd_lift_Ipow (D : BulkDatum P F') (C : ChartSystem P D) (Fm : Fam) (n : E3) (z : C2)
    (hq : (n, z) ∈ tubeDom P) (k : ℕ) :
    C.lift Fm (n, Complex.I ^ k • z) = C.lift Fm (n, z) := by
  rw [npd_I_pow, C.lift_circle Fm (n, z) _ hq]
  have : 4 * ((k : ℝ) * (Real.pi / 2)) = ((k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [this, rot_int_mul_two_pi]

/-- Two points of the overlap with the same `endMap` have lifts in the same `Π̂`-orbit. -/
theorem npd_lift_Q8 (D : BulkDatum P F') (C : ChartSystem P D) (Fm : Fam) (n : E3) (z z' : C2)
    (hq : (n, z) ∈ tubeDom P) (h : Q8Rel z z') :
    ∃ g : Pihat, C.lift Fm (n, z') = D.lift g (C.lift Fm (n, z)) := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨1, by rw [h, npd_lift_Ipow D C Fm n z hq, D.lift_one]⟩
  · obtain ⟨g, -, hg⟩ := exists_reflection P Fm
    have hqJ : (n, Jq z) ∈ tubeDom P := by
      refine ⟨?_, ?_⟩ <;> simp only [npd_sqNorm_Jq] <;> [exact hq.1; exact hq.2]
    refine ⟨g, ?_⟩
    rw [h, npd_lift_Ipow D C Fm n (Jq z) hqJ, C.lift_sigma Fm g hg (n, z) hq]


/-- **Lemma: `ν` exists with the overlap formula.** `ν F q := [lift F (n, z)]` for `q = (n, endMap z)` with
`R₁ < |z|²`, `R < g_s|z|²` (then `g_s|z|² < r₁` because `q ∈ CoreCover`), junk constant otherwise.

Proof plan: `lift F (n, z) ∈ BulkCover` since `r(π̃ lift) = rmin(chartF(n, g_s Xt z)) = g_s|z|² > R` (`lift_proj`,
`rmin_chartF`: for `|X| < r₁ ≤ L_T/4` the nearest plane is the base plane, by `tube_bounds`/`tubes_disjoint`); two preimages `z, z'`
of the same `endMap` value are `Q₈`-related (`endMap_eq_iff`): `z' = iᵏ z` gives the same `lift` (`lift_circle` with
`α = kπ/2`, `rot_{2πk} = id`), `z' = iᵏ J z` gives `σ̂ lift(n, z)` (`lift_sigma`), the same point of `Bulk` since `σ̂ ∈ Π̂` acts
trivially on the quotient; the junk value needs `Bulk D` nonempty (the image of one `lift`, `AH.two_lt_R₁`, `hR`). -/
theorem exists_nu (hR : P.gs * AH.R₁ < P.R) (D : BulkDatum P F') (C : ChartSystem P D) :
    ∃ ν : Fam → CoreCover P AH → Bulk D, NuLift D C.lift ν ∧ NuJunk D ν := by
  classical
  have hg := P.gs_pos
  have hmemc : ∀ Fm (n : E3) z, (n, z) ∈ tubeDom P → P.R < P.gs * sqNorm z →
      P.R < rTot D (C.lift Fm (n, z)) := by
    intro Fm n z hq h
    rw [npd_rTot_lift D C Fm _ hq]; exact h
  have hqt : ∀ (q : CoreCover P AH) z, q.1.2 = AH.endMap z → AH.R₁ < sqNorm z →
      (q.1.1, z) ∈ tubeDom P := by
    intro q z hez h1
    refine ⟨by linarith [AH.two_lt_R₁], ?_⟩
    have := q.2
    have hrz : AH.r q.1.2 = sqNorm z := by rw [hez, AH.r_endMap z h1]
    show P.gs * sqNorm z < P.r1
    rw [← hrz]; exact this
  -- a base point of the bulk
  set s0 : ℝ := (P.R + P.r1) / (2 * P.gs) with hs0
  have hs0pos : 0 < s0 := by
    have := P.R_pos; have := P.r1_pos; positivity
  let z0 : C2 := ((Real.sqrt s0 : ℝ), 0)
  have hz0 : sqNorm z0 = s0 := by
    simp [z0, sqNorm, Complex.normSq_ofReal, Real.mul_self_sqrt hs0pos.le]
  have hgs0 : P.gs * s0 = (P.R + P.r1) / 2 := by
    rw [hs0]; field_simp
  have hq0 : ((0 : E3), z0) ∈ tubeDom P := by
    refine ⟨by rw [hz0]; exact hs0pos, ?_⟩
    show P.gs * sqNorm z0 < P.r1
    rw [hz0, hgs0]; linarith [P.R_lt_r1]
  have hr0 : P.R < P.gs * sqNorm z0 := by
    rw [hz0, hgs0]; linarith [P.R_lt_r1]
  let x₀ : Bulk D := Quotient.mk _ (⟨C.lift Fam.F0 (0, z0), hmemc Fam.F0 0 z0 hq0 hr0⟩ : BulkCover D)
  let ν : Fam → CoreCover P AH → Bulk D := fun Fm q =>
    if h : ∃ z, q.1.2 = AH.endMap z ∧ AH.R₁ < sqNorm z ∧ P.R < P.gs * sqNorm z then
      Quotient.mk _ (⟨C.lift Fm (q.1.1, h.choose),
        hmemc Fm _ _ (hqt q _ h.choose_spec.1 h.choose_spec.2.1) h.choose_spec.2.2⟩ : BulkCover D)
    else x₀
  refine ⟨ν, ?_, x₀, ?_⟩
  · intro Fm q z hez h1 h2
    have h : ∃ z, q.1.2 = AH.endMap z ∧ AH.R₁ < sqNorm z ∧ P.R < P.gs * sqNorm z := ⟨z, hez, h1, h2⟩
    have hq := hqt q z hez h1
    refine ⟨⟨C.lift Fm (q.1.1, z), hmemc Fm _ _ hq h2⟩, rfl, ?_⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    obtain ⟨hc1, hc2, hc3⟩ := h.choose_spec
    have hQ : Q8Rel h.choose z :=
      (AH.endMap_eq_iff _ _ hc2 h1).1 (hc1.symm.trans hez)
    obtain ⟨g, hg'⟩ := npd_lift_Q8 D C Fm q.1.1 h.choose z (hqt q _ hc1 hc2) hQ
    exact (Quotient.sound ((MulAction.orbitRel_apply).2 ⟨g, Subtype.ext hg'.symm⟩)).symm
  · intro Fm q hq
    show dite _ _ _ = _
    rw [dif_neg]
    rintro ⟨z, hez, h1, h2⟩
    apply hq
    rw [hez, AH.r_endMap z h1]; exact h2

/-- **Lemma: `ν` preserves the radius** `r_bulk(ν F q) = g_s r_Y(q)` on `{R < g_s r_Y}`
(`lift_proj`, `rmin_chartF`, `AH.r_endMap`). -/
theorem nu_radius (hR : P.gs * AH.R₁ < P.R) (D : BulkDatum P F') (C : ChartSystem P D)
    (ν : Fam → CoreCover P AH → Bulk D) (hν : NuLift D C.lift ν) :
    ∀ Fm (q : CoreCover P AH), P.R < P.gs * AH.r q.1.2 → rBulk D (ν Fm q) = P.gs * AH.r q.1.2 := by
  intro Fm q h
  obtain ⟨z, hez, h1, h2, hmem, hrz⟩ := npd_core_pre hR q h
  obtain ⟨p, hp, hνq⟩ := hν Fm q z hez h1 h2
  rw [hνq]
  show rTot D p.1 = _
  unfold rTot
  have hproj := C.lift_proj Fm _ (show ((q.1.1, z) : E3 × C2) ∈ tubeDom P from hmem)
  rw [← hp] at hproj
  rw [hproj, hrz]
  have hz0 : 0 ≤ sqNorm z := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hn : ‖P.gs • Xt z‖ = P.gs * sqNorm z := by
    rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg P.gs_pos.le]
  rw [npd_rmin_chartF P Fm _ _ (by rw [hn]; exact hmem.2), hn]

/-- **Lemma: `ν` is invariant under `Π_σ`.** `g • (n, endMap z) = (coreN g n, endMap (L z))` with `L ∈ SU(2)`
covering `rho g` (`AH.endMap_rot`; existence of `L`: the four elements of `D₂` lift to `(z₁, z₂) ↦ (i z₁, −i z₂)` etc.), and
`lift(coreN g n, L z) = D.lift (Φ_F g Φ_F⁻¹) (lift(n, z))` by `C.lift_pi`; the lifted element of `Π̂` acts trivially on
`Bulk` (orbit relation). Off `{R < g_s r_Y}` both sides are the junk value (`NuJunk`, and `g` preserves `r_Y`:
`AH.rot (rho g)` preserves `AH.r`). -/
theorem nu_invariant (hR : P.gs * AH.R₁ < P.R) (D : BulkDatum P F') (C : ChartSystem P D)
    (ν : Fam → CoreCover P AH → Bulk D) (hν : NuLift D C.lift ν) (hj : NuJunk D ν) :
    ∀ Fm (g : coreGroup) (q : CoreCover P AH), ν Fm (g • q) = ν Fm q := by
  intro Fm g q
  obtain ⟨x₀, hx₀⟩ := hj
  have hgq : ((g • q : CoreCover P AH) : E3 × AH.Y) = (coreN g.1 q.1.1, AH.rot (rho g) q.1.2) :=
    coe_smul_coreCover P AH g q
  by_cases h : P.R < P.gs * AH.r q.1.2
  · obtain ⟨z, hez, h1, h2, hmem, hrz⟩ := npd_core_pre hR q h
    obtain ⟨L, hL1, hL2, hL3, hL4⟩ := npd_exists_L g
    have hend : (g • q : CoreCover P AH).1.2 = AH.endMap (L z) := by
      rw [hgq]
      show AH.rot (rho g) q.1.2 = _
      rw [hez, AH.endMap_rot L (rho g) hL1 hL2 hL3 hL4 z h1]
    have h1' : AH.R₁ < sqNorm (L z) := by rw [hL1]; exact h1
    have h2' : P.R < P.gs * sqNorm (L z) := by rw [hL1]; exact h2
    obtain ⟨p', hp', hν'⟩ := hν Fm (g • q) (L z) hend h1' h2'
    obtain ⟨p, hp, hνp⟩ := hν Fm q z hez h1 h2
    obtain ⟨hh, -, hlift⟩ := C.lift_pi Fm g L hL1 hL2 hL3 hL4 (q.1.1, z) hmem
    rw [hν', hνp]
    have hq1 : (g • q : CoreCover P AH).1.1 = coreN g.1 q.1.1 := by rw [hgq]
    have : p' = hh • p := Subtype.ext (by
      rw [hp', hq1]
      show _ = D.lift hh p.1
      rw [hp]; exact hlift)
    rw [this]
    exact Quotient.sound ((MulAction.orbitRel_apply (G := Pihat) (a := hh • p) (b := p)).2 ⟨hh, rfl⟩)
  · have h' : ¬ P.R < P.gs * AH.r (g • q : CoreCover P AH).1.2 := by
      rw [hgq]
      show ¬ P.R < P.gs * AH.r (AH.rot (rho g) q.1.2)
      rw [AH.r_rot]; exact h
    rw [hx₀ Fm _ h', hx₀ Fm _ h]

/-- **Lemma: `ν F` is a local diffeomorphism on `{R < g_s r_Y}`** (locally `ν F = [lift F (n, ·)] ∘ (id × endMap⁻¹)`,
`endMap_localDiffeo`; `lift` is a local diffeomorphism on the tube: a smooth bundle chart covering the diffeomorphism
`(n, z) ↦ (n, g_s Xt z)` of `ℝ³ × ℂ²/μ₄` onto the base, equivariant for the circle, with the quotient map `BulkCover → Bulk`
a local diffeomorphism, `TauCeti.instIsManifoldQuotient`). -/
theorem nu_localDiffeo (hR : P.gs * AH.R₁ < P.R) (D : BulkDatum P F') (C : ChartSystem P D)
    (ν : Fam → CoreCover P AH → Bulk D) (hν : NuLift D C.lift ν) :
    ∀ Fm, IsLocalDiffeomorphOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (ν Fm) {q : CoreCover P AH | P.R < P.gs * AH.r q.1.2} := by
  intro Fm ⟨q, hq⟩
  have hq' : P.R < P.gs * AH.r q.1.2 := hq
  obtain ⟨z, hez, h1, h2, hmem, hrz⟩ := npd_core_pre hR q hq'
  let Wset : Set (E3 × C2) := {w | w ∈ tubeDom P ∧ AH.R₁ < sqNorm w.2 ∧ P.R < P.gs * sqNorm w.2}
  have hWo : IsOpen Wset := by
    have hc : Continuous (fun w : E3 × C2 => sqNorm w.2) := by unfold sqNorm; fun_prop
    exact (npd_isOpen_tubeDom P).inter ((isOpen_lt continuous_const hc).inter
      (isOpen_lt continuous_const (continuous_const.mul hc)))
  let W : TopologicalSpace.Opens (E3 × C2) := ⟨Wset, hWo⟩
  have hg := P.gs_pos
  let a : W → CoreCover P AH := fun w => ⟨(w.1.1, AH.endMap w.1.2), by
    show P.gs * AH.r (AH.endMap w.1.2) < P.r1
    rw [AH.r_endMap _ w.2.2.1]; exact w.2.1.2⟩
  let b : W → BulkCover D := fun w => ⟨C.lift Fm w.1, by
    show P.R < rTot D (C.lift Fm w.1)
    rw [npd_rTot_lift D C Fm w.1 w.2.1]; exact w.2.2.2⟩
  have hab : ∀ w : W, ν Fm (a w) = Quotient.mk _ (b w) := by
    intro w
    obtain ⟨p, hp, hνp⟩ := hν Fm (a w) w.1.2 rfl w.2.2.1 w.2.2.2
    rw [hνp]
    congr 1
    exact Subtype.ext hp
  -- local diffeo statements
  have hvalW : ∀ w : W, IsLocalDiffeomorphAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E3 × C2) ∞ (Subtype.val : W → E3 × C2) w :=
    fun w => TauCeti.isLocalDiffeomorph_subtype_val w
  -- `a` is a local diffeomorphism
  have hPsi : ∀ w : W, IsLocalDiffeomorphAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞
      (fun w : E3 × C2 => (w.1, AH.endMap w.2) : E3 × C2 → E3 × AH.Y) w.1 :=
    fun w => npd8_Psi_localDiffeo (AH := AH) w.1 w.2.2.1
  have hva : ∀ w : W, IsLocalDiffeomorphAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞
      ((Subtype.val : CoreCover P AH → E3 × AH.Y) ∘ a) w := fun w =>
    IsLocalDiffeomorphAt.comp (hf := hvalW w) (hg := hPsi w)
  have hvalC : ∀ x : CoreCover P AH, IsLocalDiffeomorphAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞
      (Subtype.val : CoreCover P AH → E3 × AH.Y) x := fun x => TauCeti.isLocalDiffeomorph_subtype_val x
  have hcont_a : ∀ w : W, ContinuousAt a w := by
    intro w
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    exact (hva w).contMDiffAt.continuousAt
  have ha : ∀ w : W, IsLocalDiffeomorphAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ a w := fun w =>
    IsLocalDiffeomorphAt.of_comp_left (hva w) (hvalC (a w)) (hcont_a w)
  -- `b` is a local diffeomorphism
  have hlift : ∀ w : W, IsLocalDiffeomorphAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (C.lift Fm) w.1 :=
    fun w => npd7_lift_localDiffeo D C.toPreChart Fm w.1 w.2.1
  have hvb : ∀ w : W, IsLocalDiffeomorphAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞
      ((Subtype.val : BulkCover D → D.P) ∘ b) w := fun w =>
    IsLocalDiffeomorphAt.comp (hf := hvalW w) (hg := hlift w)
  have hvalB : ∀ x : BulkCover D, IsLocalDiffeomorphAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞
      (Subtype.val : BulkCover D → D.P) x := fun x => TauCeti.isLocalDiffeomorph_subtype_val x
  have hcont_b : ∀ w : W, ContinuousAt b w := by
    intro w
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    exact (hvb w).contMDiffAt.continuousAt
  have hb : ∀ w : W, IsLocalDiffeomorphAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ b w := fun w =>
    IsLocalDiffeomorphAt.of_comp_left (hvb w) (hvalB (b w)) (hcont_b w)
  have hmk : ∀ x : BulkCover D, IsLocalDiffeomorphAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞
      (Quotient.mk (MulAction.orbitRel Pihat (BulkCover D))) x := fun x =>
    TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E7)) (n := ∞) (G := Pihat) (M := BulkCover D) x
  have hc : ∀ w : W, IsLocalDiffeomorphAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (ν Fm ∘ a) w := by
    intro w
    have : (ν Fm ∘ a) = (Quotient.mk (MulAction.orbitRel Pihat (BulkCover D))) ∘ b := funext hab
    rw [this]
    exact IsLocalDiffeomorphAt.comp (hf := hb w) (hg := hmk (b w))
  have hw0 : (q.1.1, z) ∈ Wset := ⟨hmem, h1, h2⟩
  have hqa : a ⟨(q.1.1, z), hw0⟩ = q := Subtype.ext (Prod.ext rfl hez.symm)
  have := IsLocalDiffeomorphAt.of_comp_right (hc ⟨(q.1.1, z), hw0⟩) (ha ⟨(q.1.1, z), hw0⟩)
  rw [hqa] at this
  exact this

/-- **Lemma: injectivity modulo `Π_σ`, and the four families do not overlap.** `ν F q = ν F' q'` means
`lift F (n, z)` and `D.lift h (lift F' (n', z'))` have the same base point, `h ∈ Π̂`: `chartF F (n, g_s Xt z) =
h · chartF F' (n', g_s Xt z')`, same radius, so the points lie in the same tube of the plane `h(P_{F'})`;
`tubes_disjoint`, `tubes_same_family`, `Pihat_core`/`rPlane_Pihat` give `F = F'` and `h P_{F'} = P_F`, `h ∈ Π_σ·(stabiliser
of ...)`, then `lift_pi` (with `L`) and injectivity of `lift` modulo `Q₈` bring `(n', z')` to `(coreN g n, L z)`; the conclusion
`g • q = q'` follows from `endMap_eq_iff` and `endMap_rot`. -/
theorem nu_inj (hR : P.gs * AH.R₁ < P.R) (D : BulkDatum P F') (C : ChartSystem P D)
    (ν : Fam → CoreCover P AH → Bulk D) (hν : NuLift D C.lift ν) :
    ∀ Fm Fm' (q q' : CoreCover P AH), P.R < P.gs * AH.r q.1.2 → P.R < P.gs * AH.r q'.1.2 →
      ν Fm q = ν Fm' q' → Fm = Fm' ∧ ∃ g : coreGroup, g • q = q' := by
  intro Fm Fm' q q' h h' e
  obtain ⟨z, hez, h1, h2, hmem, hrz⟩ := npd_core_pre hR q h
  obtain ⟨z', hez', h1', h2', hmem', hrz'⟩ := npd_core_pre hR q' h'
  obtain ⟨p, hp, hνq⟩ := hν Fm q z hez h1 h2
  obtain ⟨p', hp', hνq'⟩ := hν Fm' q' z' hez' h1' h2'
  rw [hνq, hνq'] at e
  have horb := Quotient.exact e
  obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply (G := Pihat)).1 horb
  have hl : C.lift Fm (q.1.1, z) = D.lift g (C.lift Fm' (q'.1.1, z')) := by
    rw [← hp, ← hp', ← hg]; rfl
  obtain ⟨hF, g0, L, hL1, hL2, hL3, hL4, hn, z'', hz'', k, hk⟩ :=
    nph_nuinj_core D C hmem hmem' g hl
  refine ⟨hF, g0⁻¹, ?_⟩
  have hcoe : ((g0 • q' : CoreCover P AH) : E3 × AH.Y) = (coreN g0.1 q'.1.1, AH.rot (rho g0) q'.1.2) :=
    coe_smul_coreCover P AH g0 q'
  have h1L : AH.R₁ < sqNorm (L z') := by rw [hL1]; exact h1'
  have h1L'' : AH.R₁ < sqNorm (L z'') := by
    rcases hz'' with rfl | rfl
    · exact h1L
    · rw [hL1, npd_sqNorm_Jq0]; exact h1'
  have e1 : AH.endMap (L z'') = AH.endMap z := by
    rw [AH.endMap_eq_iff _ _ h1L'' h1]
    exact ⟨k, Or.inl hk⟩
  have e2 : AH.endMap (L z') = AH.endMap (L z'') := by
    rcases hz'' with rfl | rfl
    · rfl
    · rw [hL3, AH.endMap_eq_iff _ _ h1L (by rw [← hL3, hL1, npd_sqNorm_Jq0]; exact h1')]
      exact ⟨0, Or.inr (by simp)⟩
  have hq0 : g0 • q' = q := by
    apply Subtype.ext
    rw [hcoe]
    refine Prod.ext ?_ ?_
    · exact hn
    · show AH.rot (rho g0) q'.1.2 = q.1.2
      rw [hez', ← AH.endMap_rot L (rho g0) hL1 hL2 hL3 hL4 z' h1', e2, e1, hez]
  rw [← hq0, inv_smul_smul]

/-- **Lemma: surjectivity onto `{r_bulk < r₁}`**: every bulk point `[p]` with `r < r₁` is `ν F (n, endMap z)`:
`π̃ p` is in the tube of some plane of some family (`rmin < r₁`, `tube_bounds`), `Γ` is transitive on the planes of a family
(`lem_planes_d_transitive`), so some `h ∈ Π̂` moves it into the tube of the base plane of `F`; there
`π̃ p = chartF(n, X)` with `0 < |X| < r₁`; `X = g_s Xt z` for `z ∈ ℂ²` (the Hopf map is onto `ℝ³`, `xh`), `p` and
`lift F (n, z)` lie in the same fibre (`lift_proj`), hence differ by a rotation (`fibre_orbit`), which is `lift_circle`
(`rot_t = rot_{4α}`, `α = t/4`); and `endMap_surj` gives `y`, `r_Y = |z|²`, `q = (n, y)` is in `CoreCover`. -/
theorem nu_surj (hR : P.gs * AH.R₁ < P.R) (D : BulkDatum P F') (C : ChartSystem P D)
    (ν : Fam → CoreCover P AH → Bulk D) (hν : NuLift D C.lift ν) :
    ∀ x : Bulk D, rBulk D x < P.r1 → ∃ (Fm : Fam) (q : CoreCover P AH), P.R < P.gs * AH.r q.1.2 ∧ ν Fm q = x := by
  intro x hx
  induction x using Quotient.inductionOn with
  | h p =>
  have hg := P.gs_pos
  have hxr : rBulk D (Quotient.mk _ p) = rmin P.L2 P.L3 P.LT ((D.proj p.1 : HcircOpens) : H) := rfl
  have hRp : P.R < rmin P.L2 P.L3 P.LT ((D.proj p.1 : HcircOpens) : H) := p.2
  rw [hxr] at hx
  obtain ⟨Fm, π, n, X, hπ, hπy, hXn⟩ := npd_move P _ hx
  let g : Pihat := ⟨π, hπ⟩
  have hXR : P.R < ‖X‖ := by rw [hXn]; exact hRp
  have hXr1 : ‖X‖ < P.r1 := by rw [hXn]; exact hx
  -- the point z
  obtain ⟨z, hz⟩ := npd_xh_surj ![P.gs⁻¹ * X 2, P.gs⁻¹ * X 0, -(P.gs⁻¹ * X 1)]
  have hXt : Xt z = P.gs⁻¹ • X := by
    ext i
    fin_cases i
    · simp [Xt, hz]
    · simp [Xt, hz]
    · simp [Xt, hz]
  have hXt' : P.gs • Xt z = X := by rw [hXt, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  have hsq : sqNorm z = P.gs⁻¹ * ‖X‖ := by
    rw [← npd_norm_Xt, hXt, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hg.le)]
  have hgsq : P.gs * sqNorm z = ‖X‖ := by rw [hsq, ← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul]
  have hmem : (n, z) ∈ tubeDom P := by
    refine ⟨?_, by show P.gs * sqNorm z < P.r1; rw [hgsq]; exact hXr1⟩
    rw [hsq]; exact mul_pos (inv_pos.2 hg) (lt_trans P.R_pos hXR)
  have hprojg : ((D.proj (D.lift g p.1) : HcircOpens) : H) = chartF P Fm n X := by
    rw [← hπy]; simp [D.proj_lift, actPihat_apply_coe, g]
  have hprojl : ((D.proj (C.lift Fm (n, z)) : HcircOpens) : H) = chartF P Fm n X := by
    rw [C.lift_proj Fm (n, z) hmem]; simp only [hXt']
  obtain ⟨t, ht⟩ := D.fibre_orbit (D.lift g p.1) (C.lift Fm (n, z))
    (Subtype.ext (hprojg.trans hprojl.symm))
  set z' : C2 := Complex.exp (((-(t / 4) : ℝ)) * Complex.I) • z with hz'
  have hsq' : sqNorm z' = sqNorm z := npd_sqNorm_phase _ _
  have hlz' : C.lift Fm (n, z') = D.lift g p.1 := by
    rw [hz', C.lift_circle Fm (n, z) _ hmem, ht, ← D.rot_add]
    have : 4 * (-(t / 4)) + t = 0 := by ring
    rw [this, D.rot_zero]
  have hR1 : AH.R₁ < sqNorm z' := by
    by_contra hc
    rw [not_lt] at hc
    have : P.gs * sqNorm z' = ‖X‖ := by rw [hsq', hgsq]
    nlinarith
  have hR2 : P.R < P.gs * sqNorm z' := by rw [hsq', hgsq]; exact hXR
  have hcore : P.gs * AH.r (AH.endMap z') < P.r1 := by
    rw [AH.r_endMap z' hR1, hsq', hgsq]; exact hXr1
  let q : CoreCover P AH := ⟨(n, AH.endMap z'), hcore⟩
  obtain ⟨p0, hp0, hν0⟩ := hν Fm q z' rfl hR1 hR2
  refine ⟨Fm, q, ?_, ?_⟩
  · show P.R < P.gs * AH.r (AH.endMap z')
    rw [AH.r_endMap z' hR1]; exact hR2
  · rw [hν0]
    have h1 : p0 = g • p := Subtype.ext (by rw [hp0]; exact hlz')
    rw [h1]
    exact Quotient.sound ((MulAction.orbitRel_apply (G := Pihat) (a := g • p) (b := p)).2 ⟨g, rfl⟩)

/-- **From a chart system to `NearPlaneData'`** (assembled from the lemmas above). -/
theorem nearPlaneData'_of_chartSystem (hR : P.gs * AH.R₁ < P.R) (D : BulkDatum P F') (C : ChartSystem P D) :
    Nonempty (NearPlaneData' (AH := AH) D) := by
  obtain ⟨ν, hν, hj⟩ := exists_nu hR D C
  exact ⟨{
    ν := ν
    ν_localDiffeo := nu_localDiffeo hR D C ν hν
    ν_invariant := nu_invariant hR D C ν hν hj
    ν_radius := nu_radius hR D C ν hν
    ν_inj := fun Fm Fm' q q' h h' e => nu_inj hR D C ν hν Fm Fm' q q' h h' e
    ν_surj := nu_surj hR D C ν hν
    lift := C.lift
    lift_smooth := C.lift_smooth
    lift_proj := C.lift_proj
    lift_circle := C.lift_circle
    lift_sigma := C.lift_sigma
    nu_lift := fun Fm q z h1 h2 h3 => hν Fm q z h1 h2 h3
    A := C.A
    A_smooth := C.A_smooth
    A_radial := C.A_radial
    lift_theta := C.lift_theta }⟩

end EinsteinSmallDiameter.Construction.PrequantumCert
