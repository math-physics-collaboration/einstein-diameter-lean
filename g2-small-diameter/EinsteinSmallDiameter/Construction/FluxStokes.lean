import EinsteinSmallDiameter.Construction.PrequantumAnalytic

/-!
# Flux node, part 1: Stokes on the standard 3-simplex

Everything here lives in the parameter space `R3 = Fin 3 → ℝ` of a
tetrahedron. The boundary of the standard simplex `[0, e₀, e₁, e₂]` is taken in the order of
`plInt_cone_boundary` (apex `c ↦ 0`, `p, q, r ↦ e₀, e₁, e₂`):
`bdry3 w = ∫_{[e₀,e₁,e₂]} w − ∫_{[0,e₁,e₂]} w + ∫_{[0,e₀,e₂]} w − ∫_{[0,e₀,e₁]} w`,
each triangle with the parametrisation of `triInt` (`tri3`). With Mathlib's `extDeriv`
(`dw(v₀,v₁,v₂) = Σ (−1)ⁱ D_{vᵢ}w(…v̂ᵢ…)`), Stokes reads `bdry3 w = ∫_{stdTet} dw(e₀,e₁,e₂)`
(`stokes_tet`).

`stokes_tet` is proved here from the lemmas `tet_ftc0/1/2` (Fubini + fundamental theorem of calculus in one
coordinate direction), `stdTri_integral_comp_swap1/2` (two measure-preserving affine bijections of the standard
triangle) and `extDeriv_vE` (the coordinate formula for `extDeriv`).
-/

open scoped ContDiff
open MeasureTheory

namespace EinsteinSmallDiameter.Construction.PrequantumCert.Flux

open EinsteinSmallDiameter.Construction.PrequantumCert

/-- The parameter space of a tetrahedron, `ℝ³ = Fin 3 → ℝ` (sup norm, Lebesgue measure `volume`). -/
abbrev R3 : Type := Fin 3 → ℝ

/-- The standard basis vector `eᵢ` of `R3`. -/
def eR (i : Fin 3) : R3 := Pi.single i 1

/-- The frame `(e₀, e₁, e₂)` on which 3-forms on `R3` are evaluated. -/
def vE : Fin 3 → R3 := ![eR 0, eR 1, eR 2]

/-- The closed standard simplex `{z ≥ 0, z₀ + z₁ + z₂ ≤ 1}`. -/
def stdTet : Set R3 := {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ z 0 + z 1 + z 2 ≤ 1}

/-- The open standard simplex `{z > 0, z₀ + z₁ + z₂ < 1}`. -/
def stdTetOpen : Set R3 := {z | 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 2 ∧ z 0 + z 1 + z 2 < 1}

/-- `∫_{[a,b,c]} w` for a 2-form `w` on `R3`, with the parametrisation `a + s(b − a) + t(c − a)`,
`(s,t) ∈ stdTri`, of `triInt`. -/
noncomputable def tri3 (w : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ) (a b c : R3) : ℝ :=
  ∫ st in stdTri, w (a + st.1 • (b - a) + st.2 • (c - a)) ![b - a, c - a]

/-- The integral of `w` over the oriented boundary `[e₀,e₁,e₂] − [0,e₁,e₂] + [0,e₀,e₂] − [0,e₀,e₁]` of the
standard simplex (the order of `plInt_cone_boundary` with `c, p, q, r ↦ 0, e₀, e₁, e₂`). -/
noncomputable def bdry3 (w : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  tri3 w (eR 0) (eR 1) (eR 2) - tri3 w 0 (eR 1) (eR 2) + tri3 w 0 (eR 0) (eR 2) - tri3 w 0 (eR 0) (eR 1)

/-! ### Elementary facts about the simplices -/

theorem stdTetOpen_subset : stdTetOpen ⊆ stdTet := fun _ h =>
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

/-- `stdTetOpen` is open (finitely many strict inequalities of continuous functions). -/
theorem isOpen_stdTetOpen : IsOpen stdTetOpen := by
  have h0 : Continuous fun z : R3 => z 0 := continuous_apply 0
  have h1 : Continuous fun z : R3 => z 1 := continuous_apply 1
  have h2 : Continuous fun z : R3 => z 2 := continuous_apply 2
  have h3 : Continuous fun z : R3 => z 0 + z 1 + z 2 := by fun_prop
  unfold stdTetOpen
  simp only [Set.ofPred_and]
  exact (isOpen_lt continuous_const h0).inter ((isOpen_lt continuous_const h1).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h3 continuous_const)))

/-- `stdTet` is compact (closed, inside the cube `[0,1]³`; as `isCompact_stdTri`). -/
theorem isCompact_stdTet : IsCompact stdTet := by
  have h0 : Continuous fun z : R3 => z 0 := continuous_apply 0
  have h1 : Continuous fun z : R3 => z 1 := continuous_apply 1
  have h2 : Continuous fun z : R3 => z 2 := continuous_apply 2
  have hc : IsClosed stdTet :=
    (isClosed_le continuous_const h0).inter ((isClosed_le continuous_const h1).inter
      ((isClosed_le continuous_const h2).inter (isClosed_le ((h0.add h1).add h2) continuous_const)))
  refine (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset hc ?_
  rintro z ⟨a, b, c, d⟩ i
  fin_cases i <;> simp <;> constructor <;> linarith

theorem measurableSet_stdTet : MeasurableSet stdTet := isCompact_stdTet.isClosed.measurableSet

/-- Continuous functions are integrable on `stdTet`. -/
theorem integrableOn_stdTet {f : R3 → ℝ} (hf : ContinuousOn f stdTet) : IntegrableOn f stdTet :=
  hf.integrableOn_compact isCompact_stdTet

/-- Continuous functions are integrable on `stdTri`. -/
theorem integrableOn_stdTri {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f stdTri) : IntegrableOn f stdTri :=
  hf.integrableOn_compact isCompact_stdTri

/-! ### The lemmas of Stokes' theorem -/

/-! #### Helpers for the three `tet_ftc` lemmas -/

noncomputable def fluxStokesPsi (i : Fin 3) : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

theorem fluxStokesPsi_mp (i : Fin 3) : MeasurePreserving (fluxStokesPsi i) volume volume := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have h2 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ))
      volume volume := (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact h2.comp h1

theorem fluxStokesPsi_symm0 (x : ℝ) (q : ℝ × ℝ) : (fluxStokesPsi 0).symm (x, q) = ![x, q.1, q.2] := by
  ext j; fin_cases j <;> simp [fluxStokesPsi, MeasurableEquiv.finTwoArrow]
  all_goals rfl

theorem fluxStokesPsi_symm1 (x : ℝ) (q : ℝ × ℝ) : (fluxStokesPsi 1).symm (x, q) = ![q.1, x, q.2] := by
  ext j; fin_cases j <;> simp [fluxStokesPsi, MeasurableEquiv.finTwoArrow]
  all_goals rfl

theorem fluxStokesPsi_symm2 (x : ℝ) (q : ℝ × ℝ) : (fluxStokesPsi 2).symm (x, q) = ![q.1, q.2, x] := by
  ext j; fin_cases j <;> simp [fluxStokesPsi, MeasurableEquiv.finTwoArrow]
  all_goals rfl

theorem fluxStokes_core {U : Set R3} (hU : IsOpen U) (hT : stdTet ⊆ U) {g : R3 → ℝ} (hg : ContDiffOn ℝ 1 g U)
    (ins : ℝ → ℝ × ℝ → R3) (d : R3) (ψ : R3 ≃ᵐ ℝ × (ℝ × ℝ))
    (hψ : ∀ x q, ψ.symm (x, q) = ins x q) (hmp : MeasurePreserving ψ volume volume)
    (hset : ∀ x q, ins x q ∈ stdTet ↔ q ∈ stdTri ∧ 0 ≤ x ∧ x ≤ 1 - q.1 - q.2)
    (hline : ∀ x q, ins x q = ins 0 q + x • d) :
    ∫ z in stdTet, fderiv ℝ g z d = ∫ q in stdTri, (g (ins (1 - q.1 - q.2) q) - g (ins 0 q)) := by
  set F : R3 → ℝ := fun z => fderiv ℝ g z d with hF
  have hFc : ContinuousOn F stdTet := by
    have := hg.continuousOn_fderiv_of_isOpen hU le_rfl
    exact ((ContinuousLinearMap.apply ℝ ℝ d).continuous.comp_continuousOn this).mono hT
  have hFi : IntegrableOn F stdTet := integrableOn_stdTet hFc
  set G : ℝ × (ℝ × ℝ) → ℝ := fun p => F (ψ.symm p) with hG
  set S : Set (ℝ × (ℝ × ℝ)) := {p | p.2 ∈ stdTri ∧ 0 ≤ p.1 ∧ p.1 ≤ 1 - p.2.1 - p.2.2} with hS
  have himg : ψ '' stdTet = S := by
    ext ⟨x, q⟩
    constructor
    · rintro ⟨z, hz, h⟩
      have : z = ins x q := by rw [← hψ, ← h]; simp
      subst this
      exact (hset x q).1 hz
    · intro h
      exact ⟨ins x q, (hset x q).2 h, by rw [← hψ]; simp⟩
  have hGint : IntegrableOn G S := by
    rw [← himg, hmp.integrableOn_image ψ.measurableEmbedding]
    refine hFi.congr_fun (fun z _ => ?_) measurableSet_stdTet
    simp [hG]
  have hSm : MeasurableSet S := by
    have h1 : Measurable fun p : ℝ × (ℝ × ℝ) => p.2 := measurable_snd
    have hTri : MeasurableSet stdTri := isCompact_stdTri.isClosed.measurableSet
    have : S = (fun p : ℝ × (ℝ × ℝ) => p.2) ⁻¹' stdTri ∩ {p | 0 ≤ p.1} ∩ {p | p.1 ≤ 1 - p.2.1 - p.2.2} := by
      ext p; simp [hS, and_assoc]
    rw [this]
    refine (h1 hTri).inter (measurableSet_le measurable_const measurable_fst) |>.inter ?_
    exact measurableSet_le measurable_fst (by fun_prop)
  have hind : Integrable (S.indicator G) (volume.prod volume) := (integrable_indicator_iff hSm).2 hGint
  have hpt : ∀ q : ℝ × ℝ, ∫ x, S.indicator G (x, q) =
      stdTri.indicator (fun q : ℝ × ℝ => g (ins (1 - q.1 - q.2) q) - g (ins 0 q)) q := by
    intro q
    by_cases hq : q ∈ stdTri
    · rw [Set.indicator_of_mem hq]
      have hc : 0 ≤ 1 - q.1 - q.2 := by obtain ⟨h1, h2, h3⟩ := hq; linarith
      have e1 : (fun x => S.indicator G (x, q)) = (Set.Icc 0 (1 - q.1 - q.2)).indicator (fun x => F (ins x q)) := by
        funext x
        by_cases hx : x ∈ Set.Icc 0 (1 - q.1 - q.2)
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (x, q) ∈ S from ⟨hq, hx.1, hx.2⟩)]
          simp [hG, hψ]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
          intro h; exact hx ⟨h.2.1, h.2.2⟩
      rw [e1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hc]
      have hmem : ∀ x ∈ Set.Icc 0 (1 - q.1 - q.2), ins x q ∈ stdTet := fun x hx => (hset x q).2 ⟨hq, hx⟩
      have hline_d : ∀ x, HasDerivAt (fun x : ℝ => ins x q) d x := by
        intro x
        have := ((hasDerivAt_id x).smul_const d).const_add (ins 0 q)
        have e : (fun x : ℝ => ins x q) = fun x => ins 0 q + x • d := funext fun x => hline x q
        rw [e]; simpa using this
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => g (ins x q)) (fun x hx => ?_) ?_
      · rw [Set.uIcc_of_le hc] at hx
        have hgd : DifferentiableAt ℝ g (ins x q) :=
          ((hg.differentiableOn one_ne_zero) _ (hT (hmem x hx))).differentiableAt (hU.mem_nhds (hT (hmem x hx)))
        exact hgd.hasFDerivAt.comp_hasDerivAt x (hline_d x)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hc]
        refine hFc.comp (f := fun x => ins x q) ?_ hmem
        exact (continuous_const.add (continuous_id.smul continuous_const)).congr (fun x => (hline x q).symm) |>.continuousOn
    · rw [Set.indicator_of_notMem hq]
      have : (fun x => S.indicator G (x, q)) = fun _ => 0 := by
        funext x
        rw [Set.indicator_of_notMem]
        intro h; exact hq h.1
      rw [this]; simp
  calc ∫ z in stdTet, F z = ∫ p in ψ '' stdTet, G p := by
        rw [hmp.setIntegral_image_emb ψ.measurableEmbedding]
        change ∫ z in stdTet, F z = ∫ x in stdTet, F (ψ.symm (ψ x))
        simp only [MeasurableEquiv.symm_apply_apply]
    _ = ∫ p in S, G p := by rw [himg]
    _ = ∫ p, S.indicator G p := (integral_indicator hSm).symm
    _ = ∫ q, ∫ x, S.indicator G (x, q) := integral_prod_symm _ hind
    _ = ∫ q, stdTri.indicator (fun q : ℝ × ℝ => g (ins (1 - q.1 - q.2) q) - g (ins 0 q)) q := integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = _ := integral_indicator (isCompact_stdTri.isClosed.measurableSet)

/-- **S1: Fubini + FTC in direction `e₀`.** For `g` of class `C¹` on an open set containing
`stdTet`: `∫_{stdTet} ∂₀g = ∫_{(s,t) ∈ stdTri} (g(1 − s − t, s, t) − g(0, s, t))`.

Proof plan: write `stdTet` as `{z | (z₁, z₂) ∈ stdTri, 0 ≤ z₀ ≤ 1 − z₁ − z₂}`; transport `volume` on `Fin 3 → ℝ`
to `ℝ × (ℝ × ℝ)` (`MeasureTheory.measurePreserving_piFinSuccAbove` with `i = 0` and `volume_preserving_finTwoArrow`,
or `MeasurableEquiv.piFinSuccAbove`), Fubini (`MeasureTheory.setIntegral_prod`/`integral_prod` with the integrand
continuous on the compact set, hence integrable) with the inner integral over `z₀ ∈ [0, 1 − z₁ − z₂]`
(`intervalIntegral.integral_of_le`), and the fundamental theorem
`intervalIntegral.integral_eq_sub_of_hasDerivAt` for `z₀ ↦ g(z₀, z₁, z₂)`, whose derivative is
`fderiv ℝ g z (eR 0)` (`HasFDerivAt.comp_hasDerivAt` with the line `z₀ ↦ (z₀, z₁, z₂)`).  -/
theorem tet_ftc0 {U : Set R3} (hU : IsOpen U) (hT : stdTet ⊆ U) {g : R3 → ℝ} (hg : ContDiffOn ℝ 1 g U) :
    ∫ z in stdTet, fderiv ℝ g z (eR 0) =
      ∫ st in stdTri, (g ![1 - st.1 - st.2, st.1, st.2] - g ![0, st.1, st.2]) := by
  refine fluxStokes_core hU hT hg (fun x q => ![x, q.1, q.2]) (eR 0) (fluxStokesPsi 0) fluxStokesPsi_symm0
    (fluxStokesPsi_mp 0) (fun x q => ?_) (fun x q => ?_)
  · obtain ⟨s, t⟩ := q
    simp only [stdTet, stdTri, Set.mem_ofPred_eq]
    simp
    constructor
    · rintro ⟨a, b, c, e⟩; refine ⟨⟨b, c, ?_⟩, a, ?_⟩ <;> linarith
    · rintro ⟨⟨b, c, e⟩, a, f⟩; refine ⟨a, b, c, ?_⟩; linarith
  · ext j; fin_cases j <;> simp [eR]

/-- **S1: direction `e₁`.** `∫_{stdTet} ∂₁g = ∫_{stdTri} (g(s, 1 − s − t, t) − g(s, 0, t))`.
Proof plan: as `tet_ftc0` with the roles of `z₀, z₁` exchanged (or deduce it from `tet_ftc0` applied to
`g ∘ swap₀₁`, the coordinate swap being a measure-preserving linear isometry preserving `stdTet`). -/
theorem tet_ftc1 {U : Set R3} (hU : IsOpen U) (hT : stdTet ⊆ U) {g : R3 → ℝ} (hg : ContDiffOn ℝ 1 g U) :
    ∫ z in stdTet, fderiv ℝ g z (eR 1) =
      ∫ st in stdTri, (g ![st.1, 1 - st.1 - st.2, st.2] - g ![st.1, 0, st.2]) := by
  refine fluxStokes_core hU hT hg (fun x q => ![q.1, x, q.2]) (eR 1) (fluxStokesPsi 1) fluxStokesPsi_symm1
    (fluxStokesPsi_mp 1) (fun x q => ?_) (fun x q => ?_)
  · obtain ⟨s, t⟩ := q
    simp only [stdTet, stdTri, Set.mem_ofPred_eq]
    simp
    constructor
    · rintro ⟨b, a, c, e⟩; refine ⟨⟨b, c, ?_⟩, a, ?_⟩ <;> linarith
    · rintro ⟨⟨b, c, e⟩, a, f⟩; refine ⟨b, a, c, ?_⟩; linarith
  · ext j; fin_cases j <;> simp [eR]

/-- **S1: direction `e₂`.** `∫_{stdTet} ∂₂g = ∫_{stdTri} (g(s, t, 1 − s − t) − g(s, t, 0))`.
Proof plan: as `tet_ftc0`/`tet_ftc1`. -/
theorem tet_ftc2 {U : Set R3} (hU : IsOpen U) (hT : stdTet ⊆ U) {g : R3 → ℝ} (hg : ContDiffOn ℝ 1 g U) :
    ∫ z in stdTet, fderiv ℝ g z (eR 2) =
      ∫ st in stdTri, (g ![st.1, st.2, 1 - st.1 - st.2] - g ![st.1, st.2, 0]) := by
  refine fluxStokes_core hU hT hg (fun x q => ![q.1, q.2, x]) (eR 2) (fluxStokesPsi 2) fluxStokesPsi_symm2
    (fluxStokesPsi_mp 2) (fun x q => ?_) (fun x q => ?_)
  · obtain ⟨s, t⟩ := q
    simp only [stdTet, stdTri, Set.mem_ofPred_eq]
    simp
    constructor
    · rintro ⟨b, c, a, e⟩; refine ⟨⟨b, c, ?_⟩, a, ?_⟩ <;> linarith
    · rintro ⟨⟨b, c, e⟩, a, f⟩; refine ⟨b, c, a, ?_⟩; linarith
  · ext j; fin_cases j <;> simp [eR]

/-- Helper: an affine bijection `φ` of the standard triangle onto itself with `|det| = 1` preserves the integral. -/
theorem fluxStokes_swap_aux (φ : ℝ × ℝ → ℝ × ℝ) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hφ : ∀ p, HasFDerivAt φ L p) (hdet : |L.det| = 1) (hinj : Function.Injective φ)
    (himg : φ '' stdTri = stdTri) (f : ℝ × ℝ → ℝ) :
    ∫ st in stdTri, f (φ st) = ∫ st in stdTri, f st := by
  have hH : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have := integral_image_eq_integral_abs_det_fderiv_smul volume
    (isCompact_stdTri.isClosed.measurableSet) (fun x _ => (hφ x).hasFDerivWithinAt) hinj.injOn f
  rw [himg] at this
  rw [this]
  simp [hdet]

/-- Helper: determinant of a linear map of `ℝ × ℝ` given by a matrix. -/
theorem fluxStokes_det_aux (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (a b c d : ℝ) (hL : ∀ p, L p = (a * p.1 + b * p.2, c * p.1 + d * p.2))
    : L.det = a * d - b * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hL]

/-- **S2.** The affine map `(s, t) ↦ (1 − s − t, t)` is a measure-preserving involution of
`stdTri`, so `∫_{stdTri} f(1 − s − t, t) = ∫_{stdTri} f`. Proof plan: it is `x ↦ A x + b` with `A` of determinant
`−1` (`MeasureTheory.Measure.addHaar_preimage_linearMap`/`LinearMap.map_addHaar` or
`MeasurePreserving` of `ContinuousLinearEquiv` with `|det| = 1`, `measurePreserving_add_left`), maps `stdTri` onto
itself, then `MeasurePreserving.setIntegral_preimage_emb` (as in `triInt_swap`). No integrability needed. -/
theorem stdTri_integral_comp_swap1 (f : ℝ × ℝ → ℝ) :
    ∫ st in stdTri, f (1 - st.1 - st.2, st.2) = ∫ st in stdTri, f st := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (-(ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ p, L p = ((-1) * p.1 + (-1) * p.2, 0 * p.1 + 1 * p.2) := by
    intro p; simp [L]; ring
  have hd : |L.det| = 1 := by rw [fluxStokes_det_aux L _ _ _ _ hL]; norm_num
  refine fluxStokes_swap_aux (fun st => (1 - st.1 - st.2, st.2)) L (fun p => ?_) hd ?_ ?_ f
  · have := (L.hasFDerivAt (x := p)).const_add ((1 : ℝ), (0 : ℝ))
    convert this using 1
    funext q; ext <;> simp [L] <;> ring
  · intro p q h
    simp only [Prod.mk.injEq] at h
    ext <;> linarith [h.1, h.2]
  · ext q; constructor
    · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(1 - q.1 - q.2, q.2), ⟨?_, ?_, ?_⟩, ?_⟩
      · simp; linarith
      · simpa using h2
      · simp; linarith
      · ext <;> simp; ring

/-- **S2.** Same for `(s, t) ↦ (t, 1 − s − t)` (determinant `+1`, order 3). -/
theorem stdTri_integral_comp_swap2 (f : ℝ × ℝ → ℝ) :
    ∫ st in stdTri, f (st.2, 1 - st.1 - st.2) = ∫ st in stdTri, f st := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-(ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ p, L p = (0 * p.1 + 1 * p.2, (-1) * p.1 + (-1) * p.2) := by
    intro p; simp [L]; ring
  have hd : |L.det| = 1 := by rw [fluxStokes_det_aux L _ _ _ _ hL]; norm_num
  refine fluxStokes_swap_aux (fun st => (st.2, 1 - st.1 - st.2)) L (fun p => ?_) hd ?_ ?_ f
  · have := (L.hasFDerivAt (x := p)).const_add ((0 : ℝ), (1 : ℝ))
    convert this using 1
    funext q; ext <;> simp [L] <;> ring
  · intro p q h
    simp only [Prod.mk.injEq] at h
    ext <;> linarith [h.1, h.2]
  · ext q; constructor
    · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(1 - q.1 - q.2, q.1), ⟨?_, ?_, ?_⟩, ?_⟩
      · simp; linarith
      · simpa using h1
      · simp; linarith
      · ext <;> simp; ring

/-- **S3.** The coordinate formula for Mathlib's `extDeriv` of a 2-form on the frame `vE`:
`dw(e₀,e₁,e₂) = ∂₀ w(e₁,e₂) − ∂₁ w(e₀,e₂) + ∂₂ w(e₀,e₁)`. Proof plan: `extDeriv_apply`, `Fin.sum_univ_three`,
`Fin.removeNth` on `![…]` (`simp [Fin.removeNth, vE]`), and `fderiv` of `x ↦ w x v` is `(fderiv w x ·) v`
(`fderiv_continuousAlternatingMap_apply_const_apply` or `ContinuousAlternatingMap.apply`). -/
theorem extDeriv_vE {w : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ} {z : R3} (hw : DifferentiableAt ℝ w z) :
    extDeriv w z vE = fderiv ℝ (fun x => w x ![eR 1, eR 2]) z (eR 0) -
      fderiv ℝ (fun x => w x ![eR 0, eR 2]) z (eR 1) + fderiv ℝ (fun x => w x ![eR 0, eR 1]) z (eR 2) := by
  rw [extDeriv_apply hw, Fin.sum_univ_three]
  simp [vE]
  have e1 : Fin.removeNth 1 ![eR 0, eR 1, eR 2] = ![eR 0, eR 2] := by
    ext i : 1; fin_cases i <;> rfl
  have e2 : Fin.removeNth 2 ![eR 0, eR 1, eR 2] = ![eR 0, eR 1] := by
    ext i : 1; fin_cases i <;> rfl
  rw [e1, e2]; ring

/-- Bilinear expansion on the slanted face: `A(e₁ − e₀, e₂ − e₀) = A(e₁,e₂) − A(e₀,e₂) + A(e₀,e₁)`. -/
theorem slant_expand (A : R3 [⋀^Fin 2]→L[ℝ] ℝ) :
    A ![eR 1 - eR 0, eR 2 - eR 0] = A ![eR 1, eR 2] - A ![eR 0, eR 2] + A ![eR 0, eR 1] := by
  have u0 : ∀ a b x : R3, Function.update ![a, b] 0 x = ![x, b] := by
    intro a b x; ext i : 1; fin_cases i <;> rfl
  have u1 : ∀ a b x : R3, Function.update ![a, b] 1 x = ![a, x] := by
    intro a b x; ext i : 1; fin_cases i <;> rfl
  have s0 : ∀ x y b : R3, A ![x - y, b] = A ![x, b] - A ![y, b] := by
    intro x y b
    have := A.map_update_sub ![x, b] 0 x y
    simpa only [u0] using this
  have s1 : ∀ a x y : R3, A ![a, x - y] = A ![a, x] - A ![a, y] := by
    intro a x y
    have := A.map_update_sub ![a, x] 1 x y
    simpa only [u1] using this
  have h3 : A ![eR 0, eR 0] = 0 := A.map_eq_zero_of_eq ![eR 0, eR 0] (i := 0) (j := 1) rfl (by decide)
  have h4 : A ![eR 1, eR 0] = - A ![eR 0, eR 1] := by
    have := A.map_swap ![eR 0, eR 1] (i := 0) (j := 1) (by decide)
    have e : (![eR 0, eR 1] ∘ Equiv.swap (0 : Fin 2) 1) = ![eR 1, eR 0] := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    exact (congrArg (fun v => A.toAlternatingMap v) e.symm).trans this
  rw [s0, s1, s1, h3, h4]; ring

theorem slant_point (s t : ℝ) :
    eR 0 + s • (eR 1 - eR 0) + t • (eR 2 - eR 0) = ![1 - s - t, s, t] := by
  ext i; fin_cases i <;> simp [eR] <;> ring

theorem face_point (i j : Fin 3) (s t : ℝ) :
    (0 : R3) + s • (eR i - 0) + t • (eR j - 0) = s • eR i + t • eR j := by
  simp

/-- **Stokes on the standard simplex** for a `C¹` 2-form defined near it. -/
theorem stokes_tet {U : Set R3} (hU : IsOpen U) (hT : stdTet ⊆ U)
    {w : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ} (hw : ContDiffOn ℝ 1 w U) :
    bdry3 w = ∫ z in stdTet, extDeriv w z vE := by
  have hg : ∀ v : Fin 2 → R3, ContDiffOn ℝ 1 (fun x => w x v) U := fun v =>
    (ContinuousAlternatingMap.apply ℝ R3 ℝ v).contDiff.comp_contDiffOn hw
  -- right-hand side
  have hd : ∀ z ∈ stdTet, extDeriv w z vE =
      fderiv ℝ (fun x => w x ![eR 1, eR 2]) z (eR 0) - fderiv ℝ (fun x => w x ![eR 0, eR 2]) z (eR 1) + fderiv ℝ (fun x => w x ![eR 0, eR 1]) z (eR 2) := fun z hz =>
    extDeriv_vE (((hw.differentiableOn one_ne_zero) z (hT hz)).differentiableAt (hU.mem_nhds (hT hz)))
  have hcd : ∀ v : Fin 2 → R3, ∀ i, IntegrableOn (fun z => fderiv ℝ (fun x => w x v) z (eR i)) stdTet := by
    intro v i
    refine integrableOn_stdTet ?_
    have := (hg v).continuousOn_fderiv_of_isOpen hU le_rfl
    exact ((ContinuousLinearMap.apply ℝ ℝ (eR i)).continuous.comp_continuousOn this).mono hT
  have i12 : IntegrableOn (fun z => fderiv ℝ (fun x => w x ![eR 1, eR 2]) z (eR 0) -
      fderiv ℝ (fun x => w x ![eR 0, eR 2]) z (eR 1)) stdTet := (hcd ![eR 1, eR 2] 0).sub (hcd ![eR 0, eR 2] 1)
  rw [setIntegral_congr_fun measurableSet_stdTet hd, integral_add i12 (hcd ![eR 0, eR 1] 2),
    integral_sub (hcd ![eR 1, eR 2] 0) (hcd ![eR 0, eR 2] 1), tet_ftc0 hU hT (hg _), tet_ftc1 hU hT (hg _), tet_ftc2 hU hT (hg _)]
  -- left-hand side
  have hint : ∀ (f : ℝ × ℝ → R3), Continuous f → (∀ st ∈ stdTri, f st ∈ stdTet) →
      ∀ v : Fin 2 → R3, IntegrableOn (fun st => w (f st) v) stdTri := by
    intro f hf hfm v
    exact integrableOn_stdTri (((hg v).continuousOn.mono hT).comp hf.continuousOn hfm)
  have cvec : ∀ (a b c : ℝ × ℝ → ℝ), Continuous a → Continuous b → Continuous c →
      Continuous fun st => (![a st, b st, c st] : R3) := by
    intro a b c ha hb hc
    refine continuous_pi fun i => ?_
    fin_cases i <;> simpa
  have m0 : ∀ st ∈ stdTri, (![1 - st.1 - st.2, st.1, st.2] : R3) ∈ stdTet := by
    rintro ⟨s, t⟩ ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have m1 : ∀ st ∈ stdTri, (![st.1, 1 - st.1 - st.2, st.2] : R3) ∈ stdTet := by
    rintro ⟨s, t⟩ ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have m2 : ∀ st ∈ stdTri, (![st.1, st.2, 1 - st.1 - st.2] : R3) ∈ stdTet := by
    rintro ⟨s, t⟩ ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have b0 : ∀ st ∈ stdTri, (![0, st.1, st.2] : R3) ∈ stdTet := by
    rintro ⟨s, t⟩ ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have b1 : ∀ st ∈ stdTri, (![st.1, 0, st.2] : R3) ∈ stdTet := by
    rintro ⟨s, t⟩ ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have b2 : ∀ st ∈ stdTri, (![st.1, st.2, 0] : R3) ∈ stdTet := by
    rintro ⟨s, t⟩ ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have c1 : Continuous fun st : ℝ × ℝ => st.1 := continuous_fst
  have c2 : Continuous fun st : ℝ × ℝ => st.2 := continuous_snd
  have c3 : Continuous fun st : ℝ × ℝ => 1 - st.1 - st.2 := by fun_prop
  have c0 : Continuous fun _ : ℝ × ℝ => (0 : ℝ) := continuous_const
  have it0 := hint _ (cvec _ _ _ c3 c1 c2) m0
  have it1 := hint _ (cvec _ _ _ c1 c3 c2) m1
  have it2 := hint _ (cvec _ _ _ c1 c2 c3) m2
  have ib0 := hint _ (cvec _ _ _ c0 c1 c2) b0
  have ib1 := hint _ (cvec _ _ _ c1 c0 c2) b1
  have ib2 := hint _ (cvec _ _ _ c1 c2 c0) b2
  rw [integral_sub (it0 _) (ib0 _), integral_sub (it1 _) (ib1 _), integral_sub (it2 _) (ib2 _)]
  -- the slanted face of directions 1 and 2, moved to the parametrisation of direction 0
  have sw1 : ∫ st in stdTri, (fun x => w x ![eR 0, eR 2]) ![st.1, 1 - st.1 - st.2, st.2] = ∫ st in stdTri, (fun x => w x ![eR 0, eR 2]) ![1 - st.1 - st.2, st.1, st.2] := by
    rw [← stdTri_integral_comp_swap1 (fun st => (fun x => w x ![eR 0, eR 2]) ![1 - st.1 - st.2, st.1, st.2])]
    congr 1; funext st; refine congrArg (fun z => w z ![eR 0, eR 2]) ?_; ext i; fin_cases i <;> simp <;> ring
  have sw2 : ∫ st in stdTri, (fun x => w x ![eR 0, eR 1]) ![st.1, st.2, 1 - st.1 - st.2] = ∫ st in stdTri, (fun x => w x ![eR 0, eR 1]) ![1 - st.1 - st.2, st.1, st.2] := by
    rw [← stdTri_integral_comp_swap2 (fun st => (fun x => w x ![eR 0, eR 1]) ![1 - st.1 - st.2, st.1, st.2])]
    congr 1; funext st; refine congrArg (fun z => w z ![eR 0, eR 1]) ?_; ext i; fin_cases i <;> simp <;> ring
  rw [sw1, sw2]
  -- the four faces
  have f0 : tri3 w (eR 0) (eR 1) (eR 2) = ∫ st in stdTri,
      ((fun x => w x ![eR 1, eR 2]) ![1 - st.1 - st.2, st.1, st.2] - (fun x => w x ![eR 0, eR 2]) ![1 - st.1 - st.2, st.1, st.2] + (fun x => w x ![eR 0, eR 1]) ![1 - st.1 - st.2, st.1, st.2]) := by
    unfold tri3; congr 1; funext st
    rw [slant_point, slant_expand]
  have pt : ∀ (s t : ℝ) (i j : Fin 3), (0 : R3) + s • (eR i - 0) + t • (eR j - 0) = s • eR i + t • eR j :=
    fun s t i j => face_point i j s t
  have f1 : tri3 w 0 (eR 1) (eR 2) = ∫ st in stdTri, (fun x => w x ![eR 1, eR 2]) ![0, st.1, st.2] := by
    unfold tri3; congr 1; funext st
    rw [pt]; simp only [sub_zero]; congr 2; ext i; fin_cases i <;> simp [eR]
  have f2 : tri3 w 0 (eR 0) (eR 2) = ∫ st in stdTri, (fun x => w x ![eR 0, eR 2]) ![st.1, 0, st.2] := by
    unfold tri3; congr 1; funext st
    rw [pt]; simp only [sub_zero]; congr 2; ext i; fin_cases i <;> simp [eR]
  have f3 : tri3 w 0 (eR 0) (eR 1) = ∫ st in stdTri, (fun x => w x ![eR 0, eR 1]) ![st.1, st.2, 0] := by
    unfold tri3; congr 1; funext st
    rw [pt]; simp only [sub_zero]; congr 2; ext i; fin_cases i <;> simp [eR]
  unfold bdry3
  rw [f0, f1, f2, f3]
  beta_reduce
  have i3 : IntegrableOn (fun st : ℝ × ℝ => w ![1 - st.1 - st.2, st.1, st.2] ![eR 1, eR 2] -
      w ![1 - st.1 - st.2, st.1, st.2] ![eR 0, eR 2]) stdTri := (it0 _).sub (it0 _)
  rw [integral_add i3 (it0 _), integral_sub (it0 _) (it0 _)]
  ring

end EinsteinSmallDiameter.Construction.PrequantumCert.Flux
