import EinsteinSmallDiameter.Construction.PrequantumAnalytic
import EinsteinSmallDiameter.Construction.PrequantumDoublingCTop
import EinsteinSmallDiameter.Construction.PrequantumEngineCTop
import EinsteinSmallDiameter.Construction.FluxCone

/-!
# Existence of the bulk circle bundle

The theorem `exists_bulkDatum` produces the
`BulkDatum P F'` (`EqPrequantumDatum` over `H°` for `Π̂`, `actPihat`, `wPihat`) for
`F' = F − 4πg_s(a η²⁴ + b η³⁵)` with `|a|, |b| ≤ 1/8`, i.e. `F` with
`ω = x e²⁴ + y e³⁵`, `x = −4πg_s a/L₂²`, `y = −4πg_s b/L₃²` (so `|x| + |y| ≤ C m̃ε`, as in the connection lemma).
It is assembled from the lemmas of `PrequantumCert`, `PrequantumGroup`, `PrequantumPL`,
`PrequantumAnalytic`; the integer certificate (`algebraic_core`) is fully proved.
-/

open scoped ContDiff Manifold Matrix

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- `Π̂`-equivariance with the orientation character implies `Π`-invariance
(`wPihat g = 1` for `g ∈ Π`, `Complement.lean`). -/
theorem piInvariant_of_equivariant {G : Form2} (hG : FormEquivariant G) : FormPiInvariant G := by
  intro g hg y v
  have h := hG g y v
  have hw : wPihat g = 1 := by
    simp [wPihat, hg]
  rw [h, hw]; simp

/-- Linearity of `FormEquivariant`. -/
theorem formEquivariant_lin {G₁ G₂ : Form2} (h₁ : FormEquivariant G₁) (h₂ : FormEquivariant G₂)
    (a b : ℝ) : FormEquivariant (a • G₁ + b • G₂) := by
  intro g y v
  have e1 := h₁ g y v
  have e2 := h₂ g y v
  have key : ∀ (y : HcircOpens) (v : Fin 2 → TangentSpace 𝓘(ℝ, E6) y),
      (a • G₁ + b • G₂).val y v = a * G₁.val y v + b * G₂.val y v := fun y v => rfl
  refine (key _ _).trans ?_
  rw [e1, e2]
  have k2 : (a • G₁ + b • G₂).val y v = a * G₁.val y v + b * G₂.val y v := key y v
  rw [k2]
  ring

/-- Linearity of `FormEquivariant` (three terms). -/
theorem formEquivariant_lin3 {G₁ G₂ G₃ : Form2} (h₁ : FormEquivariant G₁) (h₂ : FormEquivariant G₂)
    (h₃ : FormEquivariant G₃) (a b c : ℝ) : FormEquivariant (a • G₁ + b • G₂ + c • G₃) := by
  intro g y v
  have e1 := h₁ g y v
  have e2 := h₂ g y v
  have e3 := h₃ g y v
  have key : ∀ (y : HcircOpens) (v : Fin 2 → TangentSpace 𝓘(ℝ, E6) y),
      (a • G₁ + b • G₂ + c • G₃).val y v = a * G₁.val y v + b * G₂.val y v + c * G₃.val y v :=
    fun y v => rfl
  refine (key _ _).trans ?_
  rw [e1, e2, e3]
  have k2 : (a • G₁ + b • G₂ + c • G₃).val y v = a * G₁.val y v + b * G₂.val y v + c * G₃.val y v :=
    key y v
  rw [k2]
  ring


/-- The 2-form `(1/2) F − δ` for `δ = α η²⁴ + β η³⁵` inherits closedness and
`Π`-invariance (linearity of `mextDerivₗ` and of the pointwise conditions). -/
theorem halfForm_props {F ω₂₄ ω₃₅ : Form2} (hF : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F = 0)
    (hFi : FormEquivariant F) (h24 : IsEta24 ω₂₄) (h35 : IsEta35 ω₃₅) (α β : ℝ) :
    TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 ((1 / 2 : ℝ) • F + (-α) • ω₂₄ + (-β) • ω₃₅) = 0 ∧
      FormPiInvariant ((1 / 2 : ℝ) • F + (-α) • ω₂₄ + (-β) • ω₃₅) ∧
      FormEquivariant (α • ω₂₄ + β • ω₃₅) := by
  obtain ⟨e24, e35, c24, c35⟩ := eta_equivariant h24 h35
  refine ⟨?_, piInvariant_of_equivariant (formEquivariant_lin3 hFi e24 e35 _ _ _),
    formEquivariant_lin e24 e35 α β⟩
  simp only [map_add, map_smul, hF, c24, c35, smul_zero, add_zero]

/-- **Theorem R-c**: for a curvature form `F` satisfying F1–F3 there are `|a|, |b| ≤ 1/8` such that
`F − 4πg_s(a η²⁴ + b η³⁵)` is the curvature of the bulk circle bundle with its `Π̂`-action, returned as a
`DoubledBulk` (the double of a charge −2 `Π`-bundle with curvature `F/2 − δ`). Assembly: Lemma A,
`algebraic_core`, `equivariant_prequantisation''`, `doubling`. -/
theorem exists_bulkDatum (P : Params) (F : Form2) (hF : ChargeForm P.gs F) (ω₂₄ ω₃₅ : Form2)
    (h24 : IsEta24 ω₂₄) (h35 : IsEta35 ω₃₅) :
    ∃ a b : ℝ, |a| ≤ 1 / 8 ∧ |b| ≤ 1 / 8 ∧
      Nonempty (DoubledBulk P ((1 / 2 : ℝ) • F - ((2 * Real.pi * P.gs * a) • ω₂₄ +
        (2 * Real.pi * P.gs * b) • ω₃₅)) (F - (2 : ℝ) • ((2 * Real.pi * P.gs * a) • ω₂₄ +
        (2 * Real.pi * P.gs * b) • ω₃₅))) := by
  have hgs := P.gs_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hK : 8 * Real.pi * P.gs ≠ 0 := by positivity
  have hFpi := piInvariant_of_equivariant hF.equivariant
  -- the disc periods of `F/4` in units of `2πg_s`
  set ℓ : Fin 30 → ℝ := fun j => plInt F (discChain j) / (8 * Real.pi * P.gs) with hℓdef
  have hCK : ∀ k, (CKr *ᵥ ℓ) k = plInt F (identChain k) / (8 * Real.pi * P.gs) := by
    intro k
    rw [plInt_identChain hFpi k, Finset.sum_div]
    simp only [CKr, Matrix.mulVec, dotProduct, Matrix.map_apply, hℓdef]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : ∀ k, ∃ n : ℤ, (CKr *ᵥ ℓ) k = n := by
    intro k
    obtain ⟨n, hn⟩ := flux_integral' hF (ident_closed k) (identChain_inHcirc k)
    exact ⟨n, by rw [hCK k, hn]; field_simp⟩
  have hdet : ∃ m : ℤ, (CKr *ᵥ ℓ) detIdx = 2 * m := by
    refine ⟨-1, ?_⟩
    rw [hCK detIdx, flux_cone' hF (ident_closed detIdx) (identChain_inHcirc detIdx) detector_count]
    field_simp
    push_cast
    ring
  obtain ⟨u, t, a, b, ha, hb, hℓ⟩ := algebraic_core ℓ hint hdet
  refine ⟨a, b, ha, hb, ?_⟩
  set F' : Form2 := (1 / 2 : ℝ) • F + (-(2 * Real.pi * P.gs * a)) • ω₂₄ + (-(2 * Real.pi * P.gs * b)) • ω₃₅ with hF'def
  have hF'eq : F' = (1 / 2 : ℝ) • F - ((2 * Real.pi * P.gs * a) • ω₂₄ + (2 * Real.pi * P.gs * b) • ω₃₅) := by
    rw [hF'def]; module
  obtain ⟨hcl, hinv, hδ⟩ := halfForm_props hF.closed hF.equivariant h24 h35 (2 * Real.pi * P.gs * a) (2 * Real.pi * P.gs * b)
  have hint' : ∀ S : Chain2, S.IsClosed → S.InHcirc →
      ∃ n : ℤ, plInt F' S = 2 * Real.pi * P.gs * n := by
    intro S hS hSH
    obtain ⟨n, hn⟩ := flux_integral' hF hS hSH
    obtain ⟨h1, h2⟩ := plInt_eta_closed h24 h35 hS
    refine ⟨2 * n, ?_⟩
    rw [hF'def, plInt_linear hSH, hn, h1, h2]
    push_cast; ring
  have hrel : ∃ (u : Fin 30 → ℤ) (t : Fin 8 → ℝ), ∀ j,
      plInt F' (discChain j) = 2 * Real.pi * P.gs * ((u j : ℝ) + (Er *ᵥ t) j) := by
    refine ⟨u, t, fun j => ?_⟩
    have hj := congrFun hℓ j
    obtain ⟨h1, h2⟩ := plInt_eta_disc h24 h35 j
    have hD : (discChain j).InHcirc := fun T hT => by
      obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
      exact disc_avoids_planes j T' hT'
    rw [hF'def, plInt_linear hD, h1, h2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hℓdef, L24r, L35r] at hj
    have : plInt F (discChain j) = 8 * Real.pi * P.gs * (plInt F (discChain j) / (8 * Real.pi * P.gs)) := by
      field_simp
    rw [this]
    linear_combination (2 * Real.pi * P.gs) * hj
  have hdisc : ∀ j, (discChain j).InHcirc := fun j T hT => by
    obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
    exact disc_avoids_planes j T' hT'
  have hcl' : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 ((1 / 2 : ℝ) • F - ((2 * Real.pi * P.gs * a) • ω₂₄ +
      (2 * Real.pi * P.gs * b) • ω₃₅)) = 0 := by rw [← hF'eq]; exact hcl
  have hinv' : FormPiInvariant ((1 / 2 : ℝ) • F - ((2 * Real.pi * P.gs * a) • ω₂₄ +
      (2 * Real.pi * P.gs * b) • ω₃₅)) := by rw [← hF'eq]; exact hinv
  have hint'' : ∀ S : Chain2, S.IsClosed → S.InHcirc → ∃ n : ℤ, plInt ((1 / 2 : ℝ) • F -
      ((2 * Real.pi * P.gs * a) • ω₂₄ + (2 * Real.pi * P.gs * b) • ω₃₅)) S = 2 * Real.pi * P.gs * n := by
    rw [← hF'eq]; exact hint'
  have hrel' : ∃ (u : Fin 30 → ℤ) (t : Fin 8 → ℝ), ∀ j, plInt ((1 / 2 : ℝ) • F -
      ((2 * Real.pi * P.gs * a) • ω₂₄ + (2 * Real.pi * P.gs * b) • ω₃₅)) (discChain j) =
      2 * Real.pi * P.gs * ((u j : ℝ) + (Er *ᵥ t) j) := by
    rw [← hF'eq]; exact hrel
  exact exists_doubledBulk P hF hδ hcl' hinv' hint'' hdisc hrel'

end EinsteinSmallDiameter.Construction.PrequantumCert
