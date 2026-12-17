import EinsteinSmallDiameter.Construction.PrequantumAssembly

/-!
# `exists_constructionInput''`: the constructed input has an odd radial gauge (facts for `Approx/Gauge8`)

`PrequantumAssembly.exists_constructionInput'` discards two facts about the regular part `A = I.N.A` of the connection
in the near-plane charts that its proof has in hand: oddness under the reflection `(n, X) ↦ (n, −X)` (hence
`A(n,0)(u,0) = 0`) and the curvature identity `dA = chartF^*F + 2 g_s Ω` on the punctured tube. They are not fields of
`NearPlaneData'` (adding them would rebuild `Approx/`), so they are carried by the predicate `HasOddGauge I`, proved here
for the constructed input by re-running the assembly with `N.A = C.A` kept.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

/-- **The two extra facts about the regular connection `I.N.A` of a construction input** (see the file header):
oddness under `(n, X, w₁, w₂) ↦ (n, −X, w₁, −w₂)` on `‖X‖ < r₁`, and `dA = chartF^*F + 2 g_s Ω` on `0 < ‖X‖ < r₁`
(coordinates `p = (n, X)`; `Ω` = `solidAngleT`). -/
def HasOddGauge (I : ConstructionInput) : Prop :=
  (∀ (Fm : Fam) (n X : E3) (w : E3 × E3), ‖X‖ < I.P.r1 →
      I.N.A Fm (n, -X) (w.1, -w.2) = - I.N.A Fm (n, X) w) ∧
  (∀ Fm, ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < I.P.r1 → ∀ u v : E3 × E3,
      fderiv ℝ (I.N.A Fm) p u v - fderiv ℝ (I.N.A Fm) p v u =
        formAt I.F (chartF I.P Fm p.1 p.2) (fderiv ℝ (chartE6 I.P Fm) p u) (fderiv ℝ (chartE6 I.P Fm) p v) +
          2 * I.P.gs * solidAngleT p u v)

/-- Oddness gives `A(n,0)(u,0) = 0` (hypothesis `h0` of `Gauge8.gauge8_K`). -/
theorem HasOddGauge.A_zero {I : ConstructionInput} (h : HasOddGauge I) (Fm : Fam) (n u : E3) :
    I.N.A Fm (n, 0) (u, 0) = 0 := by
  have h1 := h.1 Fm n 0 (u, 0) (by simpa using I.P.r1_pos)
  simp only [neg_zero] at h1
  linarith

/-- `nearPlaneData'_of_chartSystem` remembering that the regular connection of the result is `C.A`. -/
theorem nearPlaneData'_of_chartSystem_A {P : Params} {AH : AtiyahHitchinData} {F' : Form2}
    (hR : P.gs * AH.R₁ < P.R) (D : BulkDatum P F') (C : ChartSystem P D) :
    ∃ N : NearPlaneData' (AH := AH) D, N.A = C.A := by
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
    lift_theta := C.lift_theta }, rfl⟩

/-- `nearPlaneData'_of_doubled` with the two facts kept: oddness and `dA = chartF^*F' + 2 g_s Ω`
(`F' = F₀ − 2δ` the curvature of `DB.D`). -/
theorem nearPlaneData'_of_doubled_odd (P : Params) (AH : AtiyahHitchinData) (hR : P.gs * AH.R₁ < P.R)
    {F₀ δ : Form2} (hF : ChargeForm P.gs F₀) (hδ : FormEquivariant δ)
    (hmono : ProductMonopole P (F₀ - (2 : ℝ) • δ))
    (DB : DoubledBulk P ((1 / 2 : ℝ) • F₀ - δ) (F₀ - (2 : ℝ) • δ)) :
    ∃ N : NearPlaneData' (AH := AH) DB.D,
      (∀ (Fm : Fam) (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 → N.A Fm (n, -X) (w.1, -w.2) = - N.A Fm (n, X) w) ∧
      (∀ Fm, ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ (N.A Fm) p u v - fderiv ℝ (N.A Fm) p v u =
          formAt (F₀ - (2 : ℝ) • δ) (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u)
              (fderiv ℝ (chartE6 P Fm) p v) + 2 * P.gs * solidAngleT p u v) := by
  have hcl := form_closed_of_datum DB.D
  have heq : FormEquivariant (F₀ - (2 : ℝ) • δ) := by
    have := formEquivariant_lin hF.equivariant hδ 1 (-2)
    have e : (1 : ℝ) • F₀ + (-2 : ℝ) • δ = F₀ - (2 : ℝ) • δ := by module
    rwa [e] at this
  have hhalf : F₀ - (2 : ℝ) • δ = (2 : ℝ) • ((1 / 2 : ℝ) • F₀ - δ) := by module
  choose A hA1 hA2 hA3 hA4 using fun Fm => exists_modelConnection P hcl heq hmono Fm
  obtain ⟨C0, hC0⟩ := exists_preChart_of_connection' P DB.D A hA1 hA2 hA3
  obtain ⟨C1, hC1, hσ⟩ := chart_sigma_fix P DB.D C0 (fun Fm n X w hX => by rw [hC0]; exact hA4 Fm n X w hX)
  have hπ := lift_pi_of_sigma' P DB hhalf hcl heq hmono C1 hσ
    (fun Fm n X w hX => by rw [hC1, hC0]; exact hA4 Fm n X w hX)
    (fun Fm => by rw [hC1, hC0]; exact hA3 Fm)
  obtain ⟨N, hN⟩ := nearPlaneData'_of_chartSystem_A hR DB.D ⟨C1, hσ, hπ⟩
  have hNA : N.A = A := by rw [hN]; exact hC1.trans hC0
  refine ⟨N, ?_, ?_⟩
  · intro Fm n X w hX
    rw [hNA]; exact hA4 Fm n X w hX
  · intro Fm p h0 h1 u v
    rw [hNA]; exact hA3 Fm p h0 h1 u v

/-- **`exists_constructionInput'` plus the odd-gauge facts** (`HasOddGauge I`). -/
theorem exists_constructionInput'' (P : Params) (AH : AtiyahHitchinData) (hR : P.gs * AH.R₁ < P.R)
    (F : Form2) (hF : ChargeForm P.gs F) (hmono : ProductMonopole P F)
    (ω₂₄ ω₃₅ : Form2) (h24 : IsEta24 ω₂₄) (h35 : IsEta35 ω₃₅) :
    ∃ a b : ℝ, |a| ≤ 1 / 8 ∧ |b| ≤ 1 / 8 ∧ ∃ I : ConstructionInput, I.P = P ∧ I.AH = AH ∧
      I.F = F - (2 : ℝ) • ((2 * Real.pi * P.gs * a) • ω₂₄ + (2 * Real.pi * P.gs * b) • ω₃₅) ∧
      HasOddGauge I := by
  obtain ⟨a, b, ha, hb, ⟨DB⟩⟩ := exists_bulkDatum P F hF ω₂₄ ω₃₅ h24 h35
  have hδ := (halfForm_props hF.closed hF.equivariant h24 h35
    (2 * Real.pi * P.gs * a) (2 * Real.pi * P.gs * b)).2.2
  obtain ⟨N, hodd, hdA⟩ := nearPlaneData'_of_doubled_odd P AH hR hF hδ
    (productMonopole_sub_eta hmono h24 h35 _ _) DB
  exact ⟨a, b, ha, hb, ⟨P, AH, _, DB.D, N, hR⟩, rfl, rfl, rfl, hodd, hdA⟩

end EinsteinSmallDiameter.Construction.PrequantumCert
