import EinsteinSmallDiameter.AHL2.AnalysisLeaves
import EinsteinSmallDiameter.AHL2.InvarianceIN1Aux1
import EinsteinSmallDiameter.AHL2.InvarianceIN3Aux1
import EinsteinSmallDiameter.AHL2.InvarianceIN5Aux1

/-!
# Lemmas IN: Steps 2–4, an invariant two-form vanishes on the principal set

`Pform G β z = (param^* β)_z` (`AHL2/Defs.lean`). If `β` is invariant under the rotations about the three
axes (`flow G j s`, all `j`, `s`), then:
* `P` is invariant under the explicit lifts `Ls j s` (IN1, from `param_rot`) and under `i`, `J` (IN2, from
  `param_eq_iff`: `param (i z) = param z = param (J z)` on the open set `{|z|² > π}`);
* at the slice point `z₀ = (√t, 0)` the involutions `T₁ = i⁻¹ Ls 2 π`, `T₂ = (i²J)⁻¹ Ls 1 π` fix `z₀`, so
  `P(z₀)` is `T₁`- and `T₂`-invariant, hence `0` (IN3, AL1). **This is where `D₂` (equivalently `Q₈`) is used:**
  on the simply connected double cover only `i` identifies points (`T₂` is not available) and the
  `T₁`-invariant forms `dt∧σ₃`, `σ₁∧σ₂` survive; Sen's `L²` harmonic form lives there;
* every `z` is `L z₀` with `L` a composite of three `Ls` (GR3), so `P(z) = 0` (IN4);
* `d param_z` is onto, so `β = 0` at every principal point (IN5).
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHL2.InvarianceLeaves

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

/-- **Lemma IN1 (equivariance of the pulled-back form under the lifts).** If `φ^* β = β` for all rotations
about the axes, then `P(Ls j s z)(Ls j s v, Ls j s w) = P(z)(v, w)` for `|z|² > π`. Route: `L = Ls j s` as a
continuous linear map with the four properties (`ModelLeaves.Ls_spec`); `param ∘ L = rot (rotSO3 j s) ∘ param`
on the open set `{|z|² > π}` (`param_rot`; `L` preserves `sqNorm`), so by the chain rule
(`mfderiv_comp`, `Filter.EventuallyEq.mfderiv_eq`, `ContinuousLinearMap.mfderiv`):
`d param_{Lz} ∘ L = d(rot A)_{param z} ∘ d param_z`; then `TauCeti.mpullback_apply` and the hypothesis at
`param z`. -/
theorem Pform_Ls (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hinv : ∀ (j : Fin 3) (s : ℝ), TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) β.val = β.val)
    (j : Fin 3) (s : ℝ) {z : C2} (hz : Real.pi < sqNorm z) (v w : C2) :
    Pform G β (Ls j s z) ![Ls j s v, Ls j s w] = Pform G β z ![v, w] := by
  exact InvarianceIN1Aux1.Pform_Ls' G β hinv j s hz v w

/-- **Lemma IN2 (invariance under `Q₈`).** For `|z|² > π`: `P(iz)(iv, iw) = P(z)(v, w)` and
`P(Jz)(Jv, Jw) = P(z)(v, w)`. Route: `param (i z') = param z'` and `param (J z') = param z'` for all `z'` in
the open set `{|z|² > π}` (`param_eq_iff` with `Q8Rel`: `k = 1`, resp. `k = 0` and the `J` branch), so
`param ∘ q = param` near `z` and `d param_{qz} ∘ q = d param_z` (`q` real-linear: write it as a
`C2 →L[ℝ] C2`; `Jq (z₁, z₂) = (−z̄₂, z̄₁)` with `Complex.conjCLE`). -/
theorem Pform_Q8 (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) {z : C2} (hz : Real.pi < sqNorm z) (v w : C2) :
    Pform G β (Complex.I • z) ![Complex.I • v, Complex.I • w] = Pform G β z ![v, w] ∧
      Pform G β (Jq z) ![Jq v, Jq w] = Pform G β z ![v, w] := by
  exact InvarianceIN1Aux1.Pform_Q8' G β hz v w

/-- **Lemma IN3 (vanishing at the slice point).** Under the invariance hypothesis, `P(z₀) = 0` for
`z₀ = (√t, 0)`, `t > π`. Route: AL1 with `φ = P(z₀)`. For `T₁`: by IN1 (`j = 2`, `s = π`) and GR4,
`P(z₀)(v, w) = P(i z₀)(i T₁v, i T₁w)`, and by IN2 `P(i z₀)(i T₁v, i T₁w) = P(z₀)(T₁v, T₁w)`. For `T₂`: IN1
(`j = 1`, `s = π`), GR4 (`Ls 1 π z₀ = i² J z₀`, `i² J T₂ v = Ls 1 π v`) and IN2 three times (`i`, `i`, `J`).
`|i z|² = |J z|² = |Ls z|² = |z|²` keeps all points in `{|z|² > π}`. -/
theorem Pform_slice (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hLs : ∀ (j : Fin 3) (s : ℝ) {z : C2}, Real.pi < sqNorm z → ∀ v w : C2,
      Pform G β (Ls j s z) ![Ls j s v, Ls j s w] = Pform G β z ![v, w])
    (hQ8 : ∀ {z : C2}, Real.pi < sqNorm z → ∀ v w : C2,
      Pform G β (Complex.I • z) ![Complex.I • v, Complex.I • w] = Pform G β z ![v, w] ∧
        Pform G β (Jq z) ![Jq v, Jq w] = Pform G β z ![v, w])
    {t : ℝ} (ht : Real.pi < t) : Pform G β (zSlice t) = 0 := by
  exact InvarianceIN3Aux1.pform_slice β hLs hQ8 ht

/-- **Lemma IN4 (vanishing on the principal set of `ℂ²`).** Under the invariance hypothesis, `P(z) = 0` for
`|z|² > π`. Route: GR3 writes `z = L₁ L₂ L₃ z₀`, `z₀ = zSlice |z|²` (`|z₀|² = |z|²`), each `L_i` an `Ls`;
IN1 three times gives `P(z)(L v, L w) = P(z₀)(v, w) = 0` (IN3); `L` is onto (GR2), so `P(z) = 0`
(`ContinuousAlternatingMap.ext`). -/
theorem Pform_zero (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hLs : ∀ (j : Fin 3) (s : ℝ) {z : C2}, Real.pi < sqNorm z → ∀ v w : C2,
      Pform G β (Ls j s z) ![Ls j s v, Ls j s w] = Pform G β z ![v, w])
    (hslice : ∀ {t : ℝ}, Real.pi < t → Pform G β (zSlice t) = 0)
    {z : C2} (hz : Real.pi < sqNorm z) : Pform G β z = 0 := by
  exact InvarianceIN3Aux1.pform_zero β hLs hslice hz

/-- **Lemma IN5 (from `ℂ²` to `Y`).** If `P(z) = 0` for all `|z|² > π` then `β_y = 0` at every principal point.
Route: `y = param z` (`param_surj`); `d param_z` is onto (`param_localDiffeo`: the `mfderiv` of a local
diffeomorphism at a point of its domain is a linear equivalence, e.g.
`IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv`), so `β_y(u, v) = P(z)(d param_z⁻¹ u, d param_z⁻¹ v) = 0`. -/
theorem beta_eq_zero_principal (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (h : ∀ z : C2, Real.pi < sqNorm z → Pform G β z = 0) {y : G.Y} (hy : Real.pi < G.r y) :
    β.val y = 0 := by
  exact InvarianceIN5Aux1.beta_zero β h hy

end EinsteinSmallDiameter.AHL2.InvarianceLeaves
