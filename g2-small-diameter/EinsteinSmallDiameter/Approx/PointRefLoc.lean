import EinsteinSmallDiameter.Approx.PointRef
import EinsteinSmallDiameter.Approx.PointRefCharts
import EinsteinSmallDiameter.Approx.Phi1RefReading

/-!
# Reference readings that only need to hold on a region

`pointRef_of_chart_ext` asks the bounds of the reading of an EXTENDED form `omh` on the whole unit ball of the reference
chart. For the bundle side of the shell this is unnatural: the forms `Γ`, `dΓ`, `ω − φ_core^TN − dΓ` live on the core cover
(`g_s r_Y < r₁`) and, for `ω`, are only meaningful on `{r_c/2 ≤ g_s r_Y}`, while reference charts at centres near `g_s r_Y = r₁`
or `r_c/2` leave these regions. Here the form-half is replaced by `RefOmLoc`: SOME `C^j`-bounded function `ωo` on the ball
which agrees with the scaled reading at the points `y` with `Ψ y` in the region `S`. Since `PointRef` only uses the
reading at points `Ψ(τ y) = Φ y` of the admissible chart `Φ` (whose image lies in `S`), this suffices
(`pointRef_of_chart_loc`). The bundle side then provides `ωo` as the reading of an explicit form on the unwrapped
space `W` (`ExtGamma*`), extended beyond the tube by its own formula (`A_ext = K(G_ext)`, the radial gauge lemma).
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel

local notation "𝓘₇" => 𝓘(ℝ, E7)

section Loc

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace E7 Z] [IsManifold 𝓘₇ ∞ Z]

/-- Extension by `0` of a form on an open subset. -/
noncomputable def extJ (U₀ : TopologicalSpace.Opens Z) {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ U₀ ℝ k) :
    TauCeti.RoughForm 𝓘₇ Z ℝ k := by
  classical
  exact fun x ↦ (if hx : x ∈ U₀ then (om ⟨x, hx⟩ : Alt k) else 0 : Alt k)

theorem extJ_val (U₀ : TopologicalSpace.Opens Z) {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ U₀ ℝ k) (q : U₀) :
    extJ U₀ om q.1 = om q := by
  unfold extJ
  exact dif_pos q.2

/-- **Localised form-half of `RefReading`**: a `C^j` function `ωo` on the unit ball, `C^j`-bounded by `e`, equal to the
scaled reading `s⁻ᵏ Ψ^*om` at every `y` of the ball with `Ψ y ∈ S ⊆ U₀`. -/
def RefOmLoc (U₀ : TopologicalSpace.Opens Z) (S : Set U₀) {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ U₀ ℝ k)
    (Ψ : E7 → Z) (s e : ℝ) (j : ℕ) : Prop :=
  ∃ ωo : E7 → Alt k, ContDiffOn ℝ j ωo (ball 0 1) ∧ holderENormOn j 0 (ball 0 1) ωo ≤ ENNReal.ofReal e ∧
    ∀ y ∈ ball (0 : E7) 1, ∀ h : Ψ y ∈ U₀, (⟨Ψ y, h⟩ : U₀) ∈ S →
      s⁻¹ ^ k • chartReading Ψ (extJ U₀ om) y = ωo y

theorem RefOmLoc.mono {U₀ : TopologicalSpace.Opens Z} {S : Set U₀} {k : ℕ} {om : TauCeti.RoughForm 𝓘₇ U₀ ℝ k}
    {Ψ : E7 → Z} {s e e' : ℝ} {j : ℕ} (h : e ≤ e') (hR : RefOmLoc U₀ S om Ψ s e j) : RefOmLoc U₀ S om Ψ s e' j := by
  obtain ⟨ωo, h1, h2, h3⟩ := hR
  exact ⟨ωo, h1, h2.trans (ENNReal.ofReal_le_ofReal h), h3⟩

/-- **Interface.** `PointRef` from reference charts with the `φ`-half on the whole ball (`RefPhi` of an extension
`φh` of `φr`) and the localised form-half `RefOmLoc` on a region `S` containing the image of the ball under `Φ`. -/
theorem pointRef_of_chart_loc (U₀ : TopologicalSpace.Opens Z) {k : ℕ} (φh : TauCeti.RoughForm 𝓘₇ Z ℝ 3)
    (φr : TauCeti.RoughForm 𝓘₇ U₀ ℝ 3) (om : TauCeti.RoughForm 𝓘₇ U₀ ℝ k) (hφ : ∀ q : U₀, φr q = φh q.1)
    (S : Set U₀) (Φ : E7 → U₀) (s A₀ e : ℝ) (j : ℕ) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (hS : ∀ p ∈ ball (0 : E7) 1, Φ p ∈ S)
    (href : ∀ p ∈ ball (0 : E7) 1, ∃ Ψ : E7 → Z, ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1) ∧
      Ψ 0 = (Φ p : Z) ∧ (mfderiv 𝓘₇ 𝓘₇ Ψ 0).IsInvertible ∧ RefPhi φh Ψ s A₀ ∧ RefOmLoc U₀ S om Ψ s e j) :
    PointRef φr om Φ s A₀ e j := by
  have hΦ' : ContMDiff 𝓘₇ 𝓘₇ ∞ (Subtype.val ∘ Φ) :=
    (contMDiff_subtypeVal (I := 𝓘₇) (n := ∞) (U := U₀)).comp hΦ
  obtain rfl : φr = fun q : U₀ ↦ φh q.1 := funext hφ
  intro p hp
  obtain ⟨Ψ, hΨ, hΨ0, hinv, ⟨hR1, hR3, hR4⟩, ωo, hO1, hO2, hO3⟩ := href p hp
  have h0 : (0 : E7) ∈ ball (0 : E7) 1 := mem_ball_self one_pos
  have hld : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ Ψ 0 := by
    obtain ⟨eL, heL⟩ := hinv
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := ball (0 : E7) 1) hΨ isOpen_ball h0
      BoundarylessManifold.isInteriorPoint (by simp) (e := eL) heL
  set L := hld.localInverse with hL
  set Φ' : E7 → Z := Subtype.val ∘ Φ with hΦ'def
  set τ : E7 → E7 := fun y ↦ L (Φ' y) with hτdef
  have hmemS : Φ' p ∈ L.source := by
    have := hld.localInverse_mem_source
    rwa [hΨ0] at this
  have hτp : τ p = 0 := by
    have := hld.localInverse_left_inv (x' := 0) hld.localInverse_mem_target
    simpa [hτdef, hΦ'def, ← hΨ0] using this
  have hLc : ContinuousOn L L.source := hld.contMDiffOn_localInverse.continuousOn
  have hV : IsOpen (Φ' ⁻¹' L.source) := hL ▸ L.open_source.preimage hΦ'.continuous
  have hτc : ContinuousOn τ (Φ' ⁻¹' L.source) := hLc.comp hΦ'.continuous.continuousOn (fun y hy ↦ hy)
  set U : Set E7 := (Φ' ⁻¹' L.source ∩ τ ⁻¹' ball 0 1) ∩ ball 0 1 with hU
  have hUo : IsOpen U := (hτc.isOpen_inter_preimage hV isOpen_ball).inter isOpen_ball
  have hpU : p ∈ U := ⟨⟨hmemS, by rw [mem_preimage, hτp]; exact h0⟩, hp⟩
  have hτsm : ContMDiffOn 𝓘₇ 𝓘₇ ∞ τ U :=
    ContMDiffOn.comp (hld.contMDiffOn_localInverse) hΦ'.contMDiffOn (fun y hy ↦ hy.1.1)
  have hΨτ : ∀ y ∈ U, Ψ (τ y) = Φ' y := fun y hy ↦ hld.localInverse_right_inv hy.1.1
  have key : ∀ {m : ℕ} (u : TauCeti.RoughForm 𝓘₇ Z ℝ m) (y : E7), y ∈ U →
      chartReading Φ' u y = pullAlt (fderiv ℝ τ y) (chartReading Ψ u (τ y)) := by
    intro m u y hy
    have hyo : U ∈ nhds y := hUo.mem_nhds hy
    refine chartReading_chain u y ?_ ?_ ?_
    · filter_upwards [hyo] with z hz
      exact (hΨτ z hz).symm
    · exact (hΨ.contMDiffAt (isOpen_ball.mem_nhds hy.1.2)).mdifferentiableAt (by simp)
    · exact mdifferentiableAt_iff_differentiableAt.1 ((hτsm.contMDiffAt hyo).mdifferentiableAt (by simp))
  have hsm : ∀ {m : ℕ} (c : ℝ) (D : E7 →L[ℝ] E7) (w : Alt m), pullAlt D (c • w) = c • pullAlt D w := by
    intro m c D w; ext v; rfl
  refine ⟨U, τ, fun y ↦ s⁻¹ ^ 3 • chartReading Ψ φh y, ωo,
    hUo, hpU, ?_, fun y hy ↦ hy.1.2, hR1, hO1, hR3, hR4, hO2, ?_, ?_⟩
  · exact contMDiffOn_iff_contDiffOn.1 hτsm
  · intro y hy
    rw [chartReading_val U₀ _ Φ hΦ y |>.symm, key φh y hy, hsm]
  · intro y hy
    have e1 : chartReading Φ om y = chartReading Φ' (extJ U₀ om) y := by
      rw [hΦ'def, chartReading_val U₀ _ Φ hΦ y]
      congr 1
      funext q
      exact (extJ_val U₀ om q).symm
    have hmem : Ψ (τ y) ∈ U₀ := by rw [hΨτ y hy]; exact (Φ y).2
    have hS' : (⟨Ψ (τ y), hmem⟩ : U₀) ∈ S := by
      have : (⟨Ψ (τ y), hmem⟩ : U₀) = Φ y := Subtype.ext (hΨτ y hy)
      rw [this]; exact hS y hy.2
    rw [e1, key _ y hy, ← hO3 (τ y) hy.1.2 hmem hS', hsm]

/-- **`PointRef` for core-cover charts from localised reference readings in `refChart'`** (the analogue of
`pointRef_of_refReading` for `RefPhi` + `RefOmLoc`). `S` must contain the region `[lo, hi]` of the admissible charts. -/
theorem pointRef_of_refLoc (I : ConstructionInput) {lo hi : ℝ} {k : ℕ}
    (φh : TauCeti.RoughForm 𝓘₇ (E3 × I.AH.Y) ℝ 3) (om : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ k)
    (hφ : ∀ q : CoreCover I.P I.AH, phiProd I.P I.AH q = φh q.1)
    (S : Set (CoreCover I.P I.AH)) (hS : ∀ q : CoreCover I.P I.AH, lo ≤ I.P.gs * I.AH.r q.1.2 →
      I.P.gs * I.AH.r q.1.2 ≤ hi → q ∈ S)
    (Φ : E7 → CoreCover I.P I.AH) (s A A₀ e : ℝ) (j : ℕ) (hadm : CoreAdm I lo hi Φ s A)
    (href : ∀ q : CoreCover I.P I.AH, lo ≤ I.P.gs * I.AH.r q.1.2 → I.P.gs * I.AH.r q.1.2 ≤ hi →
      s ≤ max I.P.gs (I.P.gs * I.AH.r q.1.2) →
      RefPhi φh (refChart' I.P I.AH q.1 s) s A₀ ∧
        RefOmLoc (coreCoverOpens I.P I.AH) S om (refChart' I.P I.AH q.1 s) s e j) :
    PointRef (phiProd I.P I.AH) om Φ s A₀ e j := by
  obtain ⟨hs, hΦ, hreg, -, -, -⟩ := hadm
  refine pointRef_of_chart_loc (coreCoverOpens I.P I.AH) φh (phiProd I.P I.AH) om hφ S Φ s A₀ e j hΦ
    (fun p hp ↦ hS _ (hreg p hp).1 (hreg p hp).2.1) (fun p hp ↦ ?_)
  obtain ⟨hlo, hhi, hsle⟩ := hreg p hp
  obtain ⟨h0, h1, h2⟩ := refChart'_props I.P I.AH (Φ p).1 hs hsle
  exact ⟨refChart' I.P I.AH (Φ p).1 s, h1, h0, h2, href (Φ p) hlo hhi hsle⟩

end Loc

end Approx
end EinsteinSmallDiameter
