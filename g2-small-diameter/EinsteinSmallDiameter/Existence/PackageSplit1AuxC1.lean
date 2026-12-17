import EinsteinSmallDiameter.Existence.PackageSplit1AuxE
import EinsteinSmallDiameter.Existence.HolderComp

/-!
# Helpers of `PackageSplit1.lean`: chart estimate for `d(DΘ(φ̃)ũ)`

`gh_chartD_gen`: generic `‖D(DG(g)u)‖_{C^{0,α}(B)} ≤ K ‖u‖_{C^{1,α}(B)}` for `g` valued in a compact
set, `G ∈ C⁴` on an open set (via `‖DG∘g‖_{C^{1,α}}` from `HolderComp.hc_comp_h1` and the `C^{1,α}`
product estimate, which avoids `D²G` as an operator: four-fold `→L` types make instance search
explode); `gh_chartD`: the instance for `Θ` and an admissible background.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `‖D h‖_{C^{0,α}} ≤ ‖h‖_{C^{1,α}}` on any set (the derivative part of the `C^{1,α}` norm). -/
theorem gh_h0_fderiv_le_h1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0)
    (s : Set E7) (u : E7 → F) :
    holderENormOn 0 α s (fderiv ℝ u) ≤ holderENormOn 1 α s u := by
  rw [holderENormOn_zero_eq, holderENormOn_one_eq]
  generalize (⨆ x ∈ s, ‖u x‖ₑ) = A
  generalize (⨆ x ∈ s, ‖fderiv ℝ u x‖ₑ) = B
  generalize eHolderNorm α (s.domRestrict (fderiv ℝ u)) = C
  calc B + C ≤ A + B + C := by gcongr; exact le_add_self
    _ = _ := rfl

theorem gh_h0_extDeriv0 {k : ℕ} (α : ℝ≥0) (s : Set E7) (u : E7 → Alt k) :
    holderENormOn 0 α s (extDeriv u) ≤ ENNReal.ofReal ((k : ℝ) + 1) * holderENormOn 0 α s (fderiv ℝ u) := by
  have hC0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 := gh_h0_clm α s (fun y : E7 →L[ℝ] Alt k => ContinuousAlternatingMap.alternatizeUncurryFin y)
    (fun a b => by
      have := map_sub (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ (n := k)) a b
      simpa using this) hC0.le
    (fun y => ContinuousAlternatingMap.norm_alternatizeUncurryFin_le y) (fderiv ℝ u)
  have e : (fun x => ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ u x)) = extDeriv u := by
    funext x; rfl
  rw [e] at h1
  exact h1

section GHD
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Generic form of the chart estimate: `‖D(DG(g)u)‖_{C^{0,α}} ≤ K‖u‖_{C^{1,α}}` for `g` valued in a
compact `K ⊆ P` with `‖Dg‖, ‖D²g‖ ≤ c`, `DG ∈ C³(P)`. -/
theorem gh_chartD_gen {G : V → W} {P K : Set V} (hP : IsOpen P) (hG : ContDiffOn ℝ 3 (fderiv ℝ G) P)
    (hK : IsCompact K) (hKP : K ⊆ P) {c₀ c : ℝ} (hc₀0 : 0 < c₀) (hc₀ : c₀ ≤ 1) (hc : 0 ≤ c) {α : ℝ≥0}
    (hα1 : α ≤ 1) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (g u : E7 → V), ContDiffOn ℝ 2 g (ball 0 c₀) → (∀ x ∈ ball (0 : E7) c₀, g x ∈ K) →
      (∀ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ g x‖ ≤ c) → (∀ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ c) →
      ContDiffOn ℝ 1 u (ball 0 c₀) →
      holderENormOn 0 α (ball 0 c₀) (fderiv ℝ (fun q => (fderiv ℝ G (g q)) (u q))) ≤
        ENNReal.ofReal Kc * holderENormOn 1 α (ball 0 c₀) u := by
  obtain ⟨M, hM0, hM⟩ := HolderComp.hc_comp_h1 (G := fderiv ℝ G) hP hG hK hKP hc hα1
  refine ⟨4 * M, by positivity, ?_⟩
  intro g u hg2 hgK hgder hgder2 hu
  have h1 := hM hc₀0 hc₀ hg2 hgK (fun y hy => ⟨hgder y hy, hgder2 y hy⟩)
  have hfc : ContDiffOn ℝ 1 (fderiv ℝ G ∘ g) (ball 0 c₀) :=
    ((hG.of_le (by norm_num)).comp (hg2.of_le (by norm_num)) (fun y hy => hKP (hgK y hy)))
  have hb := holderENormOn_one_bilinear hα1 hc₀ (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hfc hu
  have hid := gh_enorm_id_le (V →L[ℝ] W)
  refine (gh_h0_fderiv_le_h1 α (ball (0 : E7) c₀) _).trans ?_
  refine hb.trans ?_
  calc 4 * ‖ContinuousLinearMap.id ℝ (V →L[ℝ] W)‖ₑ * holderENormOn 1 α (ball 0 c₀) (fderiv ℝ G ∘ g) *
        holderENormOn 1 α (ball 0 c₀) u ≤ 4 * 1 * ENNReal.ofReal M * holderENormOn 1 α (ball 0 c₀) u :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hid) h1) le_rfl
    _ = ENNReal.ofReal (4 * M) * holderENormOn 1 α (ball 0 c₀) u := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        have : ENNReal.ofReal 4 = 4 := by simp
        rw [this, mul_one]

end GHD

theorem gh_chartD {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀0 : 0 < c₀) (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (bg ũ : TauCeti.RoughForm 𝓘₇ E7 ℝ 3), AdmissibleBg c₀ C₀ α bg →
      ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) ũ p) (ball 0 c₀) →
      holderENormOn 0 α (ball 0 c₀) (fun p => extDeriv (fun q : E7 =>
          (fderiv ℝ Theta (atPoint (k := 3) bg q) (atPoint (k := 3) ũ q) : Alt 4)) p) ≤
        ENNReal.ofReal K * holderENormOn 1 α (ball 0 c₀) (fun p : E7 => atPoint (k := 3) ũ p) := by
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hΘ : ContDiffOn ℝ ∞ Theta {w : Alt 3 | IsPositive w} := contDiffOn_Theta
  have hG3 : ContDiffOn ℝ 3 (fderiv ℝ Theta) {w : Alt 3 | IsPositive w} :=
    hΘ.fderiv_of_isOpen hP (m := 3) (by simp)
  have hK := isCompact_admissible C₀
  obtain ⟨Kc, hKc0, hKc⟩ := gh_chartD_gen (G := Theta) hP hG3 hK (fun w hw => hw.1)
    hc₀0 hc₀ (le_max_right C₀ 0) hα1
  refine ⟨5 * Kc, by positivity, ?_⟩
  intro bg ũ hbg hũ
  have hit := csnl_adm_iter hbg
  have hg2 : ContDiffOn ℝ 2 (fun p : E7 => atPoint (k := 3) bg p) (ball 0 c₀) :=
    hbg.smooth.of_le (by simp)
  have h := hKc (fun p : E7 => atPoint (k := 3) bg p) (fun p : E7 => atPoint (k := 3) ũ p) hg2
    (fun x hx => ⟨hbg.pos x hx, hbg.metric x hx⟩)
    (fun x hx => by
      have := hit 1 (by simp) x hx
      rwa [norm_iteratedFDeriv_one] at this)
    (fun x hx => by
      have := hit 2 (by simp) x hx
      rwa [AtlasPartsAux4.apa4_it2] at this) hũ
  have e1 := gh_h0_extDeriv0 α (ball (0 : E7) c₀)
    (fun q : E7 => (fderiv ℝ Theta (atPoint (k := 3) bg q) (atPoint (k := 3) ũ q) : Alt 4))
  have h5 : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
  rw [h5] at e1
  refine e1.trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
  exact mul_le_mul' le_rfl h

end Existence
end EinsteinSmallDiameter
