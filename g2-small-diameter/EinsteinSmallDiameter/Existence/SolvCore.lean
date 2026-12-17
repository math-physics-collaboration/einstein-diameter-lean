import EinsteinSmallDiameter.Existence.SolvAbstract
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Fredholm.Regularity

/-!
# The solvability proposition at fixed index: the index argument in the Hilbert setting (problem-specific core)

Abstract form of the homotopy `𝔏_t`, with the spaces:
* `X = 𝒳` (the `H¹` gauge slice of 3-forms), `V = 𝒱` (`H¹` multiplier pairs with `d*V = 0`,
  `∫u = 0`), both Banach; `Y = 𝒴 = {f ∈ L²(Λ⁴) : df ∈ L²}`, a real Hilbert space;
* `P = P_φ`, `R = 𝖱 = ⋆𝔤 G 𝔞`, `μ = μ_φ`, and `homotopy P R μ t = 𝔏_t : (η, v) ↦ Pη - t𝖱η - μv`;
* `β = (τ₀𝔻⁽¹⁾)⁻¹ ∘ B_φ : 𝒴 → 𝒱` (the ellipticity lemma for `𝔻^(t)`; the Dirac lemma, (iv)), so `ker β = 𝒴_B`;
* `A_h = P - R : 𝒳 → 𝒴_B` (`(P - R).codRestrict (ker β)`).

Proved here: `continuous_homotopy`, `surjective_homotopy_zero` (proved
from G-A2, G-A3 and Tau Ceti's Peetre lemma), `isFredholm_index_nonneg_of_maximal_regularity`
(Step 3 assembly, proved from G-A1, Peetre and Tau Ceti's regularity transfer).
-/

open scoped RealInnerProductSpace
open ContinuousLinearMap Set

set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace Solv

section Homotopy

variable {X V Y G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The homotopy `𝔏_t(η, v) = Pη - t𝖱η - μ(v)`. -/
noncomputable def homotopy (P R : X →L[ℝ] Y) (μ : V →L[ℝ] Y) (t : ℝ) : X × V →L[ℝ] Y :=
  (P - t • R).coprod (-μ)

theorem homotopy_one (P R : X →L[ℝ] Y) (μ : V →L[ℝ] Y) :
    homotopy P R μ 1 = (P - R).coprod (-μ) := by
  simp [homotopy]

/-- **Lemma.** `t ↦ 𝔏_t` is continuous in operator norm (it is affine in `t`).
Proof plan. `homotopy P R μ t = homotopy P R μ 0 - t • (R ∘L fst)` (`ContinuousLinearMap.ext`,
`coprod_apply`, `sub_smul`); then `continuous_const.sub (continuous_id.smul continuous_const)`. -/
theorem continuous_homotopy (P R : X →L[ℝ] Y) (μ : V →L[ℝ] Y) :
    Continuous (homotopy P R μ) := by
  have h : homotopy P R μ = fun t : ℝ => homotopy P R μ 0 - t • (R ∘L fst ℝ X V) := by
    funext t
    ext z <;> simp [homotopy]
  rw [h]
  exact continuous_const.sub (continuous_id.smul continuous_const)

/-- **Steps 1, 2 and 4 of the solvability proposition (assembly).** Suppose
* (Step 1) for each `t ∈ [0,1]` the compact-remainder estimate
  `‖z‖ ≤ C t ‖𝔏_t z‖ + ‖K t z‖` with `K t` compact;
* (Step 2) `β : Y → V` with `β ∘ μ = id` and `β ∘ (P - R) = 0`;
* (Step 3) `A_h = (P - R) : X → ker β` is Fredholm with `index ≥ 0`;
* `𝔏₀` is injective (from the a priori estimate and the regularity bootstrap).
Then `𝔏₀` is onto `Y`. -/
theorem surjective_homotopy_zero (P R : X →L[ℝ] Y) (μ : V →L[ℝ] Y)
    (K : ℝ → X × V →L[ℝ] G) (hK : ∀ t, IsCompactOperator (K t)) (C : ℝ → ℝ)
    (hest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ‖z‖ ≤ C t * ‖homotopy P R μ t z‖ + ‖K t z‖)
    (β : Y →L[ℝ] V) (hβμ : ∀ v, β (μ v) = v) (hβA : ∀ x, β ((P - R) x) = 0)
    (hA : ((P - R).codRestrict (LinearMap.ker (β : Y →ₗ[ℝ] V)) hβA).IsFredholm)
    (hAind : 0 ≤ ((P - R).codRestrict (LinearMap.ker (β : Y →ₗ[ℝ] V)) hβA).index)
    (hinj : Function.Injective (homotopy P R μ 0)) :
    Function.Surjective (homotopy P R μ 0) := by
  obtain ⟨hF, hI⟩ := isFredholm_coprod_neg_of_split (P - R) μ β hβμ hβA hA
  refine surjective_of_continuousOn_of_index_nonneg (homotopy P R μ)
    (continuous_homotopy P R μ).continuousOn
    (fun t ht => finiteDimensional_ker_of_compact_estimate _ (hK t) (hest t ht))
    (fun t ht => isClosed_range_of_compact_estimate _ (hK t) (hest t ht))
    ?_ ?_ hinj
  · rw [homotopy_one]; exact hF
  · rw [homotopy_one, hI]; exact hAind

end Homotopy

section Step3

variable {E H X₁ Y₁ G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Step 3 of the solvability proposition (assembly).** Let `E` (`= 𝒮² ∩ {dη ∈ L²}`, graph
norm), `H` (`= 𝒮²`, Hilbert), `A : E → H` (`η ↦ Π⋆Pη`) with
* the compact-remainder estimate `‖η‖ ≤ C ‖Aη‖ + ‖Kη‖`;
* maximality.
Let `A_h : X₁ → Y₁` (`𝒳 → 𝒴_B`) be intertwined with `A` by injections `i : X₁ → E` (inclusion),
`j : Y₁ → H` (`f ↦ ⋆f`, dense range), with regularity: `Aη = j f` forces `η ∈ i(X₁)`.
Then `A_h` is Fredholm with `index A_h ≥ 0`.

Proof: G-A1 (with Peetre) for `A`, then `ContinuousLinearMap.IsFredholm.of_regularity` and
`ContinuousLinearMap.IsFredholm.index_eq_of_regularity`. -/
theorem isFredholm_index_nonneg_of_maximal_regularity (ι : E →L[ℝ] H)
    (hι : Function.Injective ι) (A : E →L[ℝ] H) (K : E →L[ℝ] G) (hK : IsCompactOperator K)
    {C : ℝ} (hest : ∀ x, ‖x‖ ≤ C * ‖A x‖ + ‖K x‖)
    (hmax : ∀ z h : H, (∀ x : E, ⟪z, A x⟫ = ⟪h, ι x⟫) → ∃ y : E, ι y = z ∧ A y = h)
    (Ah : X₁ →L[ℝ] Y₁) (i : X₁ →L[ℝ] E) (j : Y₁ →L[ℝ] H)
    (hcomm : ∀ x, A (i x) = j (Ah x)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hjd : DenseRange j) (hreg : ∀ x y, A x = j y → ∃ x', i x' = x) :
    Ah.IsFredholm ∧ 0 ≤ Ah.index := by
  obtain ⟨hF, hI⟩ := fredholm_index_nonneg_of_maximal ι hι A
    (isClosed_range_of_compact_estimate _ hK hest)
    (finiteDimensional_ker_of_compact_estimate _ hK hest) hmax
  refine ⟨hF.of_regularity (i := (i : X₁ →ₗ[ℝ] E)) (j := (j : Y₁ →ₗ[ℝ] H)) hcomm hi hj hjd hreg,
    ?_⟩
  rw [hF.index_eq_of_regularity (i := (i : X₁ →ₗ[ℝ] E)) (j := (j : Y₁ →ₗ[ℝ] H)) hcomm hi hj hjd
    hreg]
  exact hI

end Step3

end Solv
end Existence
end EinsteinSmallDiameter
