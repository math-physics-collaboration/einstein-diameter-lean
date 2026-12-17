import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import EinsteinSmallDiameter.Existence.SolvAbstract
import TauCeti.Analysis.Normed.Operator.Compact.Estimate

/-!
# G-D: the functional analysis of elliptic estimates (generic)

Everything here is abstract functional analysis; the elliptic input enters only as a
*regularity* hypothesis (the conclusion of the bundle theorem
`TauCeti.SquareChartPartition.memSobolev_of_memSobolev_localOperatorDualCLM` of
`Elliptic/BundleSystems.lean`, or of any other regularity theorem).

* G-D1 `exists_norm_le_of_regularity`: **Gårding from regularity by the closed graph theorem.**
  No symbol estimate is needed for the global elliptic estimate once regularity is known: the
  identity between "`u ∈ H^{s+r-1}` with `Qu ∈ H^s`" (graph norm) and `H^{s+r}` has closed graph.
* G-D2 `surjective_of_maximal_of_injective`: injective + maximal (`Dom A* ⊆ Dom A`) + closed range
  + finite kernel ⇒ surjective (from `Solv.fredholm_index_nonneg_of_maximal`).
* G-D3 `bijective_of_maximal_of_compact_estimate`: the same with closed range and finite kernel
  produced by Peetre's lemma from a compact-remainder estimate. Used for `𝒟*𝒟 + 1`, `𝔤*𝔤`,
  `𝔤*𝖳𝔤`, and `(𝔻⁽ˢ⁾, d*)`'s symmetric part.
* G-D4 `isCompactOperator_comp_symm`: the inverse of such an operator composed with a compact
  inclusion is compact (the operator `R = (𝒟*𝒟+1)⁻¹` on `L²`).
-/

open scoped RealInnerProductSpace
open Filter Topology

namespace EinsteinSmallDiameter
namespace Elliptic

section ClosedGraph

variable {X Y Z D D' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [AddCommGroup D] [Module ℝ D] [TopologicalSpace D] [T2Space D]
  [AddCommGroup D'] [Module ℝ D'] [TopologicalSpace D'] [T2Space D']

/-- **G-D1. Gårding's inequality from regularity (closed graph theorem).** Let `X` (`= H^{s+r}`),
`Z` (`= H^{s+r-1}`, or `L²`) and `Y` (`= H^s`) be Banach spaces embedded continuously in Hausdorff
spaces of distributions `D`, `D'` (`iX` injective), and `Q : D → D'` continuous linear (the
operator on distributions). Assume **regularity**: if `z ∈ Z` has `Q z = y ∈ Y`, then `z ∈ X`.
Then `‖x‖_X ≤ C (‖z‖_Z + ‖y‖_Y)` whenever `x`, `z` represent the same distribution and `Q x = y`.

Proof plan. `G = {(z, y) : Q (iZ z) = iY y}` is closed in `Z × Y` (`isClosed_eq` with the
continuous maps `Q ∘ iZ ∘ fst` and `iY ∘ snd`; `T2Space D'`), hence complete
(`IsClosed.completeSpace_coe`). Define the linear map `Φ : G → X`, `Φ (z, y) = ` the unique `x`
with `iX x = iZ z` (`hreg`, `hiX`; use `Classical.choose` and prove linearity by injectivity of
`iX`). Its graph is closed: if `(zₙ, yₙ) → (z, y)` and `Φ(zₙ, yₙ) → x'` then `iX x' = lim iX (Φ …)
= lim iZ zₙ = iZ z` (`tendsto_nhds_unique`, `T2Space D`). By `LinearMap.continuous_of_isClosed_graph`
`Φ` is bounded; take `C = ‖Φ‖` and use `‖(z, y)‖ ≤ ‖z‖ + ‖y‖` (`Prod.norm_def`). -/
theorem exists_norm_le_of_regularity (iX : X →L[ℝ] D) (iZ : Z →L[ℝ] D) (iY : Y →L[ℝ] D')
    (Q : D →L[ℝ] D') (hiX : Function.Injective iX)
    (hreg : ∀ (z : Z) (y : Y), Q (iZ z) = iY y → ∃ x : X, iX x = iZ z) :
    ∃ C, 0 ≤ C ∧ ∀ (x : X) (z : Z) (y : Y), iX x = iZ z → Q (iZ z) = iY y →
      ‖x‖ ≤ C * (‖z‖ + ‖y‖) := by
  let G : Submodule ℝ (Z × Y) :=
    { carrier := {p | Q (iZ p.1) = iY p.2}
      add_mem' := fun {p q} hp hq => by
        simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, map_add] at hp hq ⊢
        rw [hp, hq]
      zero_mem' := by simp
      smul_mem' := fun c p hp => by
        simp only [Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, map_smul] at hp ⊢
        rw [hp] }
  have hGc : IsClosed (G : Set (Z × Y)) :=
    isClosed_eq (Q.continuous.comp (iZ.continuous.comp continuous_fst))
      (iY.continuous.comp continuous_snd)
  haveI : CompleteSpace G := hGc.completeSpace_coe
  have hG : ∀ p : G, Q (iZ p.1.1) = iY p.1.2 := fun p => p.2
  have hex : ∀ p : G, ∃ x : X, iX x = iZ p.1.1 := fun p => hreg _ _ (hG p)
  choose f hf using hex
  let Φ : G →ₗ[ℝ] X :=
    { toFun := f
      map_add' := fun p q => hiX (by simp [hf]) 
      map_smul' := fun c p => hiX (by simp [hf]) }
  have hcont : Continuous Φ := by
    refine LinearMap.continuous_of_seq_closed_graph Φ (fun u p x hu hx => ?_)
    have h1 : Tendsto (fun n => iX (Φ (u n))) atTop (𝓝 (iX x)) := (iX.continuous.tendsto _).comp hx
    have h2 : Tendsto (fun n => iX (Φ (u n))) atTop (𝓝 (iZ p.1.1)) := by
      have : (fun n => iX (Φ (u n))) = fun n => iZ (u n).1.1 := funext fun n => hf (u n)
      rw [this]
      have : Tendsto (fun n => (u n).1.1) atTop (𝓝 p.1.1) :=
        (continuous_fst.tendsto _).comp ((continuous_subtypeVal.tendsto _).comp hu)
      exact (iZ.continuous.tendsto _).comp this
    exact hiX ((tendsto_nhds_unique h1 h2).trans (hf p).symm)
  let Φc : G →L[ℝ] X := ⟨Φ, hcont⟩
  refine ⟨‖Φc‖, ContinuousLinearMap.opNorm_nonneg _, fun x z y hxz hzy => ?_⟩
  let p : G := ⟨(z, y), by
    exact hzy⟩
  have : x = Φc p := hiX (by rw [hxz]; exact (hf p).symm)
  rw [this]
  calc ‖Φc p‖ ≤ ‖Φc‖ * ‖p‖ := Φc.le_opNorm p
    _ ≤ ‖Φc‖ * (‖z‖ + ‖y‖) := by
      gcongr
      show ‖(z, y)‖ ≤ _
      rw [Prod.norm_def]; exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

end ClosedGraph

section Maximal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **G-D2. Maximal + injective ⇒ surjective.** With the hypotheses of
`Solv.fredholm_index_nonneg_of_maximal`, an injective `A` is onto.

Proof plan. `Solv.fredholm_index_nonneg_of_maximal` gives `A.IsFredholm` and `0 ≤ A.index`.
`A.index = finrank ker - finrank (H ⧸ range)` (`LinearMap.index`, unfold); `ker = ⊥`
(`LinearMap.ker_eq_bot.2 hinj`, `finrank_bot`) so `finrank (H ⧸ range) = 0`; with
`FiniteDimensional` of the quotient (`hF.finite_coker`) this gives `Subsingleton (H ⧸ range)`
(`Module.finrank_zero_iff`), hence `range = ⊤` (`Submodule.Quotient.subsingleton_iff`) and
surjectivity (`LinearMap.range_eq_top`). -/
theorem surjective_of_maximal_of_injective (ι : E →L[ℝ] H) (hι : Function.Injective ι)
    (A : E →L[ℝ] H) (hclosed : IsClosed (A.range : Set H))
    (hker : FiniteDimensional ℝ A.ker)
    (hmax : ∀ z h : H, (∀ x : E, ⟪z, A x⟫ = ⟪h, ι x⟫) → ∃ y : E, ι y = z ∧ A y = h)
    (hinj : Function.Injective A) : Function.Surjective A := by
  obtain ⟨hF, hidx⟩ := Existence.Solv.fredholm_index_nonneg_of_maximal ι hι A hclosed hker hmax
  have hk : LinearMap.ker (A : E →ₗ[ℝ] H) = ⊥ := LinearMap.ker_eq_bot.2 hinj
  have hfin : FiniteDimensional ℝ (H ⧸ LinearMap.range (A : E →ₗ[ℝ] H)) := hF.finite_coker
  have h0 : Module.finrank ℝ (H ⧸ LinearMap.range (A : E →ₗ[ℝ] H)) = 0 := by
    have h1 := A.index_eq_finrank_sub
    rw [hk] at h1
    simp only [finrank_bot] at h1
    omega
  have hs := Module.finrank_zero_iff.1 h0
  have := Submodule.Quotient.subsingleton_iff.1 hs
  exact LinearMap.range_eq_top.1 this

/-- **G-D3. Compact-remainder estimate + maximality + injectivity ⇒ bijective.** If
`‖x‖ ≤ C ‖A x‖ + ‖K x‖` with `K` compact (Gårding, e.g. from G-D1 with a compact inclusion),
`A` is maximal and injective, then `A` is bijective.

Proof plan. Peetre: `ContinuousLinearMap.isClosed_range_of_compact_estimate` and
`ContinuousLinearMap.finiteDimensional_ker_of_compact_estimate` (TauCeti
`Analysis/Normed/Operator/Compact/Estimate.lean`); then `surjective_of_maximal_of_injective`. -/
theorem bijective_of_maximal_of_compact_estimate {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (ι : E →L[ℝ] H) (hι : Function.Injective ι) (A : E →L[ℝ] H)
    (K : E →L[ℝ] G) (hK : IsCompactOperator K) {C : ℝ}
    (hest : ∀ x, ‖x‖ ≤ C * ‖A x‖ + ‖K x‖)
    (hmax : ∀ z h : H, (∀ x : E, ⟪z, A x⟫ = ⟪h, ι x⟫) → ∃ y : E, ι y = z ∧ A y = h)
    (hinj : Function.Injective A) : Function.Bijective A :=

  ⟨hinj, surjective_of_maximal_of_injective ι hι A (A.isClosed_range_of_compact_estimate hK hest)
    (A.finiteDimensional_ker_of_compact_estimate hK hest) hmax hinj⟩

/-- **G-D4. Compact resolvent.** If `A : E ≃L H` is a continuous linear equivalence and
`ι : E → H` is compact, then `ι ∘ A⁻¹ : H → H` is compact (`R = (𝒟*𝒟+1)⁻¹`
viewed on `L²`, compact because `H² ⊂⊂ L²`).

Proof plan. `IsCompactOperator.comp_clm` (`hι.comp_clm A.symm`). -/
theorem isCompactOperator_comp_symm (A : E ≃L[ℝ] H) (ι : E →L[ℝ] H) (hι : IsCompactOperator ι) :
    IsCompactOperator (ι ∘L (A.symm : H →L[ℝ] E)) := by
  exact hι.comp_clm (A.symm : H →L[ℝ] E)

end Maximal

end Elliptic
end EinsteinSmallDiameter
