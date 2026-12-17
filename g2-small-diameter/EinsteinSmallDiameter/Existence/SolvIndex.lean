import EinsteinSmallDiameter.Existence.SolvAbstract
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# The solvability proposition: index bookkeeping for the ellipticity lemma for `𝔻^(t)`, the gauge transfer and the bootstrap

Route A slice: `𝔤*(𝖳η) = 0`, `𝖳 = 1 - (7/9)π₁`.

* `index_nonneg_of_path_of_symmetric` (assembly): index ≥ 0 along a Fredholm path starting
  at "maximal operator + compact" (the ellipticity lemma for `𝔻^(t)`: `Q_s = (𝔻⁽ˢ⁾, d*)`, `Q₀ = diag(1,-4)⁻¹(S_sym + K)`).
* `existsUnique_of_index_nonneg` (lemma): the counting argument of the ellipticity lemma for `𝔻^(t)`.
* `surjective_of_index_nonneg` (lemma): Fredholm, index ≥ 0, injective ⇒ surjective.
* `isFredholm_index_nonneg_of_compact_conj` (lemma): the index transfer to the Route A slice.
* `bootstrap`: the two-step regularity induction.
-/

open scoped RealInnerProductSpace
open ContinuousLinearMap Set

set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace Solv

variable {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Lemma.** A Fredholm operator with `index ≥ 0` that is injective is surjective.
Proof plan. As the last step of `surjective_of_continuousOn_of_index_nonneg` (G-A2):
`LinearMap.index` unfolds to `finrank ker - finrank (F ⧸ range)`; `ker = ⊥`, so the quotient has
finrank `0` and (being finite-dimensional, `hT.finite_coker`) is trivial
(`Module.finrank_zero_iff`, `Submodule.Quotient.subsingleton_iff`), so `range = ⊤`. -/
theorem surjective_of_index_nonneg {T : E →L[ℝ] F} (hT : T.IsFredholm) (hind : 0 ≤ T.index)
    (hinj : Function.Injective T) : Function.Surjective T := by
  have hk : Module.finrank ℝ (LinearMap.ker (T : E →ₗ[ℝ] F)) = 0 := by
    have : LinearMap.ker (T : E →ₗ[ℝ] F) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    rw [this]; simp
  have h := index_eq_finrank_sub T
  rw [hk] at h
  have := hT.finite_coker
  have hc : Module.finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) = 0 := by
    omega
  have hs : Subsingleton (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) :=
    Module.finrank_zero_iff.mp hc
  have := Submodule.Quotient.subsingleton_iff.mp hs
  exact LinearMap.range_eq_top.mp this

/-- **The ellipticity lemma for `𝔻^(t)`, index part (assembly).** Let `Q s : E → H` (`s ∈ [0,1]`) be a continuous path
of Fredholm operators with `Q 0 = S + K`, `K` compact and `S` maximal (in the sense of
`Solv.fredholm_index_nonneg_of_maximal`) with closed range and finite kernel. Then
`index (Q 1) ≥ 0`.
Use: `Q s = (𝔻⁽ˢ⁾, d*) : H¹(TM ⊕ ℝ) → L²(T*M ⊕ ℝ)` after the constant rescaling
`diag(1, -4)`, `S = ` its formally self-adjoint part, `K = ` the order-0 rest. -/
theorem index_nonneg_of_path_of_symmetric (Q : ℝ → E →L[ℝ] H)
    (hQ : ContinuousOn Q (Icc 0 1)) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (Q s).IsFredholm)
    (ι : E →L[ℝ] H) (hι : Function.Injective ι) (S K : E →L[ℝ] H) (hK : IsCompactOperator K)
    (hQ0 : Q 0 = S + K) (hclosed : IsClosed (S.range : Set H))
    (hker : FiniteDimensional ℝ S.ker)
    (hmax : ∀ z h : H, (∀ x : E, ⟪z, S x⟫ = ⟪h, ι x⟫) → ∃ y : E, ι y = z ∧ S y = h) :
    0 ≤ (Q 1).index := by
  obtain ⟨hSF, hSI⟩ := fredholm_index_nonneg_of_maximal ι hι S hclosed hker hmax
  have h0 : (Q 0).index = S.index := by
    rw [hQ0]; exact ContinuousLinearMap.index_add_of_isCompactOperator hSF hK
  rw [← ContinuousOn.index_eq_of_isPreconnected hQ hF isPreconnected_Icc
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one), h0]
  exact hSI

/-- **Lemma. The ellipticity lemma for `𝔻^(t)`, counting.** Let `Q : E → H` be Fredholm with
`index ≥ 0`, `ℓ : E → ℝ` (`(V,u) ↦ ∫u`) and `m : H → ℝ` (`(ϑ, h) ↦ ∫h`), `m ≠ 0`, with
`m ∘ Q = 0` (`∫ d*V = 0`) and `ker Q ∩ ker ℓ = 0` (the uniform estimate for the gauge pairs `(V,u)`, hypothesis (I2)). Then for every
`h` with `m h = 0` there is exactly one `e` with `ℓ e = 0` and `Q e = h`.

TRUE: `dim ker Q ≤ 1` (ℓ injective on `ker Q`), `codim range ≥ 1` (`range ⊆ ker m`), index ≥ 0
forces `dim ker = 1 = codim`, so `range = ker m` and `ker Q = ℝ k₀` with `ℓ k₀ ≠ 0`.
Proof plan. `LinearMap.finrank_le_finrank_add_finrank_ker`-type bound for `ℓ` on `ker Q`
(`ℓ.domRestrict`, injective); `Submodule.finrank_quotient` and `LinearMap.ker` of `m` has
codimension `1` (`LinearMap.finrank_range_add_finrank_ker` on `m`, surjective since `m ≠ 0`);
`range ⊆ ker m` with equal finite codimension ⇒ equal (`Submodule.eq_of_le_of_finrank_eq` on
quotients); existence: correct a preimage by a multiple of `k₀`; uniqueness: `ker Q ∩ ker ℓ = 0`. -/
theorem existsUnique_of_index_nonneg {Q : E →L[ℝ] H} (hF : Q.IsFredholm) (hind : 0 ≤ Q.index)
    (ℓ : E →L[ℝ] ℝ) (m : H →L[ℝ] ℝ) (hm : m ≠ 0) (hmQ : ∀ e, m (Q e) = 0)
    (hinj : ∀ e, ℓ e = 0 → Q e = 0 → e = 0) :
    ∀ h, m h = 0 → ∃! e, ℓ e = 0 ∧ Q e = h := by
  intro h hh
  have := hF.finite_ker
  have := hF.finite_coker
  set R := LinearMap.range (Q : E →ₗ[ℝ] H) with hR
  set K := LinearMap.ker (Q : E →ₗ[ℝ] H) with hK
  have hRm : ∀ x ∈ R, m x = 0 := by
    rintro _ ⟨e, rfl⟩; exact hmQ e
  obtain ⟨h1, hh1⟩ : ∃ h1, m h1 ≠ 0 := by
    by_contra hc; push Not at hc; exact hm (ContinuousLinearMap.ext hc)
  have hmem : ∀ x : H, Submodule.Quotient.mk (p := R) x = 0 ↔ x ∈ R := fun x =>
    Submodule.Quotient.mk_eq_zero R
  -- finrank K ≤ 1
  have hK1 : Module.finrank ℝ K ≤ 1 := by
    have hinjK : Function.Injective ((ℓ : E →ₗ[ℝ] ℝ).domRestrict K) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro ⟨e, he⟩ h0
      have h0' : ℓ e = 0 := h0
      have : e = 0 := hinj e h0' he
      subst this; rfl
    simpa using LinearMap.finrank_le_finrank_of_injective hinjK
  have hC1 : 1 ≤ Module.finrank ℝ (H ⧸ R) := by
    have : Module.finrank ℝ (H ⧸ R) ≠ 0 := by
      intro h0
      have hs := Module.finrank_zero_iff.mp h0
      have : (Submodule.Quotient.mk h1 : H ⧸ R) = 0 := Subsingleton.elim _ _
      exact hh1 (hRm _ ((hmem h1).1 this))
    omega
  have hidx : Q.index = (Module.finrank ℝ K : ℤ) - Module.finrank ℝ (H ⧸ R) :=
    index_eq_finrank_sub Q
  have hC : Module.finrank ℝ (H ⧸ R) = 1 := by omega
  have hKK : Module.finrank ℝ K = 1 := by omega
  -- existence of preimage
  have hhR : h ∈ R := by
    by_contra hnot
    have hne : (Submodule.Quotient.mk h : H ⧸ R) ≠ 0 := fun h0 => hnot ((hmem h).1 h0)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 hC (Submodule.Quotient.mk h1)
    have : c • h - h1 ∈ R := by
      rw [← hmem, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hc, sub_self]
    have := hRm _ this
    simp [hh] at this
    exact hh1 this
  obtain ⟨e0, he0⟩ := hhR
  obtain ⟨k, hk0⟩ : ∃ k : K, k ≠ 0 := by
    have : 0 < Module.finrank ℝ K := by omega
    exact Module.finrank_pos_iff_exists_ne_zero.mp this
  have hkQ : Q (k : E) = 0 := k.2
  have hkℓ : ℓ (k : E) ≠ 0 := fun h0 => hk0 (Subtype.ext (hinj _ h0 hkQ))
  refine ⟨e0 - (ℓ e0 / ℓ k) • (k : E), ⟨?_, ?_⟩, ?_⟩
  · simp [map_sub, hkℓ]
  · simp [hkQ]; exact he0
  · rintro e ⟨he1, he2⟩
    have : e - (e0 - (ℓ e0 / ℓ k) • (k : E)) = 0 := by
      apply hinj
      · simp [map_sub, hkℓ, he1]
      · simp [hkQ, he2]; exact sub_eq_zero.mpr he0.symm
    exact sub_eq_zero.mp this

/-- **Lemma. Index transfer to another slice.** Let
`L : E → F` be Fredholm with `index ≥ 0`, `Φ : E ≃L E'` (`Π_𝖳 : 𝒳 → 𝒳_𝖳`, `η ↦ η - 𝔤G_𝖳𝔤*(𝖳η)`,
times the identity on multipliers), `K : E → F` compact (`η ↦ L_W T₁`), and `L' ∘ Φ = L - K`.
Then `L'` is Fredholm with `index ≥ 0`.
Proof plan. `L - K` is Fredholm with the same index
(`ContinuousLinearMap.IsFredholm.add_of_isCompactOperator`,
`ContinuousLinearMap.index_add_of_isCompactOperator` with `-K`, `IsCompactOperator.neg`);
`L' = (L - K) ∘ Φ⁻¹` (`ContinuousLinearMap.ext`, `ContinuousLinearEquiv.apply_symm_apply`);
`ContinuousLinearEquiv.isFredholm`, `IsFredholm.comp`, `IsFredholm.index_comp`, and the index of an
isomorphism is `0` (`LinearMap.index` with trivial kernel and cokernel). -/
theorem isFredholm_index_nonneg_of_compact_conj {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E'] {L : E →L[ℝ] F} (hL : L.IsFredholm)
    (hind : 0 ≤ L.index) (L' : E' →L[ℝ] F) (Φ : E ≃L[ℝ] E') (K : E →L[ℝ] F)
    (hK : IsCompactOperator K) (h : ∀ x, L' (Φ x) = L x - K x) :
    L'.IsFredholm ∧ 0 ≤ L'.index := by
  have hLK : (L + -K).IsFredholm := hL.add_of_isCompactOperator hK.neg
  have hiLK : (L + -K).index = L.index := index_add_of_isCompactOperator hL hK.neg
  have heq : L' = (L + -K) ∘L (Φ.symm : E' →L[ℝ] E) := by
    ext x
    have := h (Φ.symm x)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at this
    simp [this, sub_eq_add_neg]
  subst heq
  refine ⟨hLK.comp_equiv Φ.symm, ?_⟩
  rw [index_comp_equiv, hiLK]; exact hind

/-- **Proved. The regularity bootstrap** as an induction on predicates: `Pη k` ("`η ∈ Hᵏ`")
and `Pv k` ("`v ∈ Hᵏ`") with `η ∈ Hᵏ ⇒ v ∈ H^{k+1}` (`(𝔻, d*)` regularity) and
`v ∈ H^{k+1} ⇒ η ∈ H^{k+1}` (`𝒟` regularity); from `k = 1` everything holds at every order. -/
theorem bootstrap (Pη Pv : ℕ → Prop) (h1 : Pη 1) (hv : ∀ k, Pη k → Pv (k + 1))
    (hη : ∀ k, Pv (k + 1) → Pη (k + 1)) : ∀ k, 1 ≤ k → Pη k ∧ Pv (k + 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact ⟨h1, hv 1 h1⟩
    · have h := (ih hpos).2
      exact ⟨hη k h, hv (k + 1) (hη k h)⟩

end Solv
end Existence
end EinsteinSmallDiameter
