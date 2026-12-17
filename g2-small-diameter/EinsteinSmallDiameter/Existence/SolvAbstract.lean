import TauCeti.Analysis.Fredholm.SemiFredholm
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.Fredholm.Basic

/-!
# The solvability proposition, layer G-A: the abstract functional analysis

The fixed-index surjectivity of the linearised operator `𝔏` (the solvability proposition)
is proved by the homotopy `𝔏_t` on the
Hilbert (`L²`/Sobolev) scale, where:
* only the inequality `index ≥ 0` is needed at the decoupled end `t = 1`, and it follows from
  *maximality* of the compressed operator `A` alone (`fredholm_index_nonneg_of_maximal`), so the
  self-adjointness of `A` (and with it the density of smooth forms in the graph of `d`) is never
  used;
* the nonlinear step needs `𝔏⁻¹` only on smooth data, because the Picard iteration of the conditional
  existence theorem can be run through smooth forms and its limit taken in the Hölder space
  (`exists_solution_of_restricted_inverse`); so only the smooth version of the solvability
  hypothesis is needed.

This file contains the four generic statements (no geometry). All four are proved; each
with a complete proof plan. Library results used are quoted with their exact names.
-/

open scoped RealInnerProductSpace
open ContinuousLinearMap Filter Topology

namespace EinsteinSmallDiameter
namespace Existence
namespace Solv

section Hilbert

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **G-A1. Maximal operators have index `≥ 0`.** Let `ι : E → H` be an injective bounded map of a
Banach space into a Hilbert space and `A : E → H` bounded, with closed range and
finite-dimensional kernel. Suppose `A` is *maximal* (its weak adjoint equation is solvable in `E`):
whenever `z, h ∈ H` satisfy `⟪z, A x⟫ = ⟪h, ι x⟫` for all `x ∈ E`, there is `y ∈ E` with
`ι y = z` and `A y = h`. Then `A` is Fredholm and `index A ≥ 0`.

Use: Step 3 of the solvability proposition, for the compression `A = Π ⋆P Π` on
`E = 𝒮² ∩ D` (`D` = `L²` 3-forms with `dη ∈ L²`); only the
half "`Dom(A*) ⊆ E`" of self-adjointness is needed.

Proof plan. If `h ⊥ range A` then `⟪h, A x⟫ = 0 = ⟪0, ι x⟫` for all `x`, so by maximality
`h = ι y` with `A y = 0`: `(range A)ᗮ ⊆ ι '' ker A`, hence `finrank (range A)ᗮ ≤ finrank ker A`
(`ι` injective; `LinearMap.finrank_map_le`, `Submodule.finrank_mono`). Since the range is closed,
`H ⧸ range A ≃ (range A)ᗮ` (`Submodule.quotientEquivOfIsCompl` with
`Submodule.isCompl_orthogonal_of_hasOrthogonalProjection`, after
`Submodule.HasOrthogonalProjection` from closedness, e.g. `IsClosed.completeSpace_coe`). So the
cokernel is finite-dimensional with `finrank coker ≤ finrank ker`; conclude with
`ContinuousLinearMap.isFredholm_iff_finite_ker_coker` and `LinearMap.index` (the definition
`finrank ker - finrank coker`). -/
theorem fredholm_index_nonneg_of_maximal (ι : E →L[ℝ] H) (hι : Function.Injective ι)
    (A : E →L[ℝ] H) (hclosed : IsClosed (A.range : Set H))
    (hker : FiniteDimensional ℝ A.ker)
    (hmax : ∀ z h : H, (∀ x : E, ⟪z, A x⟫ = ⟪h, ι x⟫) → ∃ y : E, ι y = z ∧ A y = h) :
    A.IsFredholm ∧ 0 ≤ A.index := by
  have hsub : (LinearMap.range (A : E →ₗ[ℝ] H))ᗮ ≤
      (LinearMap.ker (A : E →ₗ[ℝ] H)).map (ι : E →ₗ[ℝ] H) := by
    intro z hz
    have := hmax z 0 (fun x => by
      rw [Submodule.mem_orthogonal'] at hz
      have h := hz (A x) ⟨x, rfl⟩
      simpa using h)
    obtain ⟨y, rfl, hy⟩ := this
    exact ⟨y, hy, rfl⟩
  have : FiniteDimensional ℝ ((LinearMap.ker (A : E →ₗ[ℝ] H)).map (ι : E →ₗ[ℝ] H)) :=
    inferInstance
  have : FiniteDimensional ℝ (LinearMap.range (A : E →ₗ[ℝ] H))ᗮ :=
    Submodule.finiteDimensional_of_le hsub
  have hF : A.IsFredholm :=
    IsFredholm.of_finite_ker_of_isClosed_range_of_finite_orthogonal A hker hclosed
      (by simpa using (inferInstance : FiniteDimensional ℝ (LinearMap.range (A : E →ₗ[ℝ] H))ᗮ))
  refine ⟨hF, ?_⟩
  have : CompleteSpace A.range := hclosed.completeSpace_coe
  have e := Submodule.quotientEquivOfIsCompl (LinearMap.range (A : E →ₗ[ℝ] H))
    (LinearMap.range (A : E →ₗ[ℝ] H))ᗮ (Submodule.isCompl_orthogonal_of_hasOrthogonalProjection)
  have h1 : Module.finrank ℝ (H ⧸ LinearMap.range (A : E →ₗ[ℝ] H)) ≤
      Module.finrank ℝ (LinearMap.ker (A : E →ₗ[ℝ] H)) := by
    rw [LinearEquiv.finrank_eq e]
    calc _ ≤ Module.finrank ℝ ((LinearMap.ker (A : E →ₗ[ℝ] H)).map (ι : E →ₗ[ℝ] H)) :=
          Submodule.finrank_mono hsub
      _ ≤ _ := Submodule.finrank_map_le _ _
  rw [index_eq_finrank_sub]
  have := Int.ofNat_le.mpr h1
  omega

theorem A2 {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (T : ℝ → E →L[ℝ] F)
    (hT : ContinuousOn T (Set.Icc 0 1))
    (hker : ∀ t ∈ Set.Icc (0 : ℝ) 1, FiniteDimensional ℝ (T t).ker)
    (hrange : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsClosed ((T t).range : Set F))
    (h1 : (T 1).IsFredholm) (hind : 0 ≤ (T 1).index) (hinj : Function.Injective (T 0)) :
    Function.Surjective (T 0) := by
  have h01 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (T 0).IsFredholm :=
    ContinuousOn.isFredholm_of_isPreconnected hT hker hrange isPreconnected_Icc h11 h1 h01
  have hi := ContinuousOn.index_eq_of_isPreconnected hT
    (fun t ht => ContinuousOn.isFredholm_of_isPreconnected hT hker hrange isPreconnected_Icc h11 h1 ht)
    isPreconnected_Icc h01 h11
  have hk : Module.finrank ℝ (LinearMap.ker ((T 0 : E →L[ℝ] F) : E →ₗ[ℝ] F)) = 0 := by
    have : LinearMap.ker ((T 0 : E →L[ℝ] F) : E →ₗ[ℝ] F) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    rw [this]; simp
  have := index_eq_finrank_sub (T 0)
  rw [hk] at this
  have := h0.finite_coker
  have hc : Module.finrank ℝ (F ⧸ LinearMap.range ((T 0 : E →L[ℝ] F) : E →ₗ[ℝ] F)) = 0 := by
    have : (0:ℤ) ≤ (T 0).index := hi ▸ hind
    omega
  have hs : Subsingleton (F ⧸ LinearMap.range ((T 0 : E →L[ℝ] F) : E →ₗ[ℝ] F)) :=
    Module.finrank_zero_iff.mp hc
  have := Submodule.Quotient.subsingleton_iff.mp hs
  exact LinearMap.range_eq_top.mp this

/-- **G-A2. Homotopy of upper semi-Fredholm operators.** Let `T t : E → F` (`F` a Hilbert space)
depend continuously on `t ∈ [0,1]`, each with closed range and finite-dimensional kernel. If
`T 1` is Fredholm with `index (T 1) ≥ 0` and `T 0` is injective, then `T 0` is surjective.

Use: Step 1 + Conclusion of the solvability proposition (Kato IV.5.17),
for `T t = 𝔏_t = P - t𝖱 - μ` on `H¹`-slice × `H¹`-multipliers → `{f ∈ L² : df ∈ L²}`.

Proof plan. `ContinuousOn.isFredholm_of_isPreconnected` (with `s = Set.Icc 0 1`,
`isPreconnected_Icc`, `x₀ = 1`) gives `(T 0).IsFredholm`; then
`ContinuousOn.index_eq_of_isPreconnected` gives `index (T 0) = index (T 1) ≥ 0`. Injectivity gives
`finrank ker (T 0) = 0` (`LinearMap.ker_eq_bot`), so `finrank (F ⧸ range) ≤ 0`, the quotient is
trivial (`Submodule.finrank_quotient_eq_zero`-type lemma / `Module.finrank_eq_zero_iff`), hence
`range (T 0) = ⊤` (`Submodule.Quotient.subsingleton_iff`) and `T 0` is surjective
(`LinearMap.range_eq_top`). -/
theorem surjective_of_continuousOn_of_index_nonneg {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (T : ℝ → E →L[ℝ] F)
    (hT : ContinuousOn T (Set.Icc 0 1))
    (hker : ∀ t ∈ Set.Icc (0 : ℝ) 1, FiniteDimensional ℝ (T t).ker)
    (hrange : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsClosed ((T t).range : Set F))
    (h1 : (T 1).IsFredholm) (hind : 0 ≤ (T 1).index) (hinj : Function.Injective (T 0)) :
    Function.Surjective (T 0) := by
  have h01 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (T 0).IsFredholm :=
    ContinuousOn.isFredholm_of_isPreconnected hT hker hrange isPreconnected_Icc h11 h1 h01
  have hi := ContinuousOn.index_eq_of_isPreconnected hT
    (fun t ht => ContinuousOn.isFredholm_of_isPreconnected hT hker hrange isPreconnected_Icc h11 h1 ht)
    isPreconnected_Icc h01 h11
  have hk : Module.finrank ℝ (LinearMap.ker ((T 0 : E →L[ℝ] F) : E →ₗ[ℝ] F)) = 0 := by
    have : LinearMap.ker ((T 0 : E →L[ℝ] F) : E →ₗ[ℝ] F) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    rw [this]; simp
  have := index_eq_finrank_sub (T 0)
  rw [hk] at this
  have := h0.finite_coker
  have hc : Module.finrank ℝ (F ⧸ LinearMap.range ((T 0 : E →L[ℝ] F) : E →ₗ[ℝ] F)) = 0 := by
    have : (0:ℤ) ≤ (T 0).index := hi ▸ hind
    omega
  have hs : Subsingleton (F ⧸ LinearMap.range ((T 0 : E →L[ℝ] F) : E →ₗ[ℝ] F)) :=
    Module.finrank_zero_iff.mp hc
  have := Submodule.Quotient.subsingleton_iff.mp hs
  exact LinearMap.range_eq_top.mp this

end Hilbert

section Banach

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **G-A3. Splitting off the multipliers.** Let `A : E → F`, `μ : V → F`, and let `β : F → V`
satisfy `β ∘ μ = id` and `β ∘ A = 0`. Write `A₀ : E → ker β` for `A` with restricted codomain.
If `A₀` is Fredholm, then `T (x, v) = A x - μ v` is Fredholm with the same index.

Use: Step 2 of the solvability proposition: `F = Y`, `β = (τ₀ 𝔻⁽¹⁾)⁻¹ ∘ B_φ`
(the ellipticity lemma for `𝔻^(t)`; the Dirac lemma, (iv)), `ker β = Y_B`, `A = A_h = P - 𝖱`, `T = 𝔏₁`.

Proof plan. `Φ : ker β × V → F`, `(k, v) ↦ k + μ v` is a continuous linear equivalence with inverse
`f ↦ (f - μ (β f), β f)` (`ContinuousLinearEquiv.equivOfInverse`), and
`T = Φ ∘ (A₀.prodMap (-id))` (`ContinuousLinearMap.ext`, using `β (A x) = 0`). `-id` is Fredholm of
index `0` (invertible), `IsFredholm.prodMap` (TauCeti `Analysis/Fredholm/Prod.lean`) and its index
lemma give `index (A₀ × -id) = index A₀`, and composing with the isomorphism `Φ` changes neither
property (`IsFredholm.index_comp` with `Φ` Fredholm of index `0`). -/
theorem isFredholm_coprod_neg_of_split (A : E →L[ℝ] F) (μ : V →L[ℝ] F) (β : F →L[ℝ] V)
    (hβμ : ∀ v, β (μ v) = v) (hβA : ∀ x, β (A x) = 0)
    (hA : (A.codRestrict (LinearMap.ker (β : F →ₗ[ℝ] V)) hβA).IsFredholm) :
    (A.coprod (-μ)).IsFredholm ∧
      (A.coprod (-μ)).index = (A.codRestrict (LinearMap.ker (β : F →ₗ[ℝ] V)) hβA).index := by
  let K := LinearMap.ker (β : F →ₗ[ℝ] V)
  have hmem : ∀ f : F, f - μ (β f) ∈ K := fun f => by
    simp [K, hβμ]
  have hc : ∀ f, (((ContinuousLinearMap.id ℝ F - μ ∘L β).codRestrict K hmem f : K) : F) =
      f - μ (β f) := fun _ => rfl
  have hc2 : ∀ x, ((A.codRestrict K hβA x : K) : F) = A x := fun _ => rfl
  let Φ : (K × V) ≃L[ℝ] F :=
    ContinuousLinearEquiv.equivOfInverse
      (K.subtypeL.coprod μ)
      (((ContinuousLinearMap.id ℝ F - μ ∘L β).codRestrict K hmem).prod β)
      (fun ⟨k, v⟩ => by
        have hk : β (k : F) = 0 := k.2
        ext <;> simp [hk, hβμ, hc])
      (fun f => by simp [hc])
  have hT : A.coprod (-μ) = (Φ : (K × V) →L[ℝ] F) ∘L
      ((A.codRestrict K hβA).prodMap (-(ContinuousLinearMap.id ℝ V))) := by
    ext x <;> simp [Φ, sub_eq_add_neg, hc2]
  have hid : (-(ContinuousLinearMap.id ℝ V)).IsFredholm := IsFredholm.id.neg
  have hP := hA.prodMap hid
  rw [hT]
  refine ⟨hP.equiv_comp Φ, ?_⟩
  rw [index_equiv_comp]
  exact (hA.index_prodMap hid).trans (by simp)

end Banach

section Iteration

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **G-A4. Contraction through a restricted inverse.** Let `L : X → Y` be bounded with the a priori
estimate `‖x‖ ≤ C ‖L x‖`, and suppose `L` is only known to be onto a set `D` of "smooth" data, with
preimages in a set `S` of "smooth" points: `∀ f ∈ D, ∃ x ∈ S, L x = f`. Let `N : X → Y`, `e ∈ Y`,
`R > 0`, `0 ≤ q < 1` with
* `0 ∈ S`, and `-(e + N x) ∈ D` for `x ∈ S` with `‖x‖ ≤ R` (smooth points give smooth data);
* `C ‖e + N x‖ ≤ R` for `‖x‖ ≤ R` (the ball is mapped into itself);
* `C ‖N x - N y‖ ≤ q ‖x - y‖` for `‖x‖, ‖y‖ ≤ R` (contraction).
Then some `x` with `‖x‖ ≤ R` solves `e + L x + N x = 0`.

Use: the fixed-point step of the conditional existence theorem, where no right inverse
`Q = 𝔏⁻¹` on all of `Y` is required: `X = X_𝒮 × 𝔙`, `L = 𝔏`, `C = C₄`
(the a priori estimate), `e = T₁(φ)`, `N = -τ₀ Q_φ`, `S` = smooth triples, `D` = smooth 4-forms. So only
the smooth solvability hypothesis is needed, not surjectivity onto the Hölder space `Y`.

Proof plan. Choose (with `Classical.choose`) `x₀ = 0` and `x (k+1) ∈ S` with
`L (x (k+1)) = -(e + N (x k))`, by induction, keeping `‖x k‖ ≤ R` (estimate + second bullet).
Then `‖x (k+2) - x (k+1)‖ ≤ C ‖L (x (k+2) - x (k+1))‖ = C ‖N (x (k+1)) - N (x k)‖ ≤ q ‖x (k+1) - x k‖`,
so the sequence is Cauchy (`cauchySeq_of_le_geometric`) and converges to some `x` with `‖x‖ ≤ R`
(`isClosed_ball`/`norm_le_of_tendsto`). Pass to the limit in `e + L (x (k+1)) + N (x k) = 0`:
`L` is continuous, and `‖N (x k) - N x‖ → 0` because `C ‖N (x k) - N x‖ ≤ q ‖x k - x‖` when
`C > 0`; when `C = 0` the estimate forces `X = 0`, `x k = 0` for all `k` and the equation at
`k = 0` is the claim. Conclude with `tendsto_nhds_unique`. -/
theorem exists_solution_of_restricted_inverse (L : X →L[ℝ] Y) (S : Set X) (D : Set Y)
    {C R q : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hq0 : 0 ≤ q) (hq : q < 1)
    (hest : ∀ x, ‖x‖ ≤ C * ‖L x‖) (hsolv : ∀ f ∈ D, ∃ x ∈ S, L x = f)
    (e : Y) (N : X → Y) (h0 : (0 : X) ∈ S)
    (hND : ∀ x ∈ S, ‖x‖ ≤ R → -(e + N x) ∈ D)
    (hmap : ∀ x, ‖x‖ ≤ R → C * ‖e + N x‖ ≤ R)
    (hlip : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → C * ‖N x - N y‖ ≤ q * ‖x - y‖) :
    ∃ x : X, ‖x‖ ≤ R ∧ e + L x + N x = 0 := by
  let P : X → Prop := fun x => x ∈ S ∧ ‖x‖ ≤ R
  have hstep : ∀ x : {x // P x}, ∃ x' : {x // P x}, L x' = -(e + N x) := by
    intro ⟨x, hxS, hxR⟩
    obtain ⟨x', hx'S, hx'⟩ := hsolv _ (hND x hxS hxR)
    refine ⟨⟨x', hx'S, ?_⟩, hx'⟩
    calc ‖x'‖ ≤ C * ‖L x'‖ := hest x'
      _ = C * ‖e + N x‖ := by rw [hx', norm_neg]
      _ ≤ R := hmap x hxR
  choose g hg using hstep
  let u : ℕ → {x // P x} := fun n => g^[n] ⟨0, h0, hR.le.trans' (by simp)⟩
  have hu : ∀ n, u (n + 1) = g (u n) := fun n => Function.iterate_succ_apply' g n _
  have hLu : ∀ n, L (u (n + 1)) = -(e + N (u n)) := fun n => by rw [hu]; exact hg _
  have hR' : ∀ n, ‖(u n : X)‖ ≤ R := fun n => (u n).2.2
  have hcontr : ∀ n, ‖(u (n + 2) : X) - u (n + 1)‖ ≤ q * ‖(u (n + 1) : X) - u n‖ := by
    intro n
    have h1 : L ((u (n + 2) : X) - u (n + 1)) = -(N (u (n + 1)) - N (u n)) := by
      rw [map_sub, hLu (n + 1), hLu n]; abel
    calc ‖(u (n + 2) : X) - u (n + 1)‖ ≤ C * ‖L ((u (n + 2) : X) - u (n + 1))‖ := hest _
      _ = C * ‖N (u (n + 1)) - N (u n)‖ := by rw [h1, norm_neg]
      _ ≤ q * ‖(u (n + 1) : X) - u n‖ := hlip _ _ (hR' _) (hR' _)
  have hgeo : ∀ n, dist ((u n : {x // P x}) : X) (u (n + 1)) ≤ ‖(u 1 : X) - u 0‖ * q ^ n := by
    intro n
    induction n with
    | zero => simp [dist_eq_norm, norm_sub_rev]
    | succ n ih =>
      rw [dist_eq_norm, norm_sub_rev] at ih ⊢
      calc _ ≤ q * ‖(u (n + 1) : X) - u n‖ := hcontr n
        _ ≤ q * (‖(u 1 : X) - u 0‖ * q ^ n) := by gcongr
        _ = _ := by ring
  have hcau : CauchySeq (fun n => (u n : X)) :=
    cauchySeq_of_le_geometric q ‖(u 1 : X) - u 0‖ hq hgeo
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  have hxR : ‖x‖ ≤ R := le_of_tendsto hx.norm (Eventually.of_forall hR')
  refine ⟨x, hxR, ?_⟩
  have hLx : Tendsto (fun n => L (u (n + 1))) atTop (𝓝 (L x)) :=
    (L.continuous.tendsto x).comp (hx.comp (tendsto_add_atTop_nat 1))
  have hNu : Tendsto (fun n => N (u n)) atTop (𝓝 (-e - L x)) := by
    have : Tendsto (fun n => -e - L (u (n + 1))) atTop (𝓝 (-e - L x)) := tendsto_const_nhds.sub hLx
    refine this.congr (fun n => ?_)
    rw [hLu]; abel
  rcases hC.eq_or_lt with hC0 | hCpos
  · have hsub : ∀ z : X, z = 0 := fun z => by
      have := hest z; rw [← hC0] at this; simpa using this
    have : x = 0 := hsub x
    subst this
    have := hLu 0
    have h0' : (u 1 : X) = 0 := hsub _
    have h00 : (u 0 : X) = 0 := hsub _
    rw [h0', map_zero] at this
    simp only [h00] at this
    simp only [map_zero, add_zero]
    have := congrArg Neg.neg this
    simpa using this.symm
  · have hd : Tendsto (fun n => ‖N (u n) - N x‖) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => q / C * ‖(u n : X) - x‖) atTop (𝓝 0) := by
        simpa using (hx.sub_const x |>.norm).const_mul (q / C)
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h2
      have := hlip (u n) x (hR' n) hxR
      rw [div_mul_eq_mul_div, le_div_iff₀ hCpos]
      linarith
    have : Tendsto (fun n => N (u n)) atTop (𝓝 (N x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]; exact hd
    have := tendsto_nhds_unique hNu this
    rw [← this]; abel

end Iteration

end Solv
end Existence
end EinsteinSmallDiameter
