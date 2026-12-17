import EinsteinSmallDiameter.Existence.CoreY
import EinsteinSmallDiameter.Existence.GaugeOperators
import EinsteinSmallDiameter.Construction.CoreModel
import EinsteinSmallDiameter.Existence.CorePhiNAlgebra

/-!
# The model form `φ_N = dx¹²³ + ∑ dxⁱ ∧ Wᵢ` on `ℝ³ × Y` and its positivity

The definitions
`dxN`, `WN`, `phiN` are defined here (`CoreLiouville.lean` imports this file).

Main result: `phiN_positive`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
open Construction ContinuousAlternatingMap

local notation "𝓘₇" => 𝓘(ℝ, E7)

section CoreForm

variable (Y : CoreY)

/-- `dxⁱ` on `ℝ³ × Y`. -/
noncomputable def dxN (i : Fin 3) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1 :=
  TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (fun p : E3 × Y.ah.Y => p.1 i))

/-- The pull-back of the hyperkähler form `Wᵢ` to `ℝ³ × Y`. -/
noncomputable def WN (i : Fin 3) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2 :=
  TauCeti.mpullback 𝓘₇ 𝓘(ℝ, E4) Prod.snd (Y.ah.W i).val

/-- `φ_N = dx¹²³ + ∑ᵢ dxⁱ ∧ Wᵢ` (signs see `phiN_positive`). -/
noncomputable def phiN : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3 := fun p =>
  (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 0) p)
      (atPoint (dxN Y 1) p)) (atPoint (dxN Y 2) p) : Alt 3) +
    ∑ i, (ContinuousAlternatingMap.wedge (atPoint (dxN Y i) p) (atPoint (WN Y i) p) : Alt 3)

end CoreForm

section Quaternionic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The matrix `⟪J bₐ, b_c⟫` of an endomorphism in an orthonormal basis. -/
noncomputable def matOf (J : V →L[ℝ] V) (b : OrthonormalBasis (Fin 4) ℝ V) : Fin 4 → Fin 4 → ℝ :=
  fun a c => ⟪J (b a), b c⟫_ℝ

/-- Skew endomorphisms with `J₀J₁ = -J₂` anticommute. -/
theorem anticomm_of_quat {J0 J1 J2 : V →L[ℝ] V}
    (hs0 : ∀ u v, ⟪J0 u, v⟫_ℝ = -⟪J0 v, u⟫_ℝ) (hs1 : ∀ u v, ⟪J1 u, v⟫_ℝ = -⟪J1 v, u⟫_ℝ)
    (hs2 : ∀ u v, ⟪J2 u, v⟫_ℝ = -⟪J2 v, u⟫_ℝ) (hq : ∀ v, J0 (J1 v) = -J2 v) (u : V) :
    J1 (J0 u) = -J0 (J1 u) := by
  apply ext_inner_right ℝ
  intro w
  have h1 := hs1 (J0 u) w
  have h2 := hs0 u (J1 w)
  have h3 := hs2 u w
  have h4 : ⟪J0 (J1 w), u⟫_ℝ = -⟪J2 w, u⟫_ℝ := by rw [hq w, inner_neg_left]
  rw [inner_neg_left, hq u, inner_neg_left, neg_neg]
  linarith [real_inner_comm (J1 w) (J0 u)]

/-- **Quaternionic relations.** Skew `J₀, J₁` with `J₁J₀ = -J₀J₁`, whose matrices in an orthonormal
basis have Pfaffian `s = ±1` and are orthogonal for the wedge pairing, square to `-1`. -/
theorem sq_eq_neg_one {J0 J1 : V →L[ℝ] V} (b : OrthonormalBasis (Fin 4) ℝ V)
    (hs0 : ∀ u v, ⟪J0 u, v⟫_ℝ = -⟪J0 v, u⟫_ℝ) (hs1 : ∀ u v, ⟪J1 u, v⟫_ℝ = -⟪J1 v, u⟫_ℝ)
    (hanti : ∀ u, J1 (J0 u) = -J0 (J1 u)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hpA : matOf J0 b 0 1 * matOf J0 b 2 3 - matOf J0 b 0 2 * matOf J0 b 1 3 +
      matOf J0 b 0 3 * matOf J0 b 1 2 = s)
    (hpB : matOf J1 b 0 1 * matOf J1 b 2 3 - matOf J1 b 0 2 * matOf J1 b 1 3 +
      matOf J1 b 0 3 * matOf J1 b 1 2 = s)
    (hAB : matOf J0 b 0 1 * matOf J1 b 2 3 + matOf J0 b 2 3 * matOf J1 b 0 1 -
      matOf J0 b 0 2 * matOf J1 b 1 3 - matOf J0 b 1 3 * matOf J1 b 0 2 +
      matOf J0 b 0 3 * matOf J1 b 1 2 + matOf J0 b 1 2 * matOf J1 b 0 3 = 0) :
    (∀ v, J0 (J0 v) = -v) ∧ ∀ v, J1 (J1 v) = -v := by
  have hsum : ∀ x y : V, ∑ c, ⟪x, b c⟫_ℝ * ⟪y, b c⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    rw [← b.sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun c _ => by rw [real_inner_comm y]
  have hskew : ∀ J : V →L[ℝ] V, (∀ u v, ⟪J u, v⟫_ℝ = -⟪J v, u⟫_ℝ) →
      ∀ a c, matOf J b a c = -matOf J b c a := fun J hJ a c => hJ _ _
  have hN : ∀ a d, ∑ c, (matOf J1 b a c * matOf J0 b d c + matOf J0 b a c * matOf J1 b d c) = 0 := by
    intro a d
    simp only [matOf, Finset.sum_add_distrib, hsum]
    have e1 := hs0 (b d) (J1 (b a))
    have e2 := hs1 (b d) (J0 (b a))
    have e3 : ⟪J1 (J0 (b a)), b d⟫_ℝ = -⟪J0 (J1 (b a)), b d⟫_ℝ := by rw [hanti, inner_neg_left]
    linarith [real_inner_comm (J1 (b a)) (J0 (b d)), real_inner_comm (J0 (b a)) (J1 (b d))]
  obtain ⟨hA, hB⟩ := quat_core (matOf J0 b) (matOf J1 b) s (hskew J0 hs0) (hskew J1 hs1) hN
    hpA hpB hAB hs
  have key : ∀ J : V →L[ℝ] V, (∀ u v, ⟪J u, v⟫_ℝ = -⟪J v, u⟫_ℝ) →
      (∀ a d, ∑ c, matOf J b a c * matOf J b d c = if a = d then 1 else 0) → ∀ v, J (J v) = -v := by
    intro J hJ hM
    have hb : ∀ a, J (J (b a)) = -b a := by
      intro a
      have hz : ∀ d, ⟪J (J (b a)) + b a, b d⟫_ℝ = 0 := by
        intro d
        have h1 := hM a d
        simp only [matOf, hsum] at h1
        have h2 := hJ (J (b a)) (b d)
        have h3 := b.inner_eq_ite a d
        rw [inner_add_left]
        linarith [real_inner_comm (J (b d)) (J (b a))]
      have hx := b.sum_repr' (J (J (b a)) + b a)
      rw [Finset.sum_eq_zero (fun i _ => by rw [real_inner_comm, hz i, zero_smul])] at hx
      exact eq_neg_of_add_eq_zero_left hx.symm
    have hlin : (J.comp J : V →L[ℝ] V) = -ContinuousLinearMap.id ℝ V := by
      apply ContinuousLinearMap.coe_injective
      apply b.toBasis.ext
      intro a
      simp [hb]
    intro v
    have := congrArg (fun L : V →L[ℝ] V => L v) hlin
    simpa using this
  exact ⟨key J0 hs0 hA, key J1 hs1 hB⟩

end Quaternionic

/-- The single chart `e37` of `ℝ³ × ℝ⁴` inverts to `e37.symm`. -/
theorem coreN_e37_chart_symm (z : E7) :
    ((e37.toHomeomorph.isOpenEmbedding : Topology.IsOpenEmbedding (e37 : E3 × E4 → E7)).toOpenPartialHomeomorph _).symm z = e37.symm z := by
  have h := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv (h := (e37.toHomeomorph.isOpenEmbedding : Topology.IsOpenEmbedding (e37 : E3 × E4 → E7))) (x := e37.symm z)
  simpa using h

/-- `d(xⁱ)` at a point of `ℝ³ × Y`, in the `E7` chart: `u ↦ (e37⁻¹u).1 i`. -/
theorem coreN_mfderiv_coord (Y : CoreY) (q : E3 × Y.ah.Y) (i : Fin 3) (u : E7) :
    mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (fun q : E3 × Y.ah.Y => q.1 i) q u = (e37.symm u).1 i := by
  have hc : ContinuousAt (fun q : E3 × Y.ah.Y => q.1 i) q := by fun_prop
  have h : HasMFDerivAt 𝓘₇ 𝓘(ℝ, ℝ) (fun q : E3 × Y.ah.Y => q.1 i) q
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp ((ContinuousLinearMap.fst ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4))) := by
    refine ⟨hc, ?_⟩
    have hw : writtenInExtChartAt 𝓘₇ 𝓘(ℝ, ℝ) q (fun q : E3 × Y.ah.Y => q.1 i) =
        fun z => (e37.symm z).1 i := by
      funext z
      simp only [writtenInExtChartAt, Function.comp]
      have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × Y.ah.Y) (H := E7) q
      rw [hq]
      simp [chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]
      erw [coreN_e37_chart_symm]
      rfl
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ, hw]
    exact ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp ((ContinuousLinearMap.fst ℝ E3 E4).comp
      (e37.symm : E7 →L[ℝ] E3 × E4))).hasFDerivAt
  rw [h.mfderiv]
  rfl

/-- The derivative of `Prod.snd : ℝ³ × Y → Y` in charts: `u ↦ (e37⁻¹u).2`. -/
theorem coreN_mfderiv_snd (Y : CoreY) (q : E3 × Y.ah.Y) (u : E7) :
    mfderiv 𝓘₇ 𝓘(ℝ, E4) (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) q u = (e37.symm u).2 := by
  have hc : ContinuousAt (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) q := by fun_prop
  have h : HasMFDerivAt 𝓘₇ 𝓘(ℝ, E4) (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) q
      ((ContinuousLinearMap.snd ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4)) := by
    refine ⟨hc, ?_⟩
    have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × Y.ah.Y) (H := E7) q
    have hw : ∀ z : E7, writtenInExtChartAt 𝓘₇ 𝓘(ℝ, E4) q (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) z =
        extChartAt 𝓘(ℝ, E4) q.2 ((chartAt E4 q.2).symm (e37.symm z).2) := by
      intro z
      simp only [writtenInExtChartAt, Function.comp]
      rw [hq]
      simp [chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]
      erw [coreN_e37_chart_symm]
      rfl
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
    have hq0 : extChartAt 𝓘₇ q q = e37 (q.1, chartAt E4 q.2 q.2) := by
      rw [hq]
      simp [chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]
    have hg : HasFDerivAt (fun z : E7 => (e37.symm z).2)
        ((ContinuousLinearMap.snd ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4)) (extChartAt 𝓘₇ q q) :=
      ((ContinuousLinearMap.snd ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4)).hasFDerivAt
    have hopen : IsOpen {z : E7 | (e37.symm z).2 ∈ (chartAt E4 q.2).target} :=
      (chartAt E4 q.2).open_target.preimage (by fun_prop)
    have hmem : extChartAt 𝓘₇ q q ∈ {z : E7 | (e37.symm z).2 ∈ (chartAt E4 q.2).target} := by
      simp only [mem_ofPred_eq, hq0, ContinuousLinearEquiv.symm_apply_apply]
      exact (chartAt E4 q.2).map_source (mem_chart_source E4 q.2)
    refine (hg.congr_of_eventuallyEq ?_)
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [hw z]
    simp [extChartAt]
    exact (chartAt E4 q.2).right_inv hz
  rw [h.mfderiv]
  rfl

/-- `dxⁱ_p(u) = (e37⁻¹u).1 i`. -/
theorem dxN_apply (Y : CoreY) (p : E3 × Y.ah.Y) (i : Fin 3) (u : E7) :
    atPoint (dxN Y i) p ![u] = (e37.symm u).1 i := by
  exact (TauCeti.mextDeriv_ofFunction_apply (I := 𝓘₇) (F := ℝ)
    (fun q : E3 × Y.ah.Y => q.1 i) p u).trans (coreN_mfderiv_coord Y p i u)

/-- `(Wᵢ)_p(u, v) = Wᵢ(y)((e37⁻¹u).2, (e37⁻¹v).2)`. -/
theorem WN_apply (Y : CoreY) (p : E3 × Y.ah.Y) (i : Fin 3) (u v : E7) :
    atPoint (WN Y i) p ![u, v] = (Y.ah.W i).val p.2 ![(e37.symm u).2, (e37.symm v).2] := by
  refine (TauCeti.mpullback_apply_pair (I := 𝓘₇) (I' := 𝓘(ℝ, E4))
    (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) (Y.ah.W i).val p u v).trans ?_
  rw [coreN_mfderiv_snd, coreN_mfderiv_snd]

/-- `3 × 3` determinant of the coordinates `a, b, c` of three coordinate vectors. -/
def det3 (a b c : Fin 7) (U V T : Fin 7 → ℝ) : ℝ :=
  U a * (V b * T c - V c * T b) - U b * (V a * T c - V c * T a) + U c * (V a * T b - V b * T a)

/-- The model form `dx¹²³ + dx¹∧(f⁰¹ − f²³) + dx²∧(f⁰² + f¹³) + dx³∧(f⁰³ − f¹²)` in coordinates
(`0,1,2` = `x¹,x²,x³`, `3,…,6` = `f⁰,…,f³`). -/
def phiNCoord (U V T : Fin 7 → ℝ) : ℝ :=
  det3 0 1 2 U V T + det3 0 3 4 U V T - det3 0 5 6 U V T + det3 1 3 5 U V T + det3 1 4 6 U V T +
    det3 2 3 6 U V T - det3 2 4 5 U V T

/-- The signed permutation taking `φ₀` to the model form: `π = (0,1,3,5,4,6,2)`. -/
def permN : Fin 7 → Fin 7 := ![0, 1, 3, 5, 4, 6, 2]
/-- The signs: `(1,1,1,1,-1,-1,-1)`. -/
def signN : Fin 7 → ℝ := ![1, 1, 1, 1, -1, -1, -1]

/-- A 3-form which, in some linear coordinates `c`, is the model form `phiNCoord`, is positive. -/
theorem isPositive_of_phiNCoord (c : Fin 7 → E7 →ₗ[ℝ] ℝ) (hc : ∀ u, (∀ j, c j u = 0) → u = 0)
    (w : Alt 3) (hw : ∀ u v t, w ![u, v, t] = phiNCoord (fun j => c j u) (fun j => c j v)
      (fun j => c j t)) : IsPositive w := by
  let ℓ : E7 →ₗ[ℝ] E7 :=
    { toFun := fun u => E7.ofFun (fun j => signN j * c (permN j) u)
      map_add' := fun u v => by ext j; simp [mul_add]
      map_smul' := fun r u => by ext j; simp; ring }
  have hinj : Function.Injective ℓ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply hc
    have h : ∀ j, signN j * c (permN j) u = 0 := fun j => by
      have := congrArg (E7.coord j) hu
      simpa [ℓ] using this
    intro j
    fin_cases j
    · simpa [signN, permN] using h 0
    · simpa [signN, permN] using h 1
    · simpa [signN, permN] using h 6
    · simpa [signN, permN] using h 2
    · simpa [signN, permN] using h 4
    · simpa [signN, permN] using h 3
    · simpa [signN, permN] using h 5
  let Ξ : E7 ≃L[ℝ] E7 := (LinearEquiv.ofInjectiveEndo ℓ hinj).toContinuousLinearEquiv
  refine ⟨Ξ, ?_⟩
  ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv, hw, pullAlt_apply]
  have hΞ : ∀ u, (Ξ : E7 →L[ℝ] E7) u = E7.ofFun (fun j => signN j * c (permN j) u) := fun u => rfl
  have h3 : (fun i => (Ξ : E7 →L[ℝ] E7) (![v 0, v 1, v 2] i)) =
      ![(Ξ : E7 →L[ℝ] E7) (v 0), (Ξ : E7 →L[ℝ] E7) (v 1), (Ξ : E7 →L[ℝ] E7) (v 2)] := by
    funext i; fin_cases i <;> rfl
  rw [h3]
  simp only [stdPhi, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply, elemForm_apply3, hΞ, E7.coord_ofFun]
  simp only [phiNCoord, det3, signN, permN]
  simp
  ring


section Glue

/-- The adapted frame: from `I₀² = I₁² = -1`, `I₁I₀ = -I₀I₁`, `I₂ = -I₀I₁` and skewness. -/
theorem frame_table {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {J0 J1 J2 : V →L[ℝ] V}
    (hs0 : ∀ u v, ⟪J0 u, v⟫_ℝ = -⟪J0 v, u⟫_ℝ) (hs1 : ∀ u v, ⟪J1 u, v⟫_ℝ = -⟪J1 v, u⟫_ℝ)
    (hs2 : ∀ u v, ⟪J2 u, v⟫_ℝ = -⟪J2 v, u⟫_ℝ) (hq : ∀ v, J0 (J1 v) = -J2 v)
    (h0 : ∀ v, J0 (J0 v) = -v) (h1 : ∀ v, J1 (J1 v) = -v) (ha : ∀ v, J1 (J0 v) = -J0 (J1 v))
    (f0 : V) (hf0 : ‖f0‖ = 1) :
    Orthonormal ℝ ![f0, J0 f0, J1 f0, J2 f0] := by
  have e1 : ∀ w, J2 w = -J0 (J1 w) := fun w => by rw [hq]; simp
  have h2 : ∀ v, J2 (J2 v) = -v := by
    intro v
    rw [e1 (J2 v), e1 v]
    simp only [map_neg, ha, h1, h0, neg_neg]
  have hz : ∀ (J : V →L[ℝ] V), (∀ u v, ⟪J u, v⟫_ℝ = -⟪J v, u⟫_ℝ) → ⟪J f0, f0⟫_ℝ = 0 :=
    fun J hJ => by have := hJ f0 f0; linarith
  have hn : ⟪f0, f0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf0]; norm_num
  have hJJ : ∀ (J : V →L[ℝ] V), (∀ u v, ⟪J u, v⟫_ℝ = -⟪J v, u⟫_ℝ) → (∀ v, J (J v) = -v) →
      ⟪J f0, J f0⟫_ℝ = 1 := fun J hJ hJ2 => by
    rw [hJ f0 (J f0), hJ2, inner_neg_left, hn]; ring
  have z0 := hz J0 hs0; have z1 := hz J1 hs1; have z2 := hz J2 hs2
  have n0 := hJJ J0 hs0 h0; have n1 := hJJ J1 hs1 h1; have n2 := hJJ J2 hs2 h2
  have m01 : ⟪J0 f0, J1 f0⟫_ℝ = 0 := by
    have a1 := hs1 (J0 f0) f0
    have a2 : ⟪J1 (J0 f0), f0⟫_ℝ = ⟪J2 f0, f0⟫_ℝ := by rw [ha, hq, neg_neg]
    linarith [real_inner_comm (J1 f0) (J0 f0)]
  have m02 : ⟪J0 f0, J2 f0⟫_ℝ = 0 := by
    have a1 := hs2 (J0 f0) f0
    have a2 : J2 (J0 f0) = -J1 f0 := by rw [e1, ha]; simp only [map_neg, h0, neg_neg]
    have a3 : ⟪J2 (J0 f0), f0⟫_ℝ = -⟪J1 f0, f0⟫_ℝ := by rw [a2, inner_neg_left]
    linarith [real_inner_comm (J2 f0) (J0 f0)]
  have m12 : ⟪J1 f0, J2 f0⟫_ℝ = 0 := by
    have a1 := hs2 (J1 f0) f0
    have a2 : J2 (J1 f0) = J0 f0 := by rw [e1, h1]; simp only [map_neg, neg_neg]
    have a3 : ⟪J2 (J1 f0), f0⟫_ℝ = ⟪J0 f0, f0⟫_ℝ := by rw [a2]
    linarith [real_inner_comm (J2 f0) (J1 f0)]
  have z0' : ⟪f0, J0 f0⟫_ℝ = 0 := by rw [real_inner_comm]; exact z0
  have z1' : ⟪f0, J1 f0⟫_ℝ = 0 := by rw [real_inner_comm]; exact z1
  have z2' : ⟪f0, J2 f0⟫_ℝ = 0 := by rw [real_inner_comm]; exact z2
  have m10 : ⟪J1 f0, J0 f0⟫_ℝ = 0 := by rw [real_inner_comm]; exact m01
  have m20 : ⟪J2 f0, J0 f0⟫_ℝ = 0 := by rw [real_inner_comm]; exact m02
  have m21 : ⟪J2 f0, J1 f0⟫_ℝ = 0 := by rw [real_inner_comm]; exact m12
  have nrm : ∀ w : V, ⟪w, w⟫_ℝ = 1 → ‖w‖ = 1 := fun w hw => by
    rw [real_inner_self_eq_norm_sq] at hw
    have := norm_nonneg w
    nlinarith
  have q0 := nrm _ n0; have q1 := nrm _ n1; have q2 := nrm _ n2
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hn, z0, z1, z2, n0, n1, n2, m01, m02, m12, z0', z1', z2', m10, m20, m21]; done)
    | (simp [hn, z0, z1, z2, n0, n1, n2, m01, m02, m12, z0', z1', z2', m10, m20, m21]; done)
    | (simp [hf0, q0, q1, q2, z0, z1, z2, m01, m02, m12, z0', z1', z2', m10, m20, m21]; done)


/-- Expansion of `⟪Jᵢu, z⟫` in the adapted orthonormal basis `F = (f₀, J₀f₀, J₁f₀, J₂f₀)`:
`W₀ = f⁰¹ − f²³`, `W₁ = f⁰² + f¹³`, `W₂ = f⁰³ − f¹²`. -/
theorem inner_J_expand {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {J0 J1 J2 : V →L[ℝ] V} (hq : ∀ v, J0 (J1 v) = -J2 v)
    (h0 : ∀ v, J0 (J0 v) = -v) (h1 : ∀ v, J1 (J1 v) = -v) (ha : ∀ v, J1 (J0 v) = -J0 (J1 v))
    (f0 : V) (F : OrthonormalBasis (Fin 4) ℝ V) (hF : ⇑F = ![f0, J0 f0, J1 f0, J2 f0]) (u z : V) :
    ⟪J0 u, z⟫_ℝ = ⟪F 0, u⟫_ℝ * ⟪F 1, z⟫_ℝ - ⟪F 1, u⟫_ℝ * ⟪F 0, z⟫_ℝ -
        ⟪F 2, u⟫_ℝ * ⟪F 3, z⟫_ℝ + ⟪F 3, u⟫_ℝ * ⟪F 2, z⟫_ℝ ∧
    ⟪J1 u, z⟫_ℝ = ⟪F 0, u⟫_ℝ * ⟪F 2, z⟫_ℝ + ⟪F 1, u⟫_ℝ * ⟪F 3, z⟫_ℝ -
        ⟪F 2, u⟫_ℝ * ⟪F 0, z⟫_ℝ - ⟪F 3, u⟫_ℝ * ⟪F 1, z⟫_ℝ ∧
    ⟪J2 u, z⟫_ℝ = ⟪F 0, u⟫_ℝ * ⟪F 3, z⟫_ℝ - ⟪F 1, u⟫_ℝ * ⟪F 2, z⟫_ℝ +
        ⟪F 2, u⟫_ℝ * ⟪F 1, z⟫_ℝ - ⟪F 3, u⟫_ℝ * ⟪F 0, z⟫_ℝ := by
  have e1 : ∀ w, J2 w = -J0 (J1 w) := fun w => by rw [hq]; simp
  have hu := F.sum_repr' u
  have F0 : F 0 = f0 := by rw [hF]; rfl
  have F1 : F 1 = J0 f0 := by rw [hF]; rfl
  have F2 : F 2 = J1 f0 := by rw [hF]; rfl
  have F3 : F 3 = J2 f0 := by rw [hF]; rfl
  have t01 : J0 (J0 f0) = -f0 := h0 f0
  have t02 : J0 (J1 f0) = -J2 f0 := hq f0
  have t03 : J0 (J2 f0) = J1 f0 := by rw [e1 f0, map_neg, h0, neg_neg]
  have t11 : J1 (J0 f0) = J2 f0 := by rw [ha, hq, neg_neg]
  have t12 : J1 (J1 f0) = -f0 := h1 f0
  have t13 : J1 (J2 f0) = -J0 f0 := by rw [e1 f0, map_neg, ha, h1, map_neg, neg_neg]
  have t21 : J2 (J0 f0) = -J1 f0 := by rw [e1, ha, map_neg, h0, neg_neg]
  have t22 : J2 (J1 f0) = J0 f0 := by rw [e1, h1, map_neg, neg_neg]
  have t23 : J2 (J2 f0) = -f0 := by
    rw [e1 (J2 f0), e1 f0]; simp only [map_neg, ha, h1, h0, neg_neg]
  refine ⟨?_, ?_, ?_⟩ <;>
  · conv_lhs => rw [← hu]
    simp only [Fin.sum_univ_four, map_add, map_smul, inner_add_left, inner_smul_left, F0, F1, F2, F3,
      t01, t02, t03, t11, t12, t13, t21, t22, t23, inner_neg_left, RCLike.conj_to_real]
    ring

/-- The `(2,2)` wedge sum on four vectors, in terms of the six components. -/
theorem wedge22_sum {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (α β : V [⋀^Fin 2]→L[ℝ] ℝ) (b : Fin 4 → V) :
    ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) •
        (α ![b (σ 0), b (σ 1)] * β ![b (σ 2), b (σ 3)]) =
      4 * (α ![b 0, b 1] * β ![b 2, b 3] + α ![b 2, b 3] * β ![b 0, b 1] -
        α ![b 0, b 2] * β ![b 1, b 3] - α ![b 1, b 3] * β ![b 0, b 2] +
        α ![b 0, b 3] * β ![b 1, b 2] + α ![b 1, b 2] * β ![b 0, b 3]) := by
  rw [sum_perm4 (fun i j k l => α ![b i, b j] * β ![b k, b l])]
  have d : ∀ (γ : V [⋀^Fin 2]→L[ℝ] ℝ) (x : V), γ ![x, x] = 0 := fun γ x => by
    have := alt2_swap γ x x; linarith
  have a10 := alt2_swap α (b 0) (b 1); have a20 := alt2_swap α (b 0) (b 2)
  have a30 := alt2_swap α (b 0) (b 3); have a21 := alt2_swap α (b 1) (b 2)
  have a31 := alt2_swap α (b 1) (b 3); have a32 := alt2_swap α (b 2) (b 3)
  have b10 := alt2_swap β (b 0) (b 1); have b20 := alt2_swap β (b 0) (b 2)
  have b30 := alt2_swap β (b 0) (b 3); have b21 := alt2_swap β (b 1) (b 2)
  have b31 := alt2_swap β (b 1) (b 3); have b32 := alt2_swap β (b 2) (b 3)
  simp only [a10, a20, a30, a21, a31, a32, b10, b20, b30, b21, b31, b32]
  ring

/-- **`φ_N` is positive at every point**. Convention: `φ_N = +dx¹²³ + ∑ dxⁱ ∧ Wᵢ`, positive because of the
handedness clause `I₀I₁ = −I₂` of `AtiyahHitchinData` (for the other handedness it is the split form).
Proof: `quat_core` makes the `Iᵢ` anticommuting complex structures (`sq_eq_neg_one`), the frame
`(f₀, I₀f₀, I₁f₀, I₂f₀)` is orthonormal (`frame_table`), in it `W₀ = f⁰¹ − f²³`, `W₁ = f⁰² + f¹³`,
`W₂ = f⁰³ − f¹²` (`inner_J_expand`), and `isPositive_of_phiNCoord` gives the explicit frame. -/
theorem phiN_positive (Y : CoreY) (p : E3 × Y.ah.Y) : IsPositive (phiN Y p) := by
  classical
  set y := p.2 with hy
  let J : Fin 3 → (TangentSpace 𝓘(ℝ, E4) y →L[ℝ] TangentSpace 𝓘(ℝ, E4) y) := fun i => Y.ah.I i y
  have hW : ∀ i (u v : TangentSpace 𝓘(ℝ, E4) y), (Y.ah.W i).val y ![u, v] = ⟪J i u, v⟫_ℝ :=
    fun i u v => Y.ah.W_eq_inner i y u v
  have hs : ∀ i (u v : TangentSpace 𝓘(ℝ, E4) y), ⟪J i u, v⟫_ℝ = -⟪J i v, u⟫_ℝ := by
    intro i u v; rw [← hW, ← hW]; exact alt2_swap _ v u
  have hq : ∀ v, J 0 (J 1 v) = -J 2 v := fun v => by
    have := congrArg (fun L => L v) (Y.ah.I_quat y); simpa [J] using this
  have ha := anticomm_of_quat (hs 0) (hs 1) (hs 2) hq
  have h4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E4) y) = 4 := by
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4; simp
  let b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) y) :=
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E4) y)).reindex (finCongr h4)
  set s := TauCeti.riemannianVolumeForm Y.ah.orientation y b with hsdef
  have hs1 : s = 1 ∨ s = -1 := by
    have := TauCeti.abs_riemannianVolumeForm_apply_orthonormal Y.ah.orientation y b
    exact abs_eq zero_le_one |>.1 this
  -- the wedge relations at `b`
  have hwed : ∀ i j, (Y.ah.W i).val y ![b 0, b 1] * (Y.ah.W j).val y ![b 2, b 3] +
      (Y.ah.W i).val y ![b 2, b 3] * (Y.ah.W j).val y ![b 0, b 1] -
      (Y.ah.W i).val y ![b 0, b 2] * (Y.ah.W j).val y ![b 1, b 3] -
      (Y.ah.W i).val y ![b 1, b 3] * (Y.ah.W j).val y ![b 0, b 2] +
      (Y.ah.W i).val y ![b 0, b 3] * (Y.ah.W j).val y ![b 1, b 2] +
      (Y.ah.W i).val y ![b 1, b 2] * (Y.ah.W j).val y ![b 0, b 3] =
        (if i = j then (2 : ℝ) else 0) * s := by
    intro i j
    have e := TauCeti.SmoothForm.wedge_apply (Y.ah.W i) (Y.ah.W j) y (fun k : Fin (2 + 2) => b k)
    rw [Y.ah.W_wedge i j y] at e
    have c1 : ∀ σ : Equiv.Perm (Fin (2 + 2)),
        (fun k : Fin 2 => b (σ (Fin.castAdd 2 k))) = ![b (σ 0), b (σ 1)] := by
      intro σ; funext k; fin_cases k <;> rfl
    have c2 : ∀ σ : Equiv.Perm (Fin (2 + 2)),
        (fun k : Fin 2 => b (σ (Fin.natAdd 2 k))) = ![b (σ 2), b (σ 3)] := by
      intro σ; funext k; fin_cases k <;> rfl
    simp only [c1, c2, Units.smul_def] at e
    rw [wedge22_sum ((Y.ah.W i).val y) ((Y.ah.W j).val y) (fun k => b k)] at e
    have hsv : TauCeti.riemannianVolumeForm Y.ah.orientation y (fun k => b k) = s := rfl
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Nat.factorial, hsv] at e
    norm_num at e
    split_ifs at e ⊢ <;> linarith
  have hm : ∀ i x z, matOf (J i) b x z = (Y.ah.W i).val y ![b x, b z] :=
    fun i x z => (hW i _ _).symm
  have w00 := hwed 0 0; have w11 := hwed 1 1; have w01 := hwed 0 1
  simp only [if_true, show ((0 : Fin 3) = 1) = False by decide, if_false] at w00 w11 w01
  obtain ⟨h0, h1⟩ := sq_eq_neg_one b (hs 0) (hs 1) ha hs1
    (by simp only [hm]; linarith) (by simp only [hm]; linarith) (by simp only [hm]; linarith)
  have hb0 : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hon := frame_table (hs 0) (hs 1) (hs 2) hq h0 h1 ha (b 0) hb0
  let F : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) y) :=
    (basisOfOrthonormalOfCardEqFinrank hon (by simp [h4])).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hon)
  have hF : ⇑F = ![b 0, J 0 (b 0), J 1 (b 0), J 2 (b 0)] := by
    simp only [F, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have E0 : ∀ u z, ⟪J 0 u, z⟫_ℝ = _ := fun u z => (inner_J_expand hq h0 h1 ha (b 0) F hF u z).1
  have E1 : ∀ u z, ⟪J 1 u, z⟫_ℝ = _ := fun u z => (inner_J_expand hq h0 h1 ha (b 0) F hF u z).2.1
  have E2 : ∀ u z, ⟪J 2 u, z⟫_ℝ = _ := fun u z => (inner_J_expand hq h0 h1 ha (b 0) F hF u z).2.2
  let cx : Fin 3 → E7 →ₗ[ℝ] ℝ := fun k =>
    ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).toLinearMap ∘ₗ LinearMap.fst ℝ E3 E4) ∘ₗ
      (e37.symm : E7 →L[ℝ] E3 × E4).toLinearMap
  let sndV : E7 →ₗ[ℝ] TangentSpace 𝓘(ℝ, E4) y :=
    (LinearMap.snd ℝ E3 E4) ∘ₗ (e37.symm : E7 →L[ℝ] E3 × E4).toLinearMap
  let cf : Fin 4 → E7 →ₗ[ℝ] ℝ := fun a => (innerₛₗ ℝ (F a)) ∘ₗ sndV
  let c : Fin 7 → E7 →ₗ[ℝ] ℝ := ![cx 0, cx 1, cx 2, cf 0, cf 1, cf 2, cf 3]
  have hcx : ∀ k u, cx k u = (e37.symm u).1 k := fun k u => rfl
  have hcf : ∀ a u, cf a u = ⟪F a, ((e37.symm u).2 : TangentSpace 𝓘(ℝ, E4) y)⟫_ℝ :=
    fun a u => rfl
  refine isPositive_of_phiNCoord c ?_ (phiN Y p) ?_
  · intro u hu
    have hx : (e37.symm u).1 = 0 := by
      ext k
      fin_cases k
      · exact hu 0
      · exact hu 1
      · exact hu 2
    have hz : ((e37.symm u).2 : TangentSpace 𝓘(ℝ, E4) y) = 0 := by
      have hr := F.sum_repr' ((e37.symm u).2 : TangentSpace 𝓘(ℝ, E4) y)
      have h' : ∀ a, ⟪F a, ((e37.symm u).2 : TangentSpace 𝓘(ℝ, E4) y)⟫_ℝ = 0 := by
        intro a
        fin_cases a
        · exact hu 3
        · exact hu 4
        · exact hu 5
        · exact hu 6
      rw [Finset.sum_eq_zero (fun a _ => by rw [h' a, zero_smul])] at hr
      exact hr.symm
    have h2 : e37.symm u = 0 := Prod.ext hx hz
    simpa using h2
  · intro u v t
    have hdx : ∀ i (w : E7), atPoint (dxN Y i) p ![w] = cx i w :=
      fun i w => dxN_apply Y p i w
    have hW0 : ∀ w z : E7, atPoint (WN Y 0) p ![w, z] =
        cf 0 w * cf 1 z - cf 1 w * cf 0 z - cf 2 w * cf 3 z + cf 3 w * cf 2 z :=
      fun w z => (WN_apply Y p 0 w z).trans ((hW 0 _ _).trans (E0 _ _))
    have hW1 : ∀ w z : E7, atPoint (WN Y 1) p ![w, z] =
        cf 0 w * cf 2 z + cf 1 w * cf 3 z - cf 2 w * cf 0 z - cf 3 w * cf 1 z :=
      fun w z => (WN_apply Y p 1 w z).trans ((hW 1 _ _).trans (E1 _ _))
    have hW2 : ∀ w z : E7, atPoint (WN Y 2) p ![w, z] =
        cf 0 w * cf 3 z - cf 1 w * cf 2 z + cf 2 w * cf 1 z - cf 3 w * cf 0 z :=
      fun w z => (WN_apply Y p 2 w z).trans ((hW 2 _ _).trans (E2 _ _))
    simp only [phiN, Fin.sum_univ_three, ContinuousAlternatingMap.add_apply]
    rw [wedge111_apply, wedge12_apply, wedge12_apply, wedge12_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hdx, hW0, hW1, hW2]
    simp only [phiNCoord, det3, c]
    simp only [Matrix.cons_val]
    ring

end Glue
end Existence
end EinsteinSmallDiameter
