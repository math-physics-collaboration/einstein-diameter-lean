import EinsteinSmallDiameter.Existence.SolvInstStepsSplitReg
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegW
import EinsteinSmallDiameter.Existence.SolvInstSteps
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux1
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux2
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux5
import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux2
import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux6
import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux12

/-!
# Linear split, part Dt: the ellipticity lemma for `𝔻^(t)` in Sobolev form and the splitting map `β`

Output: `exists_beta` — for `|T₁| ≤ c|τ₀|` (universal `c`) and (I2), a bounded `β : 𝒴 → 𝒱` with
`BetaChar`, `β ∘ μ = id`, and injectivity of `v ↦ (𝔻⁽¹⁾v)` on `𝒱` (the last conclusion is what
makes `ker β = 𝒴_B`, needed by `exists_step3'`).

Also: helper continuous linear maps `XH.valL`, `XTH.valL`, `VH.valL`, `YH.valL` and the generic
constructor `exists_mkY` of maps into `𝒴` (of which `exists_Pc`, `exists_PTc`, `exists_muc` of
`SolvInstSteps.lean` are instances).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-! ### Helper maps -/

/-- The underlying `H¹` form, as a continuous linear map on the slice `𝔤*η = 0`. -/
noncomputable def XH.valL : XH O →L[ℝ] HF D.toSevenManifold 3 1 := (XS O).subtypeL

/-- The underlying `H¹` form, as a continuous linear map on the Route A slice. -/
noncomputable def XTH.valL : XTH O →L[ℝ] HF D.toSevenManifold 3 1 := (XTS O).subtypeL

/-- The underlying pair, as a continuous linear map on `𝒱`. -/
noncomputable def VH.valL : VH O →L[ℝ] HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 :=
  (VS O).subtypeL

/-- `XH.valL` is `XH.val`. -/
theorem XH.valL_apply (x : XH O) : XH.valL O x = XH.val O x := rfl
/-- `XTH.valL` is `XTH.val`. -/
theorem XTH.valL_apply (x : XTH O) : XTH.valL O x = XTH.val O x := rfl
/-- `VH.valL` is `VH.val`. -/
theorem VH.valL_apply (v : VH O) : VH.valL O v = VH.val O v := rfl

/-- **Maps into `𝒴`.** Two continuous linear maps `F : Z → L²(Λ⁴)`, `G : Z → L²(Λ⁵)`
with `d F = G` weakly (`d4 ∘ F = incl ∘ G`) define a continuous linear map `Z → 𝒴`. Proof:
`ContinuousLinearMap.codRestrict` of `(WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm ∘L F.prod G`
to `YS O` (membership is the hypothesis), read as a map into the synonym `YH O` (same instances,
`inferInstanceAs`). `exists_Pc`, `exists_PTc`, `exists_muc` are the cases `(P, dP)`, `(P, dP)`,
`(μ, 0)` (with `d4_P`, `d4_mu`). -/
theorem exists_mkY {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : Z →L[ℝ] HF D.toSevenManifold 4 0) (G : Z →L[ℝ] HF D.toSevenManifold 5 0)
    (h : ∀ z, O.d4 (F z) = incl5 (G z)) :
    ∃ Y : Z →L[ℝ] YH O, ∀ z, (YH.val O (Y z)).fst = F z ∧ (YH.val O (Y z)).snd = G z := by
  exact exists_mkY_aux O F G h

/-! ### The ellipticity lemma for `𝔻^(t)` -/

/-- `s ↦ 𝔻⁽ˢ⁾` is affine, hence continuous: `O.dirac s = (1 - s) • O.dirac 0 +
s • O.dirac 1` (both sides continuous, equal on smooth pairs by `dirac_sm` and the definition of
`diracS`; density `smV_dense`, `smFun_dense`). -/
theorem continuous_dirac : Continuous O.dirac := by
  exact GrpC.continuous_dirac_aux O

/-- The second component of `(𝔻⁽ˢ⁾, d*)` is `d*V♭`: `(O.dirac s v).2 = O.dstar v.1`
(`dirac_sm`, `dstar_sm`, density). -/
theorem dirac_snd (s : ℝ) (v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) :
    (O.dirac s v).2 = O.dstar v.1 := by
  exact GrpC.dirac_snd_aux O s v

/-- **`B_φ(μ) = τ₀𝔻⁽¹⁾` on `H¹`** (the Dirac lemma, (iv), in the form fixed by the
definition of `diracS`): `O.B (O.mu v, 0) = (O.dirac 1 v).1`. Proof: on smooth pairs `B_sm` with
`f = μ(V,u)` (`mextDeriv_muGen`, `smH_zero`) and `dirac_sm` at `s = 1`
(`diracS D 1 V u = noetherForm … (muGen …) 0`: `(1 - 1) • _ + 1 • _`); density. -/
theorem B_mu_dirac1 (v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) :
    O.B (O.mu v, 0) = (O.dirac 1 v).1 := by
  exact GrpC.B_mu_dirac1_aux O v

/-- **Each `Q_s = (𝔻⁽ˢ⁾, d*) : H¹ → L²` is Fredholm** for small torsion. Proof plan:
closed range and finite kernel from the Gårding inequality
(`exists_c_diracGard`, `SolvInstStepsSplitRegW.lean`; NOT `exists_c_diracReg`, vacuous at `k = 0`)
and Rellich (`SquareChartPartition.isCompactOperator_inclusion`), by
`ContinuousLinearMap.isClosed_range_of_compact_estimate`,
`ContinuousLinearMap.finiteDimensional_ker_of_compact_estimate`; finite cokernel: transport to the
Hilbert space `L²_φ(Λ¹) ×₂ L²_φ(Λ⁰)` (`toL2`), the annihilator of the range consists of weak
solutions of the formal adjoint `Q_s^†` (`l2_transpose`); they are `H¹` by `exists_c_diracAdjReg` (`h = 0`), a first-order square
elliptic system (same symbol up to transpose), hence they are `H¹` (regularity) and form a finite-
dimensional space (Gårding + Rellich for `Q_s^†`). -/
theorem isFredholm_dirac : ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D), SmallT D c →
    ∀ s ∈ Icc (0 : ℝ) 1, (O.dirac s).IsFredholm :=
  DiracFred.isFredholm_dirac_aux

/-- **`index Q₁ ≥ 0`**. Proof plan:
`Solv.index_nonneg_of_path_of_symmetric` for `Q s = e ∘ diag(1, -4) ∘ O.dirac s`, `e = toL2 1 × toL2 0`
into `WithLp 2 (L2F D 1 × L2F D 0)` (index unchanged by isomorphisms: `IsFredholm.comp`,
`IsFredholm.index_comp`); `Q 0 = S + K`, `S` the formally symmetric part (after the
rescaling the coefficient matrices of `(𝔻, d*)` are antisymmetric, so `S - S^†` has order 0), `K`
of order 0 hence compact `H¹ → L²` (Rellich); `S` maximal by `l2_transpose` and `diracReg_zero`-type
regularity of `S`; closed range and finite kernel of `S` as in `isFredholm_dirac`; continuity from
`continuous_dirac`; Fredholmness along the path from `isFredholm_dirac`. -/
theorem index_nonneg_dirac1 : ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D), SmallT D c →
    0 ≤ (O.dirac 1).index :=
  DiracIdx.index_nonneg_dirac1_of_sym DiracSym.symStmt

/-- **Integration on `L²` functions.** A continuous functional `m` on `H⁰`
functions with `m ≠ 0` and `m (d*V♭) = 0` for all `V ∈ H¹(TM)`. Proof: `m h = ⟪toL2 D 0 h, [1]⟫`
(the `L²_φ` product with the constant function `1`, `inner_smL`); `m [1] = 1` (`normVol` is a
probability measure); `∫ d*V♭ dμ = 0` on smooth `V` (Stokes:
`TauCeti.integralTopForm_mextDeriv_eq_zero`, `codiff1 = -⋆d⋆`), then density and `dstar_sm`. -/
theorem exists_int0 : ∃ m : HF D.toSevenManifold 0 0 →L[ℝ] ℝ, m ≠ 0 ∧
    ∀ V : HVF D.toSevenManifold 1, m (O.dstar V) = 0 := by
  exact GrpC.exists_int0_aux O

/-- **The kernel of `Q₁` on mean-zero pairs is trivial** ((I2) through
regularity). Proof plan: `O.dirac 1 v = 0` gives regularity of every order (`exists_c_diracReg`,
induction on `k`), so `v` is the class of a smooth pair (`smoothV_of_regV`, `smooth_of_regF`);
`dirac_sm` and `smH_injective` give `diracS D 1 V u = 0` and `d*V♭ = 0`, `intU_sm` gives `∫u = 0`;
`DiracInj` gives `V = 0`, `u = 0`. -/
theorem dirac1_ker : ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D), DiracInj D → SmallT D c →
    ∀ v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1, O.dirac 1 v = 0 →
      O.intU v.2 = 0 → v = 0 := by
  obtain ⟨c, hc, h⟩ := exists_c_diracReg
  exact ⟨c, hc, fun D O hI hS v hv hint =>
    GrpC.dirac1_ker_aux O hI (h D O hS 1 ⟨zero_le_one, le_rfl⟩) v hv hint⟩

/-- **Assembly of the ellipticity lemma for `𝔻^(t)`.** For every `ϑ ∈ L²(Λ¹)` there is exactly one pair
`v ∈ H¹` with `∫u = 0` and `(𝔻⁽¹⁾, d*)v = (ϑ, 0)`. Proof: `Solv.existsUnique_of_index_nonneg` with
`Q = O.dirac 1` transported to the Hilbert space `WithLp 2 (HF D 1 0 × HF D 0 0)`
(`WithLp.prodContinuousLinearEquiv`; Fredholmness and index are invariant), `ℓ = O.intU ∘ snd`,
`m = (exists_int0).m ∘ snd` (`m ∘ Q = 0` by `dirac_snd`), `hinj` from `dirac1_ker`,
`isFredholm_dirac`, `index_nonneg_dirac1`; `c` = the minimum of the three constants
(`SmallT.mono`). -/
theorem dirac1_unique : ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D), DiracInj D → SmallT D c →
    ∀ ϑ : HF D.toSevenManifold 1 0, ∃! v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1,
      O.intU v.2 = 0 ∧ O.dirac 1 v = (ϑ, 0) := by
  obtain ⟨c1, hc1, h1⟩ := isFredholm_dirac
  obtain ⟨c2, hc2, h2⟩ := index_nonneg_dirac1
  obtain ⟨c3, hc3, h3⟩ := dirac1_ker
  refine ⟨min (min c1 c2) c3, lt_min (lt_min hc1 hc2) hc3, fun D O hI hS ϑ => ?_⟩
  have e1 : SmallT D c1 := hS.mono ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : SmallT D c2 := hS.mono ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : SmallT D c3 := hS.mono (min_le_right _ _)
  exact GrpC.dirac1_unique_aux O (h1 D O e1 1 ⟨zero_le_one, le_rfl⟩) (h2 D O e2)
    (fun v hv hint => h3 D O hI e3 v hv hint) ϑ

/-- **Assembly of `β`.** `β y` = the unique `v ∈ 𝒱` with
`𝔻⁽¹⁾v = B(y)` (`dirac1_unique` with `ϑ = O.B (y.fst, y.snd)`; `v ∈ VS` since `d*V♭ = 0`, `∫u = 0`).
Linear by uniqueness, bounded by the closed graph theorem (`LinearMap.continuous_of_isClosed_graph`:
all maps involved are continuous). `β ∘ μ = id` by `B_mu_dirac1` and uniqueness; injectivity of
`(𝔻⁽¹⁾·).1` on `𝒱` by uniqueness at `ϑ = 0` (`dirac_snd`). -/
theorem exists_beta : ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D), DiracInj D → SmallT D c →
    ∃ β : YH O →L[ℝ] VH O, BetaChar O β ∧ (∀ v, β (muc O v) = v) ∧
      ∀ v : VH O, (O.dirac 1 (VH.val O v)).1 = 0 → v = 0 := by
  obtain ⟨c, hc, h⟩ := dirac1_unique
  exact ⟨c, hc, fun D O hI hS => GrpC.exists_beta_aux O (h D O hI hS)⟩

end Existence
end EinsteinSmallDiameter
