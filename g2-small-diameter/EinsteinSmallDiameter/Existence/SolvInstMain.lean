import EinsteinSmallDiameter.Existence.SolvInstCore
import EinsteinSmallDiameter.Existence.SolvInstSteps
import EinsteinSmallDiameter.Existence.PackageFields
import EinsteinSmallDiameter.Existence.SolvInstOpsParts
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit
import EinsteinSmallDiameter.Existence.SolvInstMainAux

/-!
# Top: `SolvSmooth` for large index, in the form consumed by `existence_main`

* `DiracInj D` — (I2): `𝔻⁽¹⁾` injective on smooth admissible pairs.
* (I3) is the pointwise torsion bound `|T₁| ≤ c|τ₀|` for a universal `c`.
* Lemmas: `eventually_injOnSmooth` ((I1) from the a priori estimate on the L2 spaces),
  `eventually_diracInj` ((I2) from the uniform estimate for the gauge pairs `(V,u)`),
  `eventually_torsion_small` (the torsion assumption),
  `exists_solvInstData` (the construction on Sobolev spaces; decomposed in
  `SolvInstSteps.lean`).
* Proved: `eventually_solvSmooth` — exactly the hypothesis `hS` of `existence_main`.
-/

open scoped Manifold ContDiff NNReal Topology
open Filter

/- The spaces of `SolvInstSpaces.lean` are submodules of products of Bessel-potential spaces;
synthesising their instances needs more than the default type-class budget. -/
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Lemma. (I1) for large index.** Proof plan: for large
`i` take `S` from `exists_spaces` (`0 < c₀` from `H.G`, `hκ` from `H.kernel`), `P` from `exists_P`,
`μ` from `exists_mu`, `B, 𝔻` from `exists_noether`, `C_e` from `hcor_of_ED`, `C_g` from
`hEg_of_Eg`; eventually `C_g ε_N ≤ 1/2` and `2C_e(C_μ+C_k)C_gε_N ≤ 1/2` (`ε_N → 0`); then
`apriori_abstract` gives `‖x‖ + ‖v‖ ≤ C(‖Px - μv‖ + ‖π_K(Px - μv)‖)`. Given smooth `η, V, u` in the
slice, admissible, with `Pη = μ(V,u)`: `memX`, `memV` give `x, v`; `toForm4 (Px - μv) = Pη - μ(V,u)
= 0` (`D.μ = muGen D.φ` by `rfl`), `inj4` gives `Px - μv = 0`, hence `x = v = 0` and
`η = toForm 0 = 0`, `V = toVF 0 = 0`, `u = toFn 0 = 0`. -/
theorem eventually_injOnSmooth (H : L2Hyps D α δ) : ∀ᶠ i in atTop, InjOnSmooth (D i) := by
  exact aux_eventually_injOnSmooth H

/-- **Lemma. (I2) for large index.** Proof plan: as above, `v ∈ 𝔙` from `memV`;
`toForm1 (B (μ v)) = noetherForm … (muGen …) (dY (μ v))` with `dY (μ v) = 0` (`dμ = 0`), which is
`diracS D 1 V u = 0`; with `‖B(μv) - 𝔻v‖ ≤ ε_N‖v‖` and `‖v‖ ≤ C_g‖𝔻v‖`, `C_gε_N < 1`:
`eq_zero_of_small_dirac`-type absorption gives `v = 0`. -/
theorem eventually_diracInj (H : L2Hyps D α δ) : ∀ᶠ i in atTop, DiracInj (D i) := by
  exact aux_eventually_diracInj H

/-- **Lemma. The pointwise torsion bound.** For every `c > 0`, eventually
`|T₁(φ)|_{g_φ} ≤ c|τ₀|` everywhere (the torsion assumption: `|T₁| ≤ ε₂|τ₀|`, `ε₂ → 0`; read the pointwise
bound off the weighted `C^{1,α}_0` norm with `weightedSupNorm_le_weightedNorm`). -/
theorem eventually_torsion_small (H : L2Hyps D α δ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in atTop, ∀ x, formNorm ((D i).φ x) ((D i).T₁ x) ≤ c * |(D i).τ₀| := by
  obtain ⟨e, he0, -, hT⟩ := H.torsion.ε₂
  set K4 : ℝ := (max H.G.C₀ 0) ^ (((4 : ℕ) : ℝ) / 2) with hK4
  have hK4n : 0 ≤ K4 := Real.rpow_nonneg (le_max_right _ _) _
  have h : Tendsto (fun i => K4 * max (e i) 0) atTop (𝓝 0) := by
    simpa using (he0.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul K4
  filter_upwards [h.eventually (gt_mem_nhds hc)] with i hi x
  have hτ : 0 ≤ |(D i).τ₀| := abs_nonneg _
  have hE : (H.G.atlas i).weightedNorm 1 0 0 (D i).T₁ ≤ ENNReal.ofReal (max (e i) 0 * |(D i).τ₀|) :=
    (hT i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ))
  have hEfin : (H.G.atlas i).weightedNorm 1 0 0 (D i).T₁ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hEr : ((H.G.atlas i).weightedNorm 1 0 0 (D i).T₁).toReal ≤ max (e i) 0 * |(D i).τ₀| :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (le_max_right _ _) hτ) hE
  have h1 := ps2_formNorm_le_wn (H.G.atlas i) H.G.c₀_pos (D i).T₁ 0 hEfin x
  have hw0 : (D i).w 0 x = 1 := by simp [G2Datum.w]
  rw [hw0, mul_one] at h1
  refine h1.trans ?_
  calc K4 * ((H.G.atlas i).weightedNorm 1 0 0 (D i).T₁).toReal ≤ K4 * (max (e i) 0 * |(D i).τ₀|) :=
        mul_le_mul_of_nonneg_left hEr hK4n
    _ = (K4 * max (e i) 0) * |(D i).τ₀| := by ring
    _ ≤ c * |(D i).τ₀| := mul_le_mul_of_nonneg_right hi.le hτ

-- `isClosed_YS` is proved in `SolvInstSpaces.lean`.

/-- **Proved. Completeness of the slices and of `𝒱`** (kernels of continuous linear maps:
`ContinuousLinearMap.isClosed_ker`, `IsClosed.completeSpace_coe`). -/
theorem completeSpace_spaces {D : G2Datum} (O : SolvOps D) :
    CompleteSpace (XS O) ∧ CompleteSpace (XTS O) ∧ CompleteSpace (VS O) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

set_option maxHeartbeats 800000 in
/-- **The fixed-index construction (assembly of the step lemmas of `SolvInstSteps.lean`).** There
is a universal `c > 0` such that every datum with (I2) and `|T₁| ≤ c|τ₀|` carries the Hilbert data. -/
theorem exists_solvInstData : ∃ c > 0, ∀ D : G2Datum, DiracInj D →
    (∀ x, formNorm (D.φ x) (D.T₁ x) ≤ c * |D.τ₀|) → Nonempty (SolvInstData D) := by
  obtain ⟨c, hc, hbr⟩ := exists_beta_R'
  refine ⟨c, hc, fun D h2 h3 => ?_⟩
  obtain ⟨O⟩ := exists_solvOps' D
  obtain ⟨β, R, Gc, iG, sG, K, C, hβμ, hβA, hβ, hR, hK, hest, hinj⟩ := hbr D O h2 h3
  obtain ⟨E, Hs, GAc, nE, sE, cE, nHs, iHs, cHs, nGA, sGA, ι, A, KA, CA, i, j, hι, hKA, hestA,
    hmax, hcomm, hi, hj, hjd, hreg⟩ := exists_step3' O β R hβA hβ hR hinj
  obtain ⟨Φ, KT, hKT, hconj⟩ := exists_transfer' O R
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := links_conc O
  exact ⟨{
    X := XH O
    XT := XTH O
    V := VH O
    Y := YH O
    E := E
    Hs := Hs
    G := Gc
    GA := GAc
    P := Pc O
    R := R
    μ := muc O
    K := K
    hK := hK
    C := C
    hest := fun t ht z => hest t ht z
    β := β
    hβμ := hβμ
    hβA := hβA
    ι := ι
    hι := hι
    A := A
    KA := KA
    hKA := hKA
    CA := CA
    hestA := hestA
    hmax := hmax
    i := i
    j := j
    hcomm := hcomm
    hi := hi
    hj := hj
    hjd := hjd
    hreg := hreg
    PT := PTc O
    Φ := Φ
    KT := KT
    hKT := hKT
    hconj := fun z => hconj z
    repX := repX O
    repV := repV O
    repY := repY O
    rep_eq := l1
    repY_inj := l2
    repY_zero := l3
    memY := l4
    smooth_sol := fun x v f hf _ => smooth_sol_conc' O x v f hf
    repX_zero := l5
    repV_zero := l6 }⟩

/-- **Proved. Smooth solvability for large index**, the hypothesis `hS` of `existence_main`. -/
theorem eventually_solvSmooth (H : L2Hyps D α δ) :
    ∀ᶠ i in atTop, SolvSmooth (D i) (GaugeCondT (D i).φ) (AdmPair (D i)) := by
  obtain ⟨c, hc, hdata⟩ := exists_solvInstData
  filter_upwards [eventually_injOnSmooth H, eventually_diracInj H,
    eventually_torsion_small H hc] with i h1 h2 h3
  exact (hdata (D i) h2 h3).some.solvSmooth h1

/-- **Proved. The top theorem of L2 without any solvability hypothesis.** -/
theorem existence_main_solv (H : L2Hyps D α δ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧
      ∀ᶠ i in atTop, ∃ η, IsNearlyParallelCorrection (D i) (e i) η :=
  existence_main H (eventually_solvSmooth H)

end Existence
end EinsteinSmallDiameter
