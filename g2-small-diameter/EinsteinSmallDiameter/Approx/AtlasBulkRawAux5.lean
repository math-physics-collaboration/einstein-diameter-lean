import EinsteinSmallDiameter.Approx.AtlasBulkRawAux3
import EinsteinSmallDiameter.Approx.AtlasEndRawAux17

/-!
# Bulk raw chart, auxiliary 5: the lemma from the `φ_add` reading hypothesis

`abr_bulk_raw_tail`: the statement of the lemma `AtlasFamilyLeavesBulk.bulk_raw_tail`, with the single extra hypothesis
`AbrCoverHyp hI` (the `φ_add` reading bounds `AbrAddRead` for the globally smooth chart `abrPhi2`, supplied by the cover
clause). All thresholds (`δ` of the metric perturbation, `err ≤ min 1 (δ/(|Cp|+1))`, `g_s ≤ r_c`) depend only on
`hI`, `C`, `Cp`, never on `Sf`, `c₀`, `A₀`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.AtlasPartsAux Assembly Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- **The `φ_add` hypothesis of the raw lemma** (supplied by the cover clause): a threshold `N₂` before the family, and
for every family with `N₂ ≤ Sf.N₀`, a `c₀`-threshold `cB` and for each `c₀ ≤ cB` a constant `A₀` such that
the `φ_add` reading of the globally smooth chart `abrPhi2 … (q 7)` at scale `ρ = q 7` satisfies `AbrAddRead`
(on `B(0, 2c₀)`) for all members, valid pieces and parameters. -/
def AbrCoverHyp (hI : FamilyScales Is) : Prop :=
  ∃ N₂ : ℕ, ∀ Sf : SolFamily Is, N₂ ≤ Sf.N₀ → ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A₀ : ℝ, 0 < A₀ ∧
    ∀ k (B : BulkPiece (Is (k + Sf.N₀))), BulkPieceOK (Is (k + Sf.N₀)) c₀ B →
      ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        AbrAddRead (Is (k + Sf.N₀)) c₀ A₀ (q 7)
          (abrPhi2 (Is (k + Sf.N₀)) c₀ (bulkCentre (Is (k + Sf.N₀)) B q) (q 7))

/-- `ε → 0` along the family, independently of the shift. -/
theorem abr_eps_tendsto (hI : FamilyScales Is) :
    Filter.Tendsto (fun N : ℕ => Scales.ε (Is N).P) Filter.atTop (nhds 0) := by
  obtain ⟨N₁, h⟩ := famV_rel hI
  have ht := famV_tendsto hI 0
  have h1 := (ht.pow 2).const_mul (5 / (2 * Real.pi))
  rw [zero_pow two_ne_zero, mul_zero] at h1
  exact h1.congr fun k => ((h (k + 0)).2.2.2.1).symm

/-- **The raw tail lemma, from the `φ_add` reading hypothesis.** -/
theorem abr_bulk_raw_tail (hI : FamilyScales Is) (hcov : AbrCoverHyp hI) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
    ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A, 0 < A ∧ ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
      BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q) raw := by
  obtain ⟨δ, hδ0, hg0⟩ := ShellBoundsDiamAux.exists_formInner_add_two_sided
  have hg : ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ → IsPositive (w + η) ∧ ∀ v : E7,
      (1 / 2) * formInner w v v ≤ formInner (w + η) v v :=
    fun w η hw hη => ⟨(hg0 w η hw hη).1, fun v => ((hg0 w η hw hη).2 v).1⟩
  obtain ⟨N₂, hN₂⟩ := hcov
  obtain ⟨Ng, hNg⟩ := ShellBoundsAux.sba_gs_le_rc hI
  have htend := endRaw_xlog_tendsto C (abr_eps_tendsto hI)
  set thr : ℝ := min 1 (δ / (|Cp| + 1)) with hthr
  have hthr0 : 0 < thr := lt_min one_pos (by positivity)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.1 ((Metric.tendsto_nhds.1 htend) thr hthr0)
  refine ⟨max (max N₂ N₃) ⌈Ng⌉₊, fun Sf hC hK hT hN => ?_⟩
  have hN2 : N₂ ≤ Sf.N₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  obtain ⟨cB, hcB, hcB'⟩ := hN₂ Sf hN2
  refine ⟨min cB (1 / 8), lt_min hcB (by norm_num), fun c₀ hc₀ => ?_⟩
  have hc0 : 0 < c₀ := hc₀.1
  obtain ⟨A₀, hA₀, hA⟩ := hcB' c₀ ⟨hc0, hc₀.2.trans (min_le_left _ _)⟩
  set M : ℝ := 2 * ((2 * (2 * c₀))⁻¹ ^ 3 * ((2 * c₀)⁻¹ ^ 3 *
    |Kt (max ((2 * (2 * c₀)) ^ 3 * A₀) (A₀ / (2 * (2 * c₀)) ^ 2))|)) with hMdef
  have hM0 : 0 ≤ M := by positivity
  refine ⟨2 * A₀ + M, by positivity, fun k B hB q hq => ?_⟩
  have hkN : N₃ ≤ k + Sf.N₀ :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans hN)).trans (Nat.le_add_left _ _)
  have hNg' : Ng ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil Ng
    have h2 : (⌈Ng⌉₊ : ℝ) ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans hN).trans (Nat.le_add_left _ _)
    linarith
  have herr0 := hN₃ (k + Sf.N₀) hkN
  rw [Real.dist_eq, sub_zero] at herr0
  have herrE : (Sf.S k).err = C * Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) := by
    rw [Sf.err_eq k, hC]
  rw [← herrE] at herr0
  have herr1 : |(Sf.S k).err| ≤ 1 := herr0.le.trans (min_le_left _ _)
  have herr2 : |(Sf.S k).err| ≤ δ / (|Cp| + 1) := herr0.le.trans (min_le_right _ _)
  have hδ : Cp * (Sf.S k).err ≤ δ := by
    calc Cp * (Sf.S k).err ≤ |Cp * (Sf.S k).err| := le_abs_self _
      _ = |Cp| * |(Sf.S k).err| := abs_mul _ _
      _ ≤ |Cp| * (δ / (|Cp| + 1)) := by gcongr
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg Cp]
  exact ⟨_, abr_rawChart hI Sf k (hT k) hg hδ herr1 (hNg (k + Sf.N₀) hNg') hA₀ hc0 (hc₀.2.trans (min_le_right _ _))
    (by linarith) (by linarith) B hB hq (hA k B hB q hq)⟩

end Approx
end EinsteinSmallDiameter
