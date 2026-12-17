import EinsteinSmallDiameter.Existence.BlowupCoreSplit5

/-!
# The lemma on passing to the limit, core case: assembly from the proved lemmas

`core_passing_C1'` is assembled from `core_readings_limit'`, `core_limit_props'`, `core_limit_holder'`,
`core_limit_equation'` (`BlowupCoreSplit2–4.lean`); `core_passing` (= `lem_passing_core`) from
`core_passing_C1'`, `core_kernel_smooth'`, `core_kernel_rescale'` (`BlowupCoreSplit5.lean`).
This file sits downstream of all of them.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **`core_passing_C1` from the lemmas** (`core_readings_limit'`, `core_limit_props'`,
`core_limit_holder'`, `core_limit_equation'`). -/
theorem core_passing_C1' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (F : ContraForms H i x) :
    ∃ (κl : ℝ) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 3) (C : ℝ),
      S.t ≤ κl ∧ κl ≤ 1 ∧ TauCeti.IsSmoothForm 𝓘₇ 1 ζ ∧ LocC1Holder α ζ ∧
      IsKernelDT0 (phiNκ H.Yc κl) ζ ∧
      (∀ p, formNorm (phiNκ H.Yc κl p) (ζ p) ≤ C * (κl * max (H.Yc.ah.r p.2) 1) ^ δ) ∧
      ∃ p, ζ p ≠ 0 := by
  obtain ⟨φs, κl, yl, ζ, hφs, hκt, hκ1, hζ, hconv⟩ := core_readings_limit' H hi S F
  obtain ⟨C, hdec, hne⟩ := core_limit_props' H hi S F hφs hκt hζ hconv
  exact ⟨κl, ζ, C, hκt, hκ1, hζ, core_limit_holder' H hi S F hφs hζ hconv,
    core_limit_equation' H hi S F hφs hκt hζ hconv, hdec, hne⟩

/-- **Lemma on passing to the limit, core case** (`= lem_passing_core`). -/
theorem core_passing (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (F : ContraForms H i x) :
    ∃ (ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 3) (C : ℝ),
      TauCeti.IsSmoothForm 𝓘₇ ∞ ζ ∧ IsKernelDT0 (phiN H.Yc) ζ ∧
      (∀ p, formNorm (phiN H.Yc p) (ζ p) ≤ C * (1 + H.Yc.ah.r p.2) ^ δ) ∧ ∃ p, ζ p ≠ 0 := by
  obtain ⟨κl, ζ, C, hκt, hκ1, h1, hH, hker, hdec, hne⟩ := core_passing_C1' H hi S F
  have hκ : 0 < κl := S.ht.1.trans_le hκt
  exact core_kernel_rescale' H.Yc hκ hκ1 H.hδ0 ζ
    (core_kernel_smooth' H.Yc hκ H.hα H.hα1 ζ h1 hH hker) hker hdec hne

end Existence
end EinsteinSmallDiameter
