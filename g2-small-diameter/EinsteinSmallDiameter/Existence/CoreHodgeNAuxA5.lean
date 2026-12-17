import EinsteinSmallDiameter.Existence.CoreHodgeNAuxA4

/-!
# Helpers of `CoreHodgeN.lean` (first group), part 5: `∂ᵢ` commutes with `d`, all degrees

Stated with `xDeriv` (so that no definition of `CoreHodgeN.lean` is needed): `chna_xDeriv_cartan` is Cartan's formula,
`chna_xDeriv_mextDeriv_any` is `∂ᵢ(dζ) = d(∂ᵢζ)` for smooth forms of every degree (including `0`).
-/

open scoped ContDiff Manifold Topology
open Set

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreHodgeNAuxA5

open Construction CoreProduct CoreHodgeNAuxA4

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable (Y : CoreY)

/-- `∂ᵢζ` as a rough form (definitionally `CoreHodgeN.xD`). -/
noncomputable def chna_xD {k : ℕ} (i : Fin 3) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) :
    TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k :=
  fun q => xDeriv Y i ζ q

theorem chna_xDeriv_cartan {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) :
    chna_xD Y i ζ =
      contractX Y i (TauCeti.mextDeriv ζ) + TauCeti.mextDeriv (contractX Y i ζ) := by
  funext q
  have h := contractX_mextDeriv Y hζ i q
  show xDeriv Y i ζ q = atPoint (contractX Y i (TauCeti.mextDeriv ζ)) q +
    atPoint (TauCeti.mextDeriv (contractX Y i ζ)) q
  rw [h]; abel

theorem chna_dd_zero {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) :
    TauCeti.mextDeriv (TauCeti.mextDeriv ζ) = 0 :=
  TauCeti.SmoothForm.mextDeriv_mextDeriv (⟨ζ, hζ.mem_smoothBundleForms⟩ : TauCeti.SmoothForm 𝓘₇ _ ℝ k)

theorem chna_contractX_zero {k : ℕ} (i : Fin 3) :
    contractX Y i (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)) = 0 := by
  funext q
  ext v
  rfl

theorem chna_xDeriv_mextDeriv_any (k : ℕ) {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) :
    chna_xD Y i (TauCeti.mextDeriv ζ) = TauCeti.mextDeriv (chna_xD Y i ζ) := by
  have hd : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv ζ) := TauCeti.isSmoothForm_mextDeriv hζ (by simp)
  have h1 := chna_xDeriv_cartan Y hd i
  rw [chna_dd_zero Y hζ, chna_contractX_zero, zero_add] at h1
  rw [h1]
  cases k with
  | zero =>
    have e : chna_xD Y i ζ = contractX Y i (TauCeti.mextDeriv ζ) := by
      funext q; exact (chna_contractX_mextDeriv_zero Y hζ i q).symm
    rw [e]
  | succ k =>
    have h2 := chna_xDeriv_cartan Y hζ i
    have hc : TauCeti.IsSmoothForm 𝓘₇ ∞ (contractX Y i ζ) := chna_contractX_smooth Y hζ i
    have hcd : TauCeti.IsSmoothForm 𝓘₇ ∞ (contractX Y i (TauCeti.mextDeriv ζ)) :=
      chna_contractX_smooth Y hd i
    have hc1 : TauCeti.IsSmoothForm 𝓘₇ 1 (contractX Y i (TauCeti.mextDeriv ζ)) := hcd.of_le (by simp)
    have hc2 : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.mextDeriv (contractX Y i ζ)) :=
      TauCeti.isSmoothForm_mextDeriv (n := 1) (p := ∞) hc (by simp)
    rw [h2, hc1.mextDeriv_add hc2, chna_dd_zero Y hc, add_zero]

end CoreHodgeNAuxA5
end Existence
end EinsteinSmallDiameter
