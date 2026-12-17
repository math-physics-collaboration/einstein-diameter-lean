import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB5

/-!
# Helpers for `CoreHodgeN.lean`, second group, part 6

`starφ_starφ` (`∗∗ = id` in dimension 7) and the pointwise algebra for the lemmas `slice_starN_top`,
`slice_starN_pair`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreHodgeNAuxB
open Construction CoreProduct CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- `∗_{φ_N}∗_{φ_N} = id` pointwise (dimension 7: `(-1)^{k l} = 1` for `k + l = 7`). -/
theorem starφ_starφ (p : E3 × Y.ah.Y) {k l : ℕ} (h1 : k + l = Module.finrank ℝ E7)
    (h2 : l + k = Module.finrank ℝ E7) (β : Alt k) :
    starφ (phiN Y p) h2 (starφ (phiN Y p) h1 β) = β := by
  rw [starφ_phiN, starφ_phiN, pullAlt_symm_pullAlt, G2.o7.formHodgeStar_formHodgeStar h1 h2]
  have hk : k + l = 7 := h1.trans G2.finrank_E7.out
  have : (-1 : ℝ) ^ (k * l) = 1 := by
    rcases Nat.even_or_odd k with hk' | hk'
    · exact (hk'.mul_right l).neg_one_pow
    · have : Even l := by
        rcases Nat.even_or_odd l with h | h
        · exact h
        · exfalso; obtain ⟨a, ha⟩ := hk'; obtain ⟨b, hb⟩ := h; omega
      exact (this.mul_left k).neg_one_pow
  rw [this, one_smul]
  exact pullAlt_pullAlt_symm _ _

/-- Lemma `slice_starN_bot`, with `starN` unfolded (`starN Y hkl θ = fun p => starφ (phiN Y p) hkl (atPoint θ p)`). -/
theorem bot_form {q l : ℕ} (hkl : q + 1 + 1 + 1 + l = Module.finrank ℝ E7)
    (hY : q + l = 4) (θ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (q + 1 + 1 + 1)) (x : E3) :
    sliceY Y (fun p => starφ (phiN Y p) hkl (atPoint θ p)) x =
      TauCeti.RoughForm.hodgeStar Y.ah.orientation hY
        (sliceY Y (contractX Y 2 (contractX Y 1 (contractX Y 0 θ))) x) := by
  funext y
  ext u
  rw [hodgeStar_Y_eval]
  have e1 : sliceY Y (fun p => starφ (phiN Y p) hkl (atPoint θ p)) x y u =
      starφ (phiN Y (x, y)) hkl (atPoint θ (x, y)) (fun i => incYL (u i)) := rfl
  rw [e1, bot_pt Y (x, y) hkl hY]
  rfl

/-- Lemma `slice_starN_top`, with `starN` unfolded. -/
theorem top_form {q l : ℕ} (hkl : q + (l + 1 + 1 + 1) = Module.finrank ℝ E7)
    (hY : q + l = 4) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ q) (x : E3) :
    sliceY Y (contractX Y 2 (contractX Y 1 (contractX Y 0
      (fun p => starφ (phiN Y p) hkl (atPoint ζ p))))) x =
      ((-1 : ℝ) ^ q) • TauCeti.RoughForm.hodgeStar Y.ah.orientation hY (sliceY Y ζ x) := by
  have h7 : q + (l + 1 + 1 + 1) = 7 := hkl.trans G2.finrank_E7.out
  have hkl' : l + 1 + 1 + 1 + q = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]; omega
  have hY' : l + q = 4 := by omega
  have hb := bot_form Y hkl' hY' (fun p => starφ (phiN Y p) hkl (atPoint ζ p)) x
  have hss : (fun p => starφ (phiN Y p) hkl'
      (atPoint (fun p => starφ (phiN Y p) hkl (atPoint ζ p) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ _) p)) = ζ := by
    funext p
    exact starφ_starφ Y p hkl hkl' _
  rw [hss] at hb
  set S := sliceY Y (contractX Y 2 (contractX Y 1 (contractX Y 0
      (fun p => starφ (phiN Y p) hkl (atPoint ζ p))))) x with hS
  have h2 := congrArg (TauCeti.RoughForm.hodgeStar Y.ah.orientation hY) hb
  rw [TauCeti.RoughForm.hodgeStar_hodgeStar Y.ah.orientation hY' hY S] at h2
  rw [h2, smul_smul, ← pow_add]
  have hev : Even (q + l * q) := by
    have : Even (q + l) := ⟨2, by omega⟩
    simp [Nat.even_add, Nat.even_mul] at this ⊢
    tauto
  rw [hev.neg_one_pow, one_smul]

end CoreHodgeNAuxB
end Existence
end EinsteinSmallDiameter
