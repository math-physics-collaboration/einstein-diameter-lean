import EinsteinSmallDiameter.AHClassical.ToDataDefs
import EinsteinSmallDiameter.AHClassical.ModelLeaves
import EinsteinSmallDiameter.AHClassical.TransferE12Aux1

/-!
# Lemma E8 `pullW_eq` from E7

The frame `fT z` is a basis of `ℂ²` (four `gT z`-orthonormal vectors, D3). The two bilinear forms
`(v, w) ↦ W_i(d param v, d param w)` and `W̃_i(v, w)` agree on pairs of frame vectors (E7), hence everywhere.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferEcAux4

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel TransferE12Aux1 TransferEaAux4

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem gT_zero_right (z v : C2) : gT z v 0 = 0 := by
  have := gT_smul_right z 0 v v
  simpa using this

theorem frame_li {z : C2} (hz : Real.pi < sqNorm z) : LinearIndependent ℝ (fun c ↦ fT c z) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg d
  have h := congrArg (gT z (fT d z)) hg
  rw [gT_zero_right] at h
  simp only [Fin.sum_univ_four, gT_add_right, gT_smul_right, ModelLeaves.frame_orthonormal hz] at h
  fin_cases d <;> simp at h ⊢ <;> linarith

theorem frame_span {z : C2} (hz : Real.pi < sqNorm z) (v : C2) :
    ∃ x : Fin 4 → ℝ, v = x 0 • fT 0 z + x 1 • fT 1 z + x 2 • fT 2 z + x 3 • fT 3 z := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ C2 := by
    simp [C2, Module.finrank_prod, Complex.finrank_real_complex]
  let b := basisOfLinearIndependentOfCardEqFinrank (frame_li hz) hcard
  refine ⟨fun c ↦ b.repr v c, ?_⟩
  have h := b.sum_repr v
  rw [Fin.sum_univ_four] at h
  simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank] at h
  exact h.symm

theorem pullW_eq_of (Q : AtiyahHitchinClassical)
    (hE7 : ∀ {z : C2}, Real.pi < sqNorm z → ∀ (i : Fin 3) (a b : Fin 4),
      (Wcl Q i).val (Q.param z) ![frameY Q z a, frameY Q z b] = WT i z (fT a z) (fT b z))
    {z : C2} (hz : Real.pi < sqNorm z) (i : Fin 3) : pullW (Wcl Q i) Q.param z = WTmat i z := by
  set D : C2 →L[ℝ] TangentSpace 𝓘₄ (Q.param z) := mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z with hD
  set β : TangentSpace 𝓘₄ (Q.param z) [⋀^Fin 2]→L[ℝ] ℝ := (Wcl Q i).val (Q.param z) with hβ
  have hb : ∀ c d : Fin 4, β ![D (fT c z), D (fT d z)] = WT i z (fT c z) (fT d z) :=
    fun c d ↦ hE7 hz i c d
  have hadd : ∀ a b : C2, D (a + b) = D a + D b := fun a b ↦ D.map_add a b
  have hsm : ∀ (r : ℝ) (a : C2), D (r • a) = r • D a := fun r a ↦ D.map_smul r a
  have key : ∀ v w : C2, β ![D v, D w] = WT i z v w := by
    intro v w
    obtain ⟨x, rfl⟩ := frame_span hz v
    obtain ⟨y, rfl⟩ := frame_span hz w
    simp only [hadd, hsm, alt_add_left, alt_add_right, alt_smul_left, alt_smul_right, WT_add_left,
      WT_add_right, WT_smul_left, WT_smul_right, hb]
  funext a b
  exact key (basis a) (basis b)

end EinsteinSmallDiameter.AHClassical.TransferEcAux4
