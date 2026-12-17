import EinsteinSmallDiameter.AHClassical.TransferEcAux1
import EinsteinSmallDiameter.AHClassical.TransferEcAux2
import EinsteinSmallDiameter.AHClassical.ModelLeaves
import EinsteinSmallDiameter.AHClassical.TransferE6Aux1

/-!
# Lemma E7 `W_frame`

`(Wcl Q i) y = (dξ_i^♭ + ⋆dξ_i^♭)/2` (`TransferEcAux1.Wcl_val`); the values of `dξ_i^♭` on the frame are
`∑ R M` (E5 and D5), those of `⋆dξ_i^♭` follow from E6 with `s = −1` (E2, E3) and antisymmetry;
`TransferEcAux2.alg` finishes, and D4 identifies `W̃`.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferEcAux3

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem anti {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (w2 : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) :
    w2 ![v, u] = -w2 ![u, v] := by
  have := w2.toAlternatingMap.map_swap (v := ![u, v]) (i := 0) (j := 1) (by decide)
  have e : (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, u] := by
    ext i; fin_cases i <;> simp
  rw [e] at this
  exact this

theorem W_frame_of (Q : AtiyahHitchinClassical)
    (hs : ∀ j, TauCeti.IsSmoothForm 𝓘₄ ∞ (xiFlatR Q j))
    (hE2 : ∀ {z : C2}, Real.pi < sqNorm z → ∀ a b : Fin 4,
      @inner ℝ (TangentSpace 𝓘₄ (Q.param z)) _ (frameY Q z a) (frameY Q z b) = if a = b then 1 else 0)
    (hE3 : ∀ {z : C2}, Real.pi < sqNorm z →
      TauCeti.riemannianVolumeForm (orient Q) (Q.param z) (frameY Q z) = -1)
    (hE5 : ∀ {z : C2}, Real.pi < sqNorm z → ∀ (j : Fin 3) (a b : Fin 4),
      TauCeti.mextDeriv (xiFlatR Q j) (Q.param z) ![frameY Q z a, frameY Q z b] =
        dxiT j z (fT a z) (fT b z))
    {z : C2} (hz : Real.pi < sqNorm z) (i : Fin 3) (a b : Fin 4) :
    (Wcl Q i).val (Q.param z) ![frameY Q z a, frameY Q z b] = WT i z (fT a z) (fT b z) := by
  set β := TauCeti.mextDeriv (xiFlatR Q i) with hβ
  have hF : Orthonormal ℝ (frameY Q z) := by
    rw [orthonormal_iff_ite]
    intro a b
    simpa using hE2 hz a b
  have hst := TransferE6Aux1.hodgeStar_frame' Q (orient Q) (Q.param z) (frameY Q z) hF (-1) (hE3 hz) β
  have hB : ∀ a b, β (Q.param z) ![frameY Q z a, frameY Q z b] =
      ∑ l, Rz z i l * Mstd l (sqNorm z) a b := fun a b ↦ by
    rw [hβ, hE5 hz i a b, ModelLeaves.frame_dxiT hz i a b]
  rw [TransferEcAux1.Wcl_val Q i (hs i) (Q.param z), ModelLeaves.frame_WT hz i a b]
  obtain ⟨h01, h02, h03, h23, h31, h12⟩ := hst
  simp only [hB] at h01 h02 h03 h23 h31 h12
  have key := TransferEcAux2.alg (fun l ↦ Rz z i l) (sqNorm z)
    (fun a b ↦ (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) (orient Q) rfl β) (Q.param z)
      ![frameY Q z a, frameY Q z b])
    (fun a b ↦ anti _ (frameY Q z b) (frameY Q z a)) h01 h02 h03 h23 h31 h12 a b
  rw [← key]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul, ← hβ]
  rw [hB a b]

end EinsteinSmallDiameter.AHClassical.TransferEcAux3
