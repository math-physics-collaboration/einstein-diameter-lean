import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB2

/-!
# Helpers for `CoreHodgeN.lean`, second group, part 3

Linearity of `starφ` and of `contractX`, and Cartan's formula in degree zero `ι_{Xᵢ} df = ∂ᵢ f`.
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

theorem pullAlt_add_b {m : ℕ} (B : E7 →L[ℝ] E7) (a b : Alt m) :
    pullAlt B (a + b) = pullAlt B a + pullAlt B b := by
  ext v; simp [pullAlt]

theorem starφ_add_b (w : Alt 3) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (a b : Alt k) :
    starφ w hkl (a + b) = starφ w hkl a + starφ w hkl b := by
  unfold starφ
  rw [pullAlt_add_b, map_add, pullAlt_add_b]

theorem starφ_smul_b (w : Alt 3) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (c : ℝ) (a : Alt k) :
    starφ w hkl (c • a) = c • starφ w hkl a := by
  unfold starφ
  have : ∀ (B : E7 →L[ℝ] E7) (x : Alt k), pullAlt B (c • x) = c • pullAlt B x := fun B x => by
    ext v; rfl
  have h2 : ∀ (B : E7 →L[ℝ] E7) (x : Alt l), pullAlt B (c • x) = c • pullAlt B x := fun B x => by
    ext v; rfl
  rw [this, map_smul, h2]

theorem starφ_zero_b (w : Alt 3) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) :
    starφ w hkl (0 : Alt k) = 0 := by
  have := starφ_smul_b w hkl 0 (0 : Alt k)
  simpa using this

theorem starφ_neg_b (w : Alt 3) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (a : Alt k) :
    starφ w hkl (-a) = -starφ w hkl a := by
  have h := starφ_add_b w hkl a (-a)
  rw [add_neg_cancel, starφ_zero_b] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem contractX_add_b {k : ℕ} (i : Fin 3) (a b : TauCeti.RoughForm 𝓘(ℝ, E7) (E3 × Y.ah.Y) ℝ (k + 1)) :
    contractX Y i (a + b) = contractX Y i a + contractX Y i b := by
  funext q
  ext v
  rfl

theorem contractX_neg_b {k : ℕ} (i : Fin 3) (a : TauCeti.RoughForm 𝓘(ℝ, E7) (E3 × Y.ah.Y) ℝ (k + 1)) :
    contractX Y i (-a) = -contractX Y i a := by
  funext q
  ext v
  rfl




/-- Cartan's formula in degree zero: `ι_{Xᵢ} df = ∂ᵢ f`. -/
theorem contractX_mextDeriv_zero {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 0}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) (q : E3 × Y.ah.Y) :
    atPoint (contractX Y i (TauCeti.mextDeriv ζ)) q = xDeriv Y i ζ q := by
  set ψ := extChartAt 𝓘₇ q with hψ
  set z0 := ψ q with hz0
  set X := Xv i with hX
  set R := ζ.inChartAt q with hR
  have hz0e : z0 = e37 (q.1, chartAt E4 q.2 q.2) := extChartAt_cp Y q q
  have hRd : DifferentiableAt ℝ R z0 := by
    have := (hζ.contDiffWithinAt_inChartAt_self q).differentiableWithinAt (by simp)
    rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at this
    exact this
  have hflat := TauCeti.lieDerivForm_eq_curryLeft_extDeriv (fun _ : E7 => X) R z0
  have hflat' : fderiv ℝ R z0 X = (extDeriv R z0).curryLeft X := by
    rw [← hflat]
    simp [TauCeti.lieDerivForm]
  have hd : TauCeti.mextDeriv ζ q = extDeriv R z0 := TauCeti.mextDeriv_eq_extDeriv_inChartAt ζ q
  have hline : ∀ t : ℝ, R (z0 + t • X) = atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2) := by
    intro t
    have h1 : z0 + t • X = e37 (q.1 + t • EuclideanSpace.single i 1, chartAt E4 q.2 q.2) := by
      rw [hz0e, hX, Xv, ← map_smul, ← map_add]
      congr 1
      simp
    rw [h1, hR]
    exact (atPoint_eq_reading Y ζ q _).symm
  have hx : xDeriv Y i ζ q = fderiv ℝ R z0 X := by
    have hder : HasDerivAt (fun t : ℝ => z0 + t • X) X 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const X).const_add z0
    have hR0 : HasFDerivAt R (fderiv ℝ R z0) ((fun t : ℝ => z0 + t • X) 0) := by
      simpa using hRd.hasFDerivAt
    have h := hR0.comp_hasDerivAt (0:ℝ) hder
    have hfun : (fun t : ℝ => atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2)) =
        R ∘ fun t : ℝ => z0 + t • X := funext fun t => (hline t).symm
    unfold xDeriv
    rw [hfun]
    exact h.deriv
  show ((TauCeti.mextDeriv ζ q : Alt 1).curryLeft X : Alt 0) = _
  rw [hd, hx, hflat']

end CoreHodgeNAuxB
end Existence
end EinsteinSmallDiameter
