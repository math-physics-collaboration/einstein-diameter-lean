import EinsteinSmallDiameter.Existence.CoreFrame
import EinsteinSmallDiameter.Existence.CoreModelForm
import EinsteinSmallDiameter.Existence.G2Frame
import EinsteinSmallDiameter.Existence.CoreStep1Aux

/-!
# Helper lemmas for `CoreStep1.lean`: the pointwise form of `ψ_N = Θ(φ_N)` and its closedness

`Θ(φ_N) = ½ WN₀∧WN₀ + dx²³∧WN₀ + dx³¹∧WN₁ + dx¹²∧WN₂` (so `vol_Y = ½ W₀∧W₀`), by the
polynomial identity `psiN_algebra` in the adapted coordinates.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1Aux2
open Construction
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- P(α,β) for 2-forms given by their values on index pairs. -/
def P22 (α β : Fin 4 → Fin 4 → ℝ) : ℝ :=
  α 0 1 * β 2 3 + α 2 3 * β 0 1 - α 0 2 * β 1 3 - α 1 3 * β 0 2 + α 0 3 * β 1 2 + α 1 2 * β 0 3

def W0f (a : Fin 7 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  a 3 i * a 4 j - a 4 i * a 3 j - a 5 i * a 6 j + a 6 i * a 5 j
def W1f (a : Fin 7 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  a 3 i * a 5 j + a 4 i * a 6 j - a 5 i * a 3 j - a 6 i * a 4 j
def W2f (a : Fin 7 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  a 3 i * a 6 j - a 4 i * a 5 j + a 5 i * a 4 j - a 6 i * a 3 j
def dxf (a : Fin 7 → Fin 4 → ℝ) (p q : Fin 7) (i j : Fin 4) : ℝ := a p i * a q j - a q i * a p j

/-- The coordinates of `Ξ_p v_r` given the adapted coordinates `a`. -/
def eN (a : Fin 7 → Fin 4 → ℝ) (j : Fin 7) (r : Fin 4) : ℝ := signN j * a (permN j) r

theorem psiN_algebra (a : Fin 7 → Fin 4 → ℝ) :
    D4 (eN a) 2 3 4 5 - D4 (eN a) 1 3 5 6 + D4 (eN a) 1 2 4 6 + D4 (eN a) 0 4 5 6 +
      D4 (eN a) 0 2 3 6 - D4 (eN a) 0 1 2 5 - D4 (eN a) 0 1 3 4 =
    (1/2) * P22 (W0f a) (W0f a) + P22 (dxf a 1 2) (W0f a) + P22 (dxf a 2 0) (W1f a) +
      P22 (dxf a 0 1) (W2f a) := by
  simp only [D4, det4, P22, W0f, W1f, W2f, dxf, eN, signN, permN]
  simp [Matrix.cons_val]
  ring

theorem wedge22_eval (α β : Alt 2) (v : Fin 4 → E7) :
    (ContinuousAlternatingMap.wedge α β : Alt 4) v =
      P22 (fun i j => α ![v i, v j]) (fun i j => β ![v i, v j]) := by
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
  have c1 : ∀ σ : Equiv.Perm (Fin (2 + 2)),
      (fun k : Fin 2 => v (σ (Fin.castAdd 2 k))) = ![v (σ 0), v (σ 1)] := by
    intro σ; funext k; fin_cases k <;> rfl
  have c2 : ∀ σ : Equiv.Perm (Fin (2 + 2)),
      (fun k : Fin 2 => v (σ (Fin.natAdd 2 k))) = ![v (σ 2), v (σ 3)] := by
    intro σ; funext k; fin_cases k <;> rfl
  simp only [c1, c2, ContinuousLinearMap.mul_apply', Units.smul_def]
  have := wedge22_sum α β v
  rw [this]
  simp only [P22, Nat.factorial, smul_eq_mul]
  norm_num
  ring


variable (Y : CoreY)

theorem acoord_x (p : E3 × Y.ah.Y) (k : Fin 3) (u : E7) :
    CoreFrame.adaptedCoords Y p ⟨k, by omega⟩ u = (e37.symm u).1 k := by
  simp [CoreFrame.adaptedCoords]

theorem acoord_f (p : E3 × Y.ah.Y) (a : Fin 4) (u : E7) :
    CoreFrame.adaptedCoords Y p ⟨3 + a, by omega⟩ u =
      ⟪CoreFrame.adaptedBasis Y p.2 a, ((e37.symm u).2 : TangentSpace 𝓘₄ p.2)⟫_ℝ := by
  simp [CoreFrame.adaptedCoords]


/-- Coordinates of `Ξ_p u`. -/
theorem coord_adaptedMap (p : E3 × Y.ah.Y) (k : Fin 7) (u : E7) :
    E7.coord k (CoreFrame.adaptedMap Y p u) = signN k * CoreFrame.adaptedCoords Y p (permN k) u := by
  rw [CoreFrame.adaptedMap_apply]
  simp [CoreFrame.adaptedFun, E7.coord_ofFun]

theorem Theta_phiN_eq_alg (p : E3 × Y.ah.Y) (v : Fin 4 → E7) :
    Theta (phiN Y p) v =
      (1/2) * P22 (W0f (fun j r => CoreFrame.adaptedCoords Y p j (v r)))
        (W0f (fun j r => CoreFrame.adaptedCoords Y p j (v r))) +
      P22 (dxf (fun j r => CoreFrame.adaptedCoords Y p j (v r)) 1 2)
        (W0f (fun j r => CoreFrame.adaptedCoords Y p j (v r))) +
      P22 (dxf (fun j r => CoreFrame.adaptedCoords Y p j (v r)) 2 0)
        (W1f (fun j r => CoreFrame.adaptedCoords Y p j (v r))) +
      P22 (dxf (fun j r => CoreFrame.adaptedCoords Y p j (v r)) 0 1)
        (W2f (fun j r => CoreFrame.adaptedCoords Y p j (v r))) := by
  rw [CoreFrame.Theta_phiN, pullAlt_apply, ← psiN_algebra]
  have key : ∀ k r, E7.coord k ((CoreFrame.adaptedMap Y p : E7 →L[ℝ] E7) (v r)) =
      eN (fun j r => CoreFrame.adaptedCoords Y p j (v r)) k r := fun k r => coord_adaptedMap Y p k (v r)
  simp only [stdPsi, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    elemForm_apply4, key]
  simp only [D4]


theorem dx_coord (p : E3 × Y.ah.Y) (i : Fin 3) (u : E7) :
    atPoint (dxN Y i) p ![u] = CoreFrame.adaptedCoords Y p (Fin.castLE (by omega) i) u := by
  rw [dxN_apply]
  exact (acoord_x Y p i u).symm

theorem WN_coord (p : E3 × Y.ah.Y) (u z : E7) :
    atPoint (WN Y 0) p ![u, z] =
      (CoreFrame.adaptedCoords Y p 3 u * CoreFrame.adaptedCoords Y p 4 z -
        CoreFrame.adaptedCoords Y p 4 u * CoreFrame.adaptedCoords Y p 3 z -
        CoreFrame.adaptedCoords Y p 5 u * CoreFrame.adaptedCoords Y p 6 z +
        CoreFrame.adaptedCoords Y p 6 u * CoreFrame.adaptedCoords Y p 5 z) ∧
    atPoint (WN Y 1) p ![u, z] =
      (CoreFrame.adaptedCoords Y p 3 u * CoreFrame.adaptedCoords Y p 5 z +
        CoreFrame.adaptedCoords Y p 4 u * CoreFrame.adaptedCoords Y p 6 z -
        CoreFrame.adaptedCoords Y p 5 u * CoreFrame.adaptedCoords Y p 3 z -
        CoreFrame.adaptedCoords Y p 6 u * CoreFrame.adaptedCoords Y p 4 z) ∧
    atPoint (WN Y 2) p ![u, z] =
      (CoreFrame.adaptedCoords Y p 3 u * CoreFrame.adaptedCoords Y p 6 z -
        CoreFrame.adaptedCoords Y p 4 u * CoreFrame.adaptedCoords Y p 5 z +
        CoreFrame.adaptedCoords Y p 5 u * CoreFrame.adaptedCoords Y p 4 z -
        CoreFrame.adaptedCoords Y p 6 u * CoreFrame.adaptedCoords Y p 3 z) := by
  have h := (CoreFrame.exists_adaptedBasis Y p.2).choose_spec ((e37.symm u).2) ((e37.symm z).2)
  have e3 : ∀ w, CoreFrame.adaptedCoords Y p 3 w =
      ⟪CoreFrame.adaptedBasis Y p.2 0, ((e37.symm w).2 : TangentSpace 𝓘₄ p.2)⟫_ℝ :=
    fun w => acoord_f Y p 0 w
  have e4 : ∀ w, CoreFrame.adaptedCoords Y p 4 w =
      ⟪CoreFrame.adaptedBasis Y p.2 1, ((e37.symm w).2 : TangentSpace 𝓘₄ p.2)⟫_ℝ :=
    fun w => acoord_f Y p 1 w
  have e5 : ∀ w, CoreFrame.adaptedCoords Y p 5 w =
      ⟪CoreFrame.adaptedBasis Y p.2 2, ((e37.symm w).2 : TangentSpace 𝓘₄ p.2)⟫_ℝ :=
    fun w => acoord_f Y p 2 w
  have e6 : ∀ w, CoreFrame.adaptedCoords Y p 6 w =
      ⟪CoreFrame.adaptedBasis Y p.2 3, ((e37.symm w).2 : TangentSpace 𝓘₄ p.2)⟫_ℝ :=
    fun w => acoord_f Y p 3 w
  simp only [e3, e4, e5, e6, WN_apply]
  exact h


theorem wedge11_coord (p : E3 × Y.ah.Y) (i j : Fin 3) (u z : E7) :
    (ContinuousAlternatingMap.wedge (atPoint (dxN Y i) p) (atPoint (dxN Y j) p) : Alt 2) ![u, z] =
      CoreFrame.adaptedCoords Y p (Fin.castLE (by omega) i) u *
        CoreFrame.adaptedCoords Y p (Fin.castLE (by omega) j) z -
      CoreFrame.adaptedCoords Y p (Fin.castLE (by omega) j) u *
        CoreFrame.adaptedCoords Y p (Fin.castLE (by omega) i) z := by
  rw [ContinuousAlternatingMap.wedge_apply_one_one, dx_coord, dx_coord, dx_coord, dx_coord]
  ring

theorem Theta_phiN_eq_forms (p : E3 × Y.ah.Y) :
    Theta (phiN Y p) =
      (1/2 : ℝ) • (ContinuousAlternatingMap.wedge (atPoint (WN Y 0) p) (atPoint (WN Y 0) p) : Alt 4) +
      (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 1) p)
        (atPoint (dxN Y 2) p)) (atPoint (WN Y 0) p) : Alt 4) +
      (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 2) p)
        (atPoint (dxN Y 0) p)) (atPoint (WN Y 1) p) : Alt 4) +
      (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 0) p)
        (atPoint (dxN Y 1) p)) (atPoint (WN Y 2) p) : Alt 4) := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [wedge22_eval, wedge22_eval, wedge22_eval, wedge22_eval, Theta_phiN_eq_alg]
  have h0 := fun u z => (WN_coord Y p u z).1
  have h1 := fun u z => (WN_coord Y p u z).2.1
  have h2 := fun u z => (WN_coord Y p u z).2.2
  simp only [h0, h1, h2, wedge11_coord, P22, W0f, W1f, W2f, dxf]
  rfl


open CoreStep1Aux in
/-- `ψ_N` as an expression in rough forms. -/
theorem ThetaN_eq_rough :
    (fun q : E3 × Y.ah.Y => Theta (phiN Y q)) =
      ((1/2 : ℝ) • (TauCeti.RoughForm.wedge (WN Y 0) (WN Y 0) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) +
        (TauCeti.RoughForm.wedge (TauCeti.RoughForm.wedge (dxN Y 1) (dxN Y 2)) (WN Y 0) :
          TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) +
        (TauCeti.RoughForm.wedge (TauCeti.RoughForm.wedge (dxN Y 2) (dxN Y 0)) (WN Y 1) :
          TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) +
        (TauCeti.RoughForm.wedge (TauCeti.RoughForm.wedge (dxN Y 0) (dxN Y 1)) (WN Y 2) :
          TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4)) := by
  funext q
  rw [Theta_phiN_eq_forms]
  rfl

open CoreStep1Aux in
theorem ThetaN_closed' (p : E3 × Y.ah.Y) :
    atPoint (k := 5) (TauCeti.mextDeriv (fun q => Theta (phiN Y q))) p = 0 := by
  rw [ThetaN_eq_rough]
  have hW : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.wedge (WN Y 0) (WN Y 0) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) :=
    (WN_smooth Y 0).wedge (WN_smooth Y 0)
  have hA := hW.smul (1/2 : ℝ)
  have hs : ∀ (i j k : Fin 3) (l : Fin 3), TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.wedge (TauCeti.RoughForm.wedge (dxN Y i) (dxN Y j)) (WN Y l) :
        TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) :=
    fun i j _ l => ((dxN_smooth Y i).wedge (dxN_smooth Y j)).wedge (WN_smooth Y l)
  have hc : ∀ (i j l : Fin 3), atPoint (k := 5) (TauCeti.mextDeriv
      (TauCeti.RoughForm.wedge (TauCeti.RoughForm.wedge (dxN Y i) (dxN Y j)) (WN Y l) :
        TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4)) p = 0 := fun i j l =>
    mextDeriv_wedge_closed Y ((dxN_smooth Y i).wedge (dxN_smooth Y j)) (WN_smooth Y l)
      (dx_wedge_closed Y i j) (WN_closed Y l) p
  have hcW : atPoint (k := 5) (TauCeti.mextDeriv
      ((1/2 : ℝ) • (TauCeti.RoughForm.wedge (WN Y 0) (WN Y 0) :
        TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4))) p = 0 := by
    rw [TauCeti.mextDeriv_smul]
    have := mextDeriv_wedge_closed Y (WN_smooth Y 0) (WN_smooth Y 0) (WN_closed Y 0) (WN_closed Y 0) p
    show (1/2 : ℝ) • atPoint (k := 5) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge (WN Y 0) (WN Y 0))) p = 0
    rw [this, smul_zero]
  have hsum : ∀ (a b : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4), TauCeti.IsSmoothForm 𝓘₇ ∞ a →
      TauCeti.IsSmoothForm 𝓘₇ ∞ b →
      atPoint (k := 5) (TauCeti.mextDeriv (a + b)) p =
        atPoint (k := 5) (TauCeti.mextDeriv a) p + atPoint (k := 5) (TauCeti.mextDeriv b) p :=
    fun a b ha hb => mextDeriv_add_smooth (k := 4) Y ha hb p
  rw [hsum _ _ ((hA.add (hs 1 2 0 0)).add (hs 2 0 0 1)) (hs 0 1 0 2),
    hsum _ _ (hA.add (hs 1 2 0 0)) (hs 2 0 0 1), hsum _ _ hA (hs 1 2 0 0), hcW, hc, hc, hc]
  simp

end CoreStep1Aux2
end Existence
end EinsteinSmallDiameter
