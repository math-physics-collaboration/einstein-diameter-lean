import EinsteinSmallDiameter.Existence.JetIdentityAux1
import EinsteinSmallDiameter.Existence.ChartSystemFactorAux2
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2

/-!
# First-jet identity `(ι_Zw)∧d(Θ∘φ') + (ι_ZΘ(w))∧dφ' = 0` as a statement about the jet `(w, L)`

`jet_identity_pt` (pointwise, on `v : Fin 7 → E7`) and `jet_identity` (as an equation of 7-forms):
for a positive 3-form `w`, a jet `L : ℝ⁷ →L Λ³` and `Z : ℝ⁷`,
`(ι_Z w) ∧ [alternatization of DΘ_w ∘ L] + (ι_Z Θ(w)) ∧ [alternatization of L] = 0`.
Proof: reduction to `φ₀` by `GL(7)`-equivariance (`fac_phi0_pull`, `Theta_pullAlt`,
`csn_curryLeft_pullAlt`), linear extension of `ji_phi0_basis` (generated tables) in `Z`, `Z₁`.
Technique: everything is evaluated on `v` (real numbers), bilinearity is handled with
equalities of forms as hypotheses (`ji_bilin_pt`, `ji_pull_pt'`), never by unifying sums of forms
with the lemma statement (that exceeded the heartbeat limit).
-/

open TauCeti
namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

theorem ji_phi0_basis_pt (m j : Fin 7) (ζ : Alt 3) (v : Fin (2 + 5) → E7) :
    (ContinuousAlternatingMap.wedge (stdPhi.curryLeft (e m))
        (csymPhi0 stdPhi ((E7.coord j).smulRight ζ)).2.1) v +
      (ContinuousAlternatingMap.wedge ((Theta stdPhi).curryLeft (e m))
        (csymPhi0 stdPhi ((E7.coord j).smulRight ζ)).1) v = 0 := by
  have h := congrArg (fun F : Alt (2 + 5) => F v) (ji_phi0_basis m j ζ)
  simp only [ContinuousAlternatingMap.add_apply] at h
  exact h

theorem ji_wedge_sum_right {k l : ℕ} {ι : Type*} (a : E7 [⋀^Fin k]→L[ℝ] ℝ) (s : Finset ι)
    (f : ι → E7 [⋀^Fin l]→L[ℝ] ℝ) :
    a.wedge (∑ i ∈ s, f i) = ∑ i ∈ s, a.wedge (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ContinuousAlternatingMap.wedge_zero_right]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx,
      ContinuousAlternatingMap.wedge_add_right, ih]

theorem ji_wedge_sum_left {k l : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → E7 [⋀^Fin k]→L[ℝ] ℝ) (b : E7 [⋀^Fin l]→L[ℝ] ℝ) :
    (∑ i ∈ s, c i • f i).wedge b = ∑ i ∈ s, c i • (f i).wedge b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ContinuousAlternatingMap.wedge_zero_left]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx,
      ContinuousAlternatingMap.wedge_add_left, ih, ContinuousAlternatingMap.wedge_smul_left]

/-- value of a double sum of wedges -/
theorem ji_wedge_bisum {k l : ℕ} (c : Fin 7 → ℝ) (f : Fin 7 → E7 [⋀^Fin k]→L[ℝ] ℝ)
    (g : Fin 7 → E7 [⋀^Fin l]→L[ℝ] ℝ) (v : Fin (k + l) → E7) :
    ((∑ m, c m • f m).wedge (∑ j, g j)) v = ∑ m, ∑ j, c m * ((f m).wedge (g j)) v := by
  rw [ji_wedge_sum_left, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ji_wedge_sum_right, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    smul_eq_mul, Finset.mul_sum]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem ji_bilin_pt (a : Alt 2) (b : Alt 5) (a' : Alt 3) (b' : Alt 4)
    (c : Fin 7 → ℝ) (f : Fin 7 → Alt 2) (g : Fin 7 → Alt 5) (f' : Fin 7 → Alt 3)
    (g' : Fin 7 → Alt 4) (ha : a = ∑ m, c m • f m) (hb : b = ∑ j, g j)
    (ha' : a' = ∑ m, c m • f' m) (hb' : b' = ∑ j, g' j)
    (h : ∀ m j (v : Fin (2 + 5) → E7), (ContinuousAlternatingMap.wedge (f m) (g j)) v +
      (ContinuousAlternatingMap.wedge (f' m) (g' j)) v = 0) (v : Fin (2 + 5) → E7) :
    (ContinuousAlternatingMap.wedge a b) v + (ContinuousAlternatingMap.wedge a' b') v = 0 := by
  subst ha hb ha' hb'
  have e1 := ji_wedge_bisum (k := 2) (l := 5) c f g v
  have e2 := ji_wedge_bisum (k := 3) (l := 4) c f' g' v
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_add, h m j v, mul_zero]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem ji_phi0_pt (Z₀ : E7 →L[ℝ] Alt 3) (Z₁ : E7) (v : Fin (2 + 5) → E7) :
    (ContinuousAlternatingMap.wedge (stdPhi.curryLeft Z₁) (csymPhi0 stdPhi Z₀).2.1) v +
      (ContinuousAlternatingMap.wedge ((Theta stdPhi).curryLeft Z₁) (csymPhi0 stdPhi Z₀).1) v = 0 := by
  have hZ0 : Z₀ = ∑ j, (E7.coord j).smulRight (Z₀ (e j)) := by
    ext u : 1
    conv_lhs => rw [eq_sum_e u]
    simp [map_sum, map_smul]
  have hP : csymPhi0 stdPhi Z₀ = ∑ j, csymPhi0 stdPhi ((E7.coord j).smulRight (Z₀ (e j))) := by
    have := fac_phi0_sum stdPhi (fun _ => 1) (fun j => (E7.coord j).smulRight (Z₀ (e j)))
    simp only [one_smul] at this
    rw [← this, ← hZ0]
  have hc1 : stdPhi.curryLeft Z₁ = ∑ m, E7.coord m Z₁ • stdPhi.curryLeft (e m) := by
    have := congrArg stdPhi.curryLeft (eq_sum_e Z₁)
    simpa [map_sum, map_smul] using this
  have hc2 : (Theta stdPhi).curryLeft Z₁ = ∑ m, E7.coord m Z₁ • (Theta stdPhi).curryLeft (e m) := by
    have := congrArg (Theta stdPhi).curryLeft (eq_sum_e Z₁)
    simpa [map_sum, map_smul] using this
  have hP2 : (csymPhi0 stdPhi Z₀).2.1 = ∑ j, (csymPhi0 stdPhi ((E7.coord j).smulRight (Z₀ (e j)))).2.1 := by
    rw [hP, Prod.snd_sum, Prod.fst_sum]
  have hP1 : (csymPhi0 stdPhi Z₀).1 = ∑ j, (csymPhi0 stdPhi ((E7.coord j).smulRight (Z₀ (e j)))).1 := by
    rw [hP, Prod.fst_sum]
  exact ji_bilin_pt _ _ _ _ (fun m => E7.coord m Z₁) (fun m => stdPhi.curryLeft (e m))
    (fun j => (csymPhi0 stdPhi ((E7.coord j).smulRight (Z₀ (e j)))).2.1)
    (fun m => (Theta stdPhi).curryLeft (e m))
    (fun j => (csymPhi0 stdPhi ((E7.coord j).smulRight (Z₀ (e j)))).1) hc1 hP2 hc2 hP1
    (fun m j v => ji_phi0_basis_pt m j (Z₀ (e j)) v) v

theorem ji_pull_wgen {k l : ℕ} (A : E7 →L[ℝ] E7) (α : Alt k) (β : Alt l) :
    ContinuousAlternatingMap.wedge (pullAlt A α) (pullAlt A β) =
      pullAlt A (ContinuousAlternatingMap.wedge α β) :=
  ContinuousAlternatingMap.wedge_compContinuousLinearMap A α β

theorem ji_jet_pull (A : E7 ≃L[ℝ] E7) (L : E7 →L[ℝ] Alt 3) :
    ∃ Z₀ : E7 →L[ℝ] Alt 3, csymAlt3 L = pullAlt (A : E7 →L[ℝ] E7) (csymPhi0 stdPhi Z₀).1 ∧
      csymAlt4 ((csymTh (pullAlt (A : E7 →L[ℝ] E7) stdPhi)).comp L) =
        pullAlt (A : E7 →L[ℝ] E7) (csymPhi0 stdPhi Z₀).2.1 := by
  refine ⟨(csymCompCLM ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)).comp
    (L.comp ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)), ?_⟩
  set Z₀ : E7 →L[ℝ] Alt 3 :=
    (csymCompCLM ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)).comp (L.comp ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) with hZ₀
  have hL : (csymCompCLM (A : E7 →L[ℝ] E7)).comp (Z₀.comp (A : E7 →L[ℝ] E7)) = L := by
    ext1 u
    simp only [hZ₀, ContinuousLinearMap.comp_apply, csymCompCLM_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    exact pullAlt_pullAlt_symm A (L u)
  have hP := fac_phi0_pull sb_isPos A Z₀
  rw [hL] at hP
  exact ⟨congrArg Prod.fst hP, congrArg (fun p => p.2.1) hP⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem ji_pull_pt (A : E7 →L[ℝ] E7) (α : Alt 2) (β : Alt 5) (α' : Alt 3) (β' : Alt 4)
    (h : ∀ v : Fin (2 + 5) → E7, (ContinuousAlternatingMap.wedge α β) v +
      (ContinuousAlternatingMap.wedge α' β') v = 0) (v : Fin (2 + 5) → E7) :
    (ContinuousAlternatingMap.wedge (pullAlt A α) (pullAlt A β)) v +
      (ContinuousAlternatingMap.wedge (pullAlt A α') (pullAlt A β')) v = 0 := by
  have e1 := congrArg (fun F : Alt (2 + 5) => F v) (ji_pull_wgen A α β)
  have e2 := congrArg (fun F : Alt (3 + 4) => F v) (ji_pull_wgen A α' β')
  simp only [pullAlt_apply] at e1 e2
  rw [e1, e2]
  exact h _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem ji_pull_pt' (A : E7 →L[ℝ] E7) (X : Alt 2) (Y : Alt 5) (X' : Alt 3) (Y' : Alt 4)
    (α : Alt 2) (β : Alt 5) (α' : Alt 3) (β' : Alt 4)
    (hX : X = pullAlt A α) (hY : Y = pullAlt A β) (hX' : X' = pullAlt A α') (hY' : Y' = pullAlt A β')
    (h : ∀ v : Fin (2 + 5) → E7, (ContinuousAlternatingMap.wedge α β) v +
      (ContinuousAlternatingMap.wedge α' β') v = 0) (v : Fin (2 + 5) → E7) :
    (ContinuousAlternatingMap.wedge X Y) v + (ContinuousAlternatingMap.wedge X' Y') v = 0 := by
  subst hX hY hX' hY'
  exact ji_pull_pt A α β α' β' h v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem jet_identity_pt {w : Alt 3} (hw : IsPositive w) (L : E7 →L[ℝ] Alt 3) (Z : E7)
    (v : Fin (2 + 5) → E7) :
    (ContinuousAlternatingMap.wedge (w.curryLeft Z) (csymAlt4 ((csymTh w).comp L))) v +
      (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) (csymAlt3 L)) v = 0 := by
  obtain ⟨A, rfl⟩ := hw
  obtain ⟨Z₀, h1, h2⟩ := ji_jet_pull A L
  have hX : (pullAlt (A : E7 →L[ℝ] E7) stdPhi).curryLeft Z =
      pullAlt (A : E7 →L[ℝ] E7) (stdPhi.curryLeft (A Z)) := csn_curryLeft_pullAlt _ _ _
  have hX' : (Theta (pullAlt (A : E7 →L[ℝ] E7) stdPhi)).curryLeft Z =
      pullAlt (A : E7 →L[ℝ] E7) ((Theta stdPhi).curryLeft (A Z)) := by
    rw [Theta_pullAlt sb_isPos A, csn_curryLeft_pullAlt]
    rfl
  exact ji_pull_pt' (A : E7 →L[ℝ] E7) _ _ _ _ _ _ _ _ hX h2 hX' h1
    (fun v => ji_phi0_pt Z₀ (A Z) v) v


set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- **First-jet identity (abstract, as an equation of 7-forms).** For a positive 3-form `w`, a jet
`L : ℝ⁷ →L Λ³` (the derivative of a `C¹` positive 3-form `φ'` at a point, `w = φ'(x)`), and a vector `Z`:
`(ι_Z w) ∧ d(Θ∘φ')(x) + (ι_Z Θ(w)) ∧ dφ'(x) = 0`, where `dφ'(x) = csymAlt3 L` and
`d(Θ∘φ')(x) = csymAlt4 (DΘ_w ∘ L)`. This is the pointwise content of the identity lemma for positive three-forms. -/
theorem jet_identity {w : Alt 3} (hw : IsPositive w) (L : E7 →L[ℝ] Alt 3) (Z : E7) :
    (ContinuousAlternatingMap.wedge (w.curryLeft Z) (csymAlt4 ((csymTh w).comp L)) : Alt 7) +
      (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) (csymAlt3 L) : Alt 7) = 0 := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply]
  exact (jet_identity_pt hw L Z v).trans rfl

end Existence
end EinsteinSmallDiameter
