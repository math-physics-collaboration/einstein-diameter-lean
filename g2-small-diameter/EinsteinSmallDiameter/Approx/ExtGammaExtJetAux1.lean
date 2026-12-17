import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesFrame
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesPot
import EinsteinSmallDiameter.Approx.ExtGammaExtAux2
import EinsteinSmallDiameter.Approx.EndRadialKAux1

/-!
# `ExtGammaExtJetAux1`: a small calculus of pointwise jet bounds

`JB k U ξ L B f` : `f` is `C^∞` on the open set `U` and `‖D^m f(ξ)‖ ≤ B L^{-m}` for `m ≤ k`.
Closed under sums, negatives, linear isometries and continuous bilinear maps (generic Leibniz, `JFAux.bil_jets`);
the bundled wedge `wedgeC k l` of alternating forms on `NX`; affine maps.  Used by `phiExt_jets`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- Pointwise jet bound `‖D^m f(ξ)‖ ≤ B L^{-m}` (`m ≤ k`) together with smoothness on the open set `U`. -/
def JB {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (U : Set NX) (ξ : NX) (L B : ℝ)
    (f : NX → E) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∀ m ≤ k, ‖iteratedFDeriv ℝ m f ξ‖ ≤ B * L ^ (-(m : ℤ))

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {U : Set NX} {ξ : NX} {L : ℝ}

theorem JB.mono {B B' : ℝ} {f : NX → E} (h : JB k U ξ L B f) (hL : 0 < L) (hB : B ≤ B') : JB k U ξ L B' f :=
  ⟨h.1, fun m hm => (h.2 m hm).trans (by gcongr)⟩

theorem JB.contDiffAt (hU : IsOpen U) (hξ : ξ ∈ U) {B : ℝ} {f : NX → E} (h : JB k U ξ L B f) (n : ℕ) :
    ContDiffAt ℝ n f ξ :=
  (h.1.contDiffAt (hU.mem_nhds hξ)).of_le (by exact_mod_cast le_top)

theorem JB.add (hU : IsOpen U) (hξ : ξ ∈ U) {B B' : ℝ} {f g : NX → E} (hf : JB k U ξ L B f)
    (hg : JB k U ξ L B' g) : JB k U ξ L (B + B') (fun y => f y + g y) := by
  refine ⟨hf.1.add hg.1, fun m hm => ?_⟩
  change ‖iteratedFDeriv ℝ m (f + g) ξ‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.contDiffAt hU hξ m) (hg.contDiffAt hU hξ m)]
  exact (norm_add_le _ _).trans (by have := hf.2 m hm; have := hg.2 m hm; linarith)

theorem JB.neg {B : ℝ} {f : NX → E} (hf : JB k U ξ L B f) : JB k U ξ L B (fun y => -f y) := by
  refine ⟨hf.1.neg, fun m hm => ?_⟩
  change ‖iteratedFDeriv ℝ m (-f) ξ‖ ≤ _
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact hf.2 m hm

theorem JB.sub (hU : IsOpen U) (hξ : ξ ∈ U) {B B' : ℝ} {f g : NX → E} (hf : JB k U ξ L B f)
    (hg : JB k U ξ L B' g) : JB k U ξ L (B + B') (fun y => f y - g y) := by
  have := hf.add hU hξ hg.neg
  simpa [sub_eq_add_neg] using this

theorem JB.zero : JB k U ξ L 0 (fun _ : NX => (0 : E)) := by
  refine ⟨contDiffOn_const, fun m hm => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem JB.finsetSum {ι : Type*} (hU : IsOpen U) (hξ : ξ ∈ U) (s : Finset ι) {B : ℝ} {f : ι → NX → E}
    (h : ∀ i ∈ s, JB k U ξ L B (f i)) :
    JB k U ξ L (s.card * B) (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (JB.zero (E := E) (k := k) (U := U) (ξ := ξ) (L := L))
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have := h1.add hU hξ h2
    have e : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; rw [Finset.sum_insert ha]
    have e2 : ((insert a s).card : ℝ) * B = B + s.card * B := by
      rw [Finset.card_insert_of_notMem ha]; push_cast; ring
    rw [e, e2]
    exact this

/-- Generic Leibniz for a continuous bilinear map (`JFAux.bil_jets` at every order `m ≤ k`). -/
theorem JB.bil (hU : IsOpen U) (hξ : ξ ∈ U) (hL : 0 < L) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {β : ℝ} (hβ : 0 ≤ β) (hB : ∀ e f, ‖B e f‖ ≤ β * ‖e‖ * ‖f‖)
    {f : NX → E} {g : NX → F} {Bf Bg : ℝ} (hf : JB k U ξ L Bf f) (hg : JB k U ξ L Bg g) :
    JB k U ξ L (β * Bf * Bg * 2 ^ k) (fun y => B (f y) (g y)) := by
  refine ⟨JFAux.contDiffOn_bil B hf.1 hg.1, fun m hm => ?_⟩
  have h := JFAux.bil_jets B hβ hB (k := m) (Bf := Bf) (Bg := Bg) hU hξ hL hf.1 hg.1
    (fun n hn => hf.2 n (hn.trans hm)) (fun n hn => hg.2 n (hn.trans hm))
  refine h.trans ?_
  have h2m : (2 : ℝ) ^ m ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hm
  have hb : 0 ≤ β * Bf * Bg := by
    by_contra hneg
    push Not at hneg
    have := h
    have h0 : 0 ≤ ‖iteratedFDeriv ℝ m (fun y => B (f y) (g y)) ξ‖ := norm_nonneg _
    have : β * Bf * Bg * 2 ^ m * L ^ (-(m : ℤ)) < 0 := by
      have : 0 < (2:ℝ) ^ m * L ^ (-(m : ℤ)) := by positivity
      nlinarith
    linarith
  have hLp : 0 ≤ L ^ (-(m : ℤ)) := by positivity
  calc β * Bf * Bg * 2 ^ m * L ^ (-(m : ℤ)) ≤ β * Bf * Bg * 2 ^ k * L ^ (-(m : ℤ)) := by gcongr
    _ = _ := by ring

/-- Linear isometries preserve jet bounds. -/
theorem JB.comp_lie (hU : IsOpen U) (hξ : ξ ∈ U) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : E →ₗᵢ[ℝ] G) {B : ℝ} {f : NX → E} (hf : JB k U ξ L B f) : JB k U ξ L B (fun y => g (f y)) := by
  refine ⟨g.toContinuousLinearMap.contDiff.comp_contDiffOn hf.1, fun m hm => ?_⟩
  have h := g.norm_iteratedFDeriv_comp_left (hf.contDiffAt hU hξ m) (i := m) le_rfl
  have e : (fun y => g (f y)) = g ∘ f := rfl
  rw [e, h]
  exact hf.2 m hm

/-- Affine maps `f ξ = a + Q ξ`. -/
theorem JB.affine (hL : 0 < L) (a : E) (Q : NX →L[ℝ] E) (f : NX → E) (q B : ℝ) (hq : 0 ≤ q)
    (hQ : ∀ η, ‖Q η‖ ≤ q * ‖η‖) (hf : ∀ η, f η = a + Q η) (h0 : ‖a‖ + q * ‖ξ‖ ≤ B) (h1 : q ≤ B * L⁻¹) :
    JB k U ξ L B f := by
  obtain ⟨hcd, j0, j1, j2⟩ := JFAux.affine_jets a Q f q hq hQ hf
  refine ⟨hcd.contDiffOn, fun m hm => ?_⟩
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · interval_cases m
    · simpa using (j0 ξ).trans h0
    · simpa using (j1 ξ).trans h1
  · rw [j2 m hm2 ξ, norm_zero]
    have : 0 ≤ B := le_trans (by positivity) h0
    positivity

theorem JB.const (hL : 0 < L) (c : E) (B : ℝ) (hB : ‖c‖ ≤ B) : JB k U ξ L B (fun _ : NX => c) := by
  refine ⟨contDiffOn_const, fun m hm => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simpa using hB
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp
    have : 0 ≤ B := le_trans (norm_nonneg _) hB
    positivity

end

/-! ### The bundled wedge of alternating forms on `NX` -/

/-- `wedge` as a continuous bilinear map `Alt k × Alt l → Alt (k+l)` on `NX`. -/
noncomputable def wedgeC (k l : ℕ) : (NX [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ]
    (NX [⋀^Fin (k + l)]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun a b => ContinuousAlternatingMap.wedge a b)
      (fun a a' b => ContinuousAlternatingMap.wedge_add_left a a' b)
      (fun c a b => ContinuousAlternatingMap.wedge_smul_left c a b)
      (fun a b b' => ContinuousAlternatingMap.wedge_add_right a b b')
      (fun c a b => ContinuousAlternatingMap.wedge_smul_right c a b))
    (((k + l).choose k : ℕ) : ℝ) (fun a b => by
      simpa [mul_assoc] using ContinuousAlternatingMap.norm_wedge_le a b)

theorem wedgeC_apply (k l : ℕ) (a : NX [⋀^Fin k]→L[ℝ] ℝ) (b : NX [⋀^Fin l]→L[ℝ] ℝ) :
    wedgeC k l a b = ContinuousAlternatingMap.wedge a b := rfl

theorem norm_wedgeC_le (k l : ℕ) (a : NX [⋀^Fin k]→L[ℝ] ℝ) (b : NX [⋀^Fin l]→L[ℝ] ℝ) :
    ‖wedgeC k l a b‖ ≤ (((k + l).choose k : ℕ) : ℝ) * ‖a‖ * ‖b‖ := by
  rw [wedgeC_apply]; exact ContinuousAlternatingMap.norm_wedge_le a b

end ExtJet
end Approx
end EinsteinSmallDiameter
