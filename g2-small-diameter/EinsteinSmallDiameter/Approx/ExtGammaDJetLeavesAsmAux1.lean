import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs
import EinsteinSmallDiameter.Approx.ExtGammaExtJetAux5

/-!
# DJ-9 helpers, part 1: generic jet calculus for the assembly (`JetB` <-> `JB`, `Jhat`, `Vhat`)
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace AsmAux1

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

theorem tube_open (P : Params) : IsOpen (tube P) :=
  isOpen_lt continuous_snd.norm continuous_const

theorem mem_tube_of_region (P : Params) (ξ : NX) (h2 : ‖ξ.2‖ ≤ 9 * P.LT / 32) : ξ ∈ tube P := by
  have := P.LT_pos
  simp only [tube, Set.mem_ofPred_eq]; linarith

theorem jetB_of_JB (P : Params) (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : NX → E) (B : ℝ)
    (h : ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 → ExtJet.JB k (tube P) ξ P.LT B f) :
    JetB P k f B := by
  have h0 := h 0 (by simpa using P.LT_pos.le) (by simpa using (by have := P.LT_pos; positivity : (0:ℝ) ≤ 9 * P.LT / 32))
  exact ⟨h0.1, fun m hm ξ h1 h2 => (h ξ h1 h2).2 m hm⟩

theorem JB_of_jetB (P : Params) {k : ℕ} (hk : k ≤ 3) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : NX → E} {B : ℝ} (h : JetB P 3 f B) (ξ : NX) (h1 : ‖ξ.1‖ ≤ P.LT) (h2 : ‖ξ.2‖ ≤ 9 * P.LT / 32) :
    ExtJet.JB k (tube P) ξ P.LT B f :=
  ⟨h.1, fun m hm => h.2 m (hm.trans hk) ξ h1 h2⟩

theorem alphaF_JB (Cα : ℝ)
    (hα : ∀ (P : Params), P.L2 = P.L3 → ∀ (Fm : Fam) (n₀ : E3) (i : Fin 6),
      ContDiff ℝ ∞ (chartCoframe P Fm n₀ i) ∧
      ∀ k ≤ 7, ∀ ξ : NX, ‖ξ.1‖ ≤ 2 * P.LT → ‖ξ.2‖ ≤ 3 * P.LT / 8 →
        ‖iteratedFDeriv ℝ k (chartCoframe P Fm n₀ i) ξ‖ ≤ Cα * P.LT ^ (-(k : ℤ)))
    (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (n₀ : E3) (i : Fin 6) (ξ : NX) (h1 : ‖ξ.1‖ ≤ P.LT)
    (h2 : ‖ξ.2‖ ≤ 9 * P.LT / 32) (k : ℕ) (hk : k ≤ 3) :
    ExtJet.JB k (tube P) ξ P.LT Cα (ExtJet.alphaF P Fm n₀ i) := by
  have hT := P.LT_pos
  obtain ⟨hcd, hb⟩ := hα P h23 Fm n₀ i
  have h0 : ExtJet.JB k (tube P) ξ P.LT Cα (chartCoframe P Fm n₀ i) :=
    ⟨hcd.contDiffOn, fun m hm => hb m (by omega) ξ (by linarith) (by linarith)⟩
  exact ExtJet.JB.comp_lie (tube_open P) (mem_tube_of_region P ξ h2)
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toLinearIsometry h0

theorem jetB_mono (P : Params) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : NX → E} {B B' : ℝ}
    (h : JetB P 3 f B) (hB : B ≤ B') : JetB P 3 f B' := by
  refine ⟨h.1, fun m hm ξ h1 h2 => (h.2 m hm ξ h1 h2).trans ?_⟩
  have : 0 ≤ P.LT ^ (-(m : ℤ)) := by have := P.LT_pos; positivity
  exact mul_le_mul_of_nonneg_right hB this

theorem JV_gen (k : ℕ) {U : Set NX} {ξ : NX} {L A : ℝ} (hU : IsOpen U) (hξ : ξ ∈ U) (hL : 0 < L)
    (α : Fin 6 → NX → NX [⋀^Fin 1]→L[ℝ] ℝ) (hα : ∀ i, ExtJet.JB k U ξ L A (α i)) :
    ExtJet.JB k U ξ L (2 * A * A * 2 ^ k + 2 * A * A * 2 ^ k + 2 * A * A * 2 ^ k) (ExtJet.Jhat α) ∧
    ∀ a b c, ExtJet.JB k U ξ L (3 * A * (2 * A * A * 2 ^ k) * 2 ^ k) (ExtJet.Vhat α a b c) := by
  have hW : ∀ i j, ExtJet.JB k U ξ L (2 * A * A * 2 ^ k)
      (fun y => ExtJet.wedgeC 1 1 (α i y) (α j y)) := fun i j =>
    ExtJet.JB.bil hU hξ hL (ExtJet.wedgeC 1 1) (β := 2) (by norm_num) ExtJet.norm_wedgeC11_le (hα i) (hα j)
  refine ⟨?_, fun a b c => ?_⟩
  · unfold ExtJet.Jhat
    exact (((hW 0 5).neg).sub hU hξ (hW 1 3)).add hU hξ (hW 2 4)
  · exact ExtJet.JB.bil hU hξ hL (ExtJet.wedgeC 1 2) (β := 3) (by norm_num) ExtJet.norm_wedgeC12_le (hα a) (hW b c)

end AsmAux1
end DJet
end Approx
end EinsteinSmallDiameter
