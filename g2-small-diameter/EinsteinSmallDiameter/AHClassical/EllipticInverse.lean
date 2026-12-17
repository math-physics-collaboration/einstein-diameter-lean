import EinsteinSmallDiameter.AHClassical.EllipticLeaves2
import EinsteinSmallDiameter.AHClassical.EllipticLeaves3
import EinsteinSmallDiameter.AHClassical.EllipticInvDef
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Proof of lemma L5c: the inverse modulus `kOfB` is `C^∞` on `(π, ∞)`

Stated with the specification and uniqueness of `kOfB` as hypotheses (they are proved in
`EllipticLeaves5.lean`, which imports this file). Helper names are prefixed `ellInv_`.
Uses the statements of lemmas L2a (`ellK_hasDerivAt`), L2c (`ellKE_contDiffOn`), L3b
(`ellE_sub_mul_ellK_ge`).
-/

namespace EinsteinSmallDiameter.AHClassical

open Real Filter Topology
open scoped ContDiff

/-- **Lemma L5c**, proof (inverse function theorem `ContDiffAt.to_localInverse`). -/
theorem ellInv_contDiffOn
    (hspec : ∀ t, π < t → kOfB t ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * ellipticK (kOfB t) = t)
    (huniq : ∀ t k, k ∈ Set.Ioo (0 : ℝ) 1 → 2 * ellipticK k = t → kOfB t = k) :
    ContDiffOn ℝ ∞ kOfB (Set.Ioi π) := by
  intro t₀ ht₀
  obtain ⟨hk₀, hkt₀⟩ := hspec t₀ ht₀
  have hU : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (kOfB t₀) := isOpen_Ioo.mem_nhds hk₀
  have hf : ContDiffAt ℝ ∞ (fun k => 2 * ellipticK k) (kOfB t₀) :=
    contDiffAt_const.mul (ellKE_contDiffOn.1.contDiffAt hU)
  set d : ℝ := 2 * ((ellipticE (kOfB t₀) - (1 - kOfB t₀ ^ 2) * ellipticK (kOfB t₀)) /
    (kOfB t₀ * (1 - kOfB t₀ ^ 2))) with hd_def
  have hd : HasDerivAt (fun k => 2 * ellipticK k) d (kOfB t₀) :=
    (ellK_hasDerivAt hk₀.1 hk₀.2).const_mul 2
  have hdpos : 0 < d := by
    have h1 := ellE_sub_mul_ellK_ge hk₀.1.le hk₀.2
    have h2 : 0 < kOfB t₀ ^ 2 * π / 4 := by have := hk₀.1; positivity
    have h3 : 0 < 1 - kOfB t₀ ^ 2 := by nlinarith [hk₀.1, hk₀.2]
    have h4 : 0 < kOfB t₀ * (1 - kOfB t₀ ^ 2) := mul_pos hk₀.1 h3
    rw [hd_def]
    have : 0 < ellipticE (kOfB t₀) - (1 - kOfB t₀ ^ 2) * ellipticK (kOfB t₀) := by linarith
    positivity
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hstrict : HasStrictDerivAt (fun k => 2 * ellipticK k) d (kOfB t₀) :=
    hf.hasStrictDerivAt hd hn
  have hF := (hstrict.hasStrictFDerivAt_equiv hdpos.ne').hasFDerivAt
  have hg := hf.to_localInverse hF hn
  have hgk := hf.localInverse_apply_image hF hn
  have hright := (hf.hasStrictFDerivAt hF hn).eventually_right_inverse
  simp only [hkt₀] at hg hgk hright
  have hgmem : ∀ᶠ y in 𝓝 t₀, hf.localInverse hF hn y ∈ Set.Ioo (0 : ℝ) 1 := by
    have hc := hg.continuousAt
    rw [← hgk] at hU
    exact hc.preimage_mem_nhds hU
  have heq : kOfB =ᶠ[𝓝 t₀] hf.localInverse hF hn := by
    filter_upwards [hright, hgmem] with y h1 h2
    exact huniq y _ h2 h1
  exact (hg.congr_of_eventuallyEq heq).contDiffWithinAt

end EinsteinSmallDiameter.AHClassical
