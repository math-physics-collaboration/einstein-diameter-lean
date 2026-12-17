import EinsteinSmallDiameter.Existence.HolderBall

open Metric Set
open scoped NNReal ENNReal ContDiff

namespace EinsteinSmallDiameter
namespace Existence
namespace AtlasPartsAux4

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem apa4_lip {f : V → W} {P K : Set V} (hP : IsOpen P) (hf : ContDiffOn ℝ 1 f P)
    (hK : IsCompact K) (hKP : K ⊆ P) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  have hloc : LocallyLipschitzOn K f := by
    intro x hx
    obtain ⟨L, t, ht, hl⟩ := (hf.contDiffAt (hP.mem_nhds (hKP hx))).exists_lipschitzOnWith
    exact ⟨L, t, nhdsWithin_le_nhds ht, hl⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨L, L.2, fun x hx y hy => ?_⟩
  have := hL.dist_le_mul x hx y hy
  simpa [dist_eq_norm] using this

theorem apa4_bdd {U : Type*} [NormedAddCommGroup U] {f : V → U} {K : Set V}
    (hf : ContinuousOn f K) (hK : IsCompact K) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

/-- Jets of a composition. -/
theorem apa4_jets {Θ : V → W} {P : Set V} (hP : IsOpen P) (hΘ : ContDiffOn ℝ 3 Θ P)
    {s : Set E} (hs : IsOpen s) {a : E → V} (ha : ContDiffOn ℝ 2 a s) (hmem : ∀ y ∈ s, a y ∈ P)
    {x : E} (hx : x ∈ s) :
    (∀ y ∈ s, HasFDerivAt (fun z => Θ (a z)) ((fderiv ℝ Θ (a y)).comp (fderiv ℝ a y)) y) ∧
    HasFDerivAt (fun y => fderiv ℝ (fun z => Θ (a z)) y)
      ((ContinuousLinearMap.compL ℝ E V W (fderiv ℝ Θ (a x))).comp (fderiv ℝ (fderiv ℝ a) x) +
        ((ContinuousLinearMap.compL ℝ E V W).flip (fderiv ℝ a x)).comp
          ((fderiv ℝ (fderiv ℝ Θ) (a x)).comp (fderiv ℝ a x))) x := by
  have hT1 : ContDiffOn ℝ 2 (fderiv ℝ Θ) P := hΘ.fderiv_of_isOpen hP (by norm_num)
  have hT2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ Θ)) P := hT1.fderiv_of_isOpen hP (by norm_num)
  have hΘd : ∀ v ∈ P, HasFDerivAt Θ (fderiv ℝ Θ v) v := fun v hv =>
    ((hΘ.contDiffAt (hP.mem_nhds hv)).differentiableAt (by norm_num)).hasFDerivAt
  have hT1d : ∀ v ∈ P, HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) v) v := fun v hv =>
    ((hT1.contDiffAt (hP.mem_nhds hv)).differentiableAt (by norm_num)).hasFDerivAt
  have had : ∀ y ∈ s, HasFDerivAt a (fderiv ℝ a y) y := fun y hy =>
    ((ha.contDiffAt (hs.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
  have hga : ∀ y ∈ s, HasFDerivAt (fderiv ℝ a) (fderiv ℝ (fderiv ℝ a) y) y := by
    intro y hy
    have h1 : ContDiffAt ℝ 2 a y := ha.contDiffAt (hs.mem_nhds hy)
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ a) y := h1.fderiv_right (m := 1) (by norm_num)
    exact (h2.differentiableAt (by norm_num)).hasFDerivAt
  have hform0 : ∀ y ∈ s, HasFDerivAt (fun z => Θ (a z)) ((fderiv ℝ Θ (a y)).comp (fderiv ℝ a y)) y :=
    fun y hy => (hΘd _ (hmem y hy)).comp y (had y hy)
  have hform : ∀ y ∈ s, fderiv ℝ (fun z => Θ (a z)) y = (fderiv ℝ Θ (a y)).comp (fderiv ℝ a y) :=
    fun y hy => (hform0 y hy).fderiv
  refine ⟨hform0, ?_⟩
  have h1 : HasFDerivAt (fun y => (fderiv ℝ Θ (a y)))
      ((fderiv ℝ (fderiv ℝ Θ) (a x)).comp (fderiv ℝ a x)) x :=
    (hT1d _ (hmem x hx)).comp x (had x hx)
  have h2 := h1.clm_comp (hga x hx)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hx] with y hy using hform y hy

theorem apa4_op2 {E1 E2 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2]
    [NormedSpace ℝ E2] (Z : E1 →L[ℝ] E2 →L[ℝ] W) (u : E1) (v : E2) : ‖Z u v‖ ≤ ‖Z‖ * ‖u‖ * ‖v‖ := by
  calc ‖Z u v‖ ≤ ‖Z u‖ * ‖v‖ := (Z u).le_opNorm v
    _ ≤ (‖Z‖ * ‖u‖) * ‖v‖ := by gcongr; exact Z.le_opNorm u

theorem apa4_bound2 (Z : E →L[ℝ] E →L[ℝ] W) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u v, ‖Z u v‖ ≤ c * ‖u‖ * ‖v‖) : ‖Z‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have := h u v
  nlinarith [this]

theorem apa4_comp_diff {Θ : V → W} {P K : Set V} (hP : IsOpen P) (hΘ : ContDiffOn ℝ 3 Θ P)
    (hK : IsCompact K) (hKP : K ⊆ P) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Set E}, IsOpen s → ∀ {a b : E → V}, ContDiffOn ℝ 2 a s →
      ContDiffOn ℝ 2 b s → (∀ y ∈ s, a y ∈ K) → (∀ y ∈ s, b y ∈ K) →
      (∀ y ∈ s, ‖fderiv ℝ a y‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ a) y‖ ≤ B) →
      (∀ y ∈ s, ‖fderiv ℝ b y‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ b) y‖ ≤ B) → ∀ x ∈ s,
      ‖Θ (a x) - Θ (b x)‖ ≤ C * ‖a x - b x‖ ∧
      ‖fderiv ℝ (fun z => Θ (a z) - Θ (b z)) x‖ ≤
        C * (‖a x - b x‖ + ‖fderiv ℝ a x - fderiv ℝ b x‖) ∧
      ‖fderiv ℝ (fderiv ℝ (fun z => Θ (a z) - Θ (b z))) x‖ ≤
        C * (‖a x - b x‖ + ‖fderiv ℝ a x - fderiv ℝ b x‖ +
          ‖fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fderiv ℝ b) x‖) := by
  have hT1 : ContDiffOn ℝ 2 (fderiv ℝ Θ) P := hΘ.fderiv_of_isOpen hP (by norm_num)
  have hT2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ Θ)) P := hT1.fderiv_of_isOpen hP (by norm_num)
  obtain ⟨L0, hL0, hl0⟩ := apa4_lip hP (hΘ.of_le (by norm_num)) hK hKP
  obtain ⟨L1, hL1, hl1⟩ := apa4_lip hP (hT1.of_le (by norm_num)) hK hKP
  obtain ⟨L2, hL2, hl2⟩ := apa4_lip hP hT2 hK hKP
  obtain ⟨M1, hM1, hm1⟩ := apa4_bdd ((hT1.continuousOn).mono hKP) hK
  obtain ⟨M2, hM2, hm2⟩ := apa4_bdd ((hT2.continuousOn).mono hKP) hK
  set B' := max B 0 with hB'
  have hB0 : 0 ≤ B' := le_max_right _ _
  refine ⟨L0 + 3 * (L1 * B' + M1) + L2 * B' ^ 2 + 2 * M2 * B', by positivity, ?_⟩
  intro s hs a b ha hb haK hbK hBa hBb x hx
  obtain ⟨hfa, hXa⟩ := apa4_jets hP hΘ hs ha (fun y hy => hKP (haK y hy)) hx
  obtain ⟨hfb, hXb⟩ := apa4_jets hP hΘ hs hb (fun y hy => hKP (hbK y hy)) hx
  have hax := haK x hx
  have hbx := hbK x hx
  set a0 := a x
  set b0 := b x
  have hBa1 : ‖fderiv ℝ a x‖ ≤ B' := (hBa x hx).1.trans (le_max_left _ _)
  have hBa2 : ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ B' := (hBa x hx).2.trans (le_max_left _ _)
  have hBb1 : ‖fderiv ℝ b x‖ ≤ B' := (hBb x hx).1.trans (le_max_left _ _)
  have hBb2 : ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ B' := (hBb x hx).2.trans (le_max_left _ _)
  set d0 := ‖a0 - b0‖ with hd0
  set d1 := ‖fderiv ℝ a x - fderiv ℝ b x‖ with hd1
  set d2 := ‖fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fderiv ℝ b) x‖ with hd2
  have hd0n : 0 ≤ d0 := norm_nonneg _
  have hd1n : 0 ≤ d1 := norm_nonneg _
  have hd2n : 0 ≤ d2 := by rw [hd2]; positivity
  have e0 : ‖Θ a0 - Θ b0‖ ≤ L0 * d0 := hl0 _ hax _ hbx
  have e1' : ‖fderiv ℝ Θ a0 - fderiv ℝ Θ b0‖ ≤ L1 * d0 := hl1 _ hax _ hbx
  have e2' : ‖fderiv ℝ (fderiv ℝ Θ) a0 - fderiv ℝ (fderiv ℝ Θ) b0‖ ≤ L2 * d0 := hl2 _ hax _ hbx
  have hM1b : ‖fderiv ℝ Θ b0‖ ≤ M1 := hm1 _ hbx
  have hM2b : ‖fderiv ℝ (fderiv ℝ Θ) b0‖ ≤ M2 := hm2 _ hbx
  have hdf : fderiv ℝ (fun z => Θ (a z) - Θ (b z)) =ᶠ[nhds x]
      fun y => fderiv ℝ (fun z => Θ (a z)) y - fderiv ℝ (fun z => Θ (b z)) y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    have hsub : HasFDerivAt (fun z => Θ (a z) - Θ (b z))
        ((fderiv ℝ Θ (a y)).comp (fderiv ℝ a y) - (fderiv ℝ Θ (b y)).comp (fderiv ℝ b y)) y :=
      (hfa y hy).sub (hfb y hy)
    rw [hsub.fderiv, (hfa y hy).fderiv, (hfb y hy).fderiv]
  have hCL : L0 ≤ L0 + 3 * (L1 * B' + M1) + L2 * B' ^ 2 + 2 * M2 * B' := by
    have : 0 ≤ 3 * (L1 * B' + M1) + L2 * B' ^ 2 + 2 * M2 * B' := by positivity
    linarith
  refine ⟨e0.trans (mul_le_mul_of_nonneg_right hCL hd0n), ?_, ?_⟩
  · -- first derivative
    have h1 : fderiv ℝ (fun z => Θ (a z) - Θ (b z)) x =
        (fderiv ℝ Θ a0).comp (fderiv ℝ a x) - (fderiv ℝ Θ b0).comp (fderiv ℝ b x) := by
      have hsub : HasFDerivAt (fun z => Θ (a z) - Θ (b z))
          ((fderiv ℝ Θ (a x)).comp (fderiv ℝ a x) - (fderiv ℝ Θ (b x)).comp (fderiv ℝ b x)) x :=
        (hfa x hx).sub (hfb x hx)
      exact hsub.fderiv
    rw [h1]
    have h2 : (fderiv ℝ Θ a0).comp (fderiv ℝ a x) - (fderiv ℝ Θ b0).comp (fderiv ℝ b x) =
        (fderiv ℝ Θ a0 - fderiv ℝ Θ b0).comp (fderiv ℝ a x) +
          (fderiv ℝ Θ b0).comp (fderiv ℝ a x - fderiv ℝ b x) := by
      ext v; simp
    rw [h2]
    calc _ ≤ ‖(fderiv ℝ Θ a0 - fderiv ℝ Θ b0).comp (fderiv ℝ a x)‖ +
          ‖(fderiv ℝ Θ b0).comp (fderiv ℝ a x - fderiv ℝ b x)‖ := norm_add_le _ _
      _ ≤ (‖fderiv ℝ Θ a0 - fderiv ℝ Θ b0‖ * ‖fderiv ℝ a x‖) +
          ‖fderiv ℝ Θ b0‖ * ‖fderiv ℝ a x - fderiv ℝ b x‖ := by
          gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (L1 * d0) * B' + M1 * d1 := by gcongr
      _ ≤ _ := by
          have : 0 ≤ L0 * (d0 + d1) + 2 * L1 * B' * d0 + 3 * L1 * B' * d1 + 3 * M1 * d0 + 2 * M1 * d1 +
            L2 * B' ^ 2 * (d0 + d1) + 2 * M2 * B' * (d0 + d1) := by positivity
          nlinarith [this]
  · have h3 : fderiv ℝ (fderiv ℝ (fun z => Θ (a z) - Θ (b z))) x =
        (((ContinuousLinearMap.compL ℝ E V W (fderiv ℝ Θ a0)).comp (fderiv ℝ (fderiv ℝ a) x) +
        ((ContinuousLinearMap.compL ℝ E V W).flip (fderiv ℝ a x)).comp
          ((fderiv ℝ (fderiv ℝ Θ) a0).comp (fderiv ℝ a x))) -
        ((ContinuousLinearMap.compL ℝ E V W (fderiv ℝ Θ b0)).comp (fderiv ℝ (fderiv ℝ b) x) +
        ((ContinuousLinearMap.compL ℝ E V W).flip (fderiv ℝ b x)).comp
          ((fderiv ℝ (fderiv ℝ Θ) b0).comp (fderiv ℝ b x)))) := by
      rw [hdf.fderiv_eq]
      exact (hXa.sub hXb).fderiv
    rw [h3]
    set c3 := (L1 * B' * d0 + M1 * d2) + (L2 * B' ^ 2 * d0 + 2 * M2 * B' * d1) with hc3
    have hc3n : 0 ≤ c3 := by rw [hc3]; positivity
    refine le_trans (apa4_bound2 _ hc3n fun u v => ?_) ?_
    · simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
      have e : (fderiv ℝ Θ a0) (fderiv ℝ (fderiv ℝ a) x u v) + (fderiv ℝ (fderiv ℝ Θ) a0) (fderiv ℝ a x u) (fderiv ℝ a x v) -
          ((fderiv ℝ Θ b0) (fderiv ℝ (fderiv ℝ b) x u v) + (fderiv ℝ (fderiv ℝ Θ) b0) (fderiv ℝ b x u) (fderiv ℝ b x v)) =
          (fderiv ℝ Θ a0 - fderiv ℝ Θ b0) (fderiv ℝ (fderiv ℝ a) x u v) +
          (fderiv ℝ Θ b0) ((fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fderiv ℝ b) x) u v) +
          ((fderiv ℝ (fderiv ℝ Θ) a0 - fderiv ℝ (fderiv ℝ Θ) b0) (fderiv ℝ a x u) (fderiv ℝ a x v) +
          (fderiv ℝ (fderiv ℝ Θ) b0) ((fderiv ℝ a x - fderiv ℝ b x) u) (fderiv ℝ a x v) +
          (fderiv ℝ (fderiv ℝ Θ) b0) (fderiv ℝ b x u) ((fderiv ℝ a x - fderiv ℝ b x) v)) := by
        simp only [ContinuousLinearMap.sub_apply, map_sub]; abel
      rw [e]
      have t1 : ‖(fderiv ℝ Θ a0 - fderiv ℝ Θ b0) (fderiv ℝ (fderiv ℝ a) x u v)‖ ≤ L1 * d0 * (B' * ‖u‖ * ‖v‖) := by
        refine ((fderiv ℝ Θ a0 - fderiv ℝ Θ b0).le_opNorm _).trans ?_
        have := apa4_op2 (fderiv ℝ (fderiv ℝ a) x) u v
        calc _ ≤ (L1 * d0) * (‖fderiv ℝ (fderiv ℝ a) x‖ * ‖u‖ * ‖v‖) := by gcongr
          _ ≤ _ := by gcongr
      have t2 : ‖(fderiv ℝ Θ b0) ((fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fderiv ℝ b) x) u v)‖ ≤ M1 * (d2 * ‖u‖ * ‖v‖) := by
        refine ((fderiv ℝ Θ b0).le_opNorm _).trans ?_
        have := apa4_op2 (fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fderiv ℝ b) x) u v
        calc _ ≤ M1 * (‖fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fderiv ℝ b) x‖ * ‖u‖ * ‖v‖) := by gcongr
          _ = _ := by rw [hd2]
      have t3 : ‖(fderiv ℝ (fderiv ℝ Θ) a0 - fderiv ℝ (fderiv ℝ Θ) b0) (fderiv ℝ a x u) (fderiv ℝ a x v)‖ ≤
          L2 * d0 * (B' ^ 2 * ‖u‖ * ‖v‖) := by
        refine (apa4_op2 _ _ _).trans ?_
        have hu : ‖fderiv ℝ a x u‖ ≤ B' * ‖u‖ := ((fderiv ℝ a x).le_opNorm u).trans (by gcongr)
        have hv : ‖fderiv ℝ a x v‖ ≤ B' * ‖v‖ := ((fderiv ℝ a x).le_opNorm v).trans (by gcongr)
        calc _ ≤ (L2 * d0) * (B' * ‖u‖) * (B' * ‖v‖) := by gcongr
          _ = _ := by ring
      have t4 : ‖(fderiv ℝ (fderiv ℝ Θ) b0) ((fderiv ℝ a x - fderiv ℝ b x) u) (fderiv ℝ a x v)‖ ≤
          M2 * d1 * ‖u‖ * (B' * ‖v‖) := by
        refine (apa4_op2 _ _ _).trans ?_
        have hu : ‖(fderiv ℝ a x - fderiv ℝ b x) u‖ ≤ d1 * ‖u‖ := by
          rw [hd1]; exact ContinuousLinearMap.le_opNorm _ _
        have hv : ‖fderiv ℝ a x v‖ ≤ B' * ‖v‖ := ((fderiv ℝ a x).le_opNorm v).trans (by gcongr)
        calc _ ≤ M2 * (d1 * ‖u‖) * (B' * ‖v‖) := by gcongr
          _ = _ := by ring
      have t5 : ‖(fderiv ℝ (fderiv ℝ Θ) b0) (fderiv ℝ b x u) ((fderiv ℝ a x - fderiv ℝ b x) v)‖ ≤
          M2 * (B' * ‖u‖) * (d1 * ‖v‖) := by
        refine (apa4_op2 _ _ _).trans ?_
        have hv : ‖(fderiv ℝ a x - fderiv ℝ b x) v‖ ≤ d1 * ‖v‖ := by
          rw [hd1]; exact ContinuousLinearMap.le_opNorm _ _
        have hu : ‖fderiv ℝ b x u‖ ≤ B' * ‖u‖ := ((fderiv ℝ b x).le_opNorm u).trans (by gcongr)
        calc _ ≤ M2 * (B' * ‖u‖) * (d1 * ‖v‖) := by gcongr
          _ = _ := by ring
      calc _ ≤ ‖(fderiv ℝ Θ a0 - fderiv ℝ Θ b0) (fderiv ℝ (fderiv ℝ a) x u v)‖ +
          ‖(fderiv ℝ Θ b0) ((fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fderiv ℝ b) x) u v)‖ +
          (‖(fderiv ℝ (fderiv ℝ Θ) a0 - fderiv ℝ (fderiv ℝ Θ) b0) (fderiv ℝ a x u) (fderiv ℝ a x v)‖ +
          ‖(fderiv ℝ (fderiv ℝ Θ) b0) ((fderiv ℝ a x - fderiv ℝ b x) u) (fderiv ℝ a x v)‖ +
          ‖(fderiv ℝ (fderiv ℝ Θ) b0) (fderiv ℝ b x u) ((fderiv ℝ a x - fderiv ℝ b x) v)‖) := by
            exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add₃_le))
        _ ≤ _ := by rw [hc3]; nlinarith [t1, t2, t3, t4, t5]
    · have : 0 ≤ L0 * (d0 + d1 + d2) + L1 * B' * (2 * d0 + 3 * d1 + 3 * d2) +
          M1 * (3 * d0 + 3 * d1 + 2 * d2) + L2 * B' ^ 2 * (d1 + d2) + 2 * M2 * B' * (d0 + d2) := by
        positivity
      rw [hc3]
      nlinarith [this]

theorem apa4_it1 (f : E7 → W) (x : E7) : ‖iteratedFDeriv ℝ 1 f x‖ = ‖fderiv ℝ f x‖ := by
  rw [iteratedFDeriv_one_eq', LinearIsometryEquiv.norm_map]

theorem apa4_it2 (f : E7 → W) (x : E7) : ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 1)
  rw [iteratedFDeriv_one_eq', LinearIsometryEquiv.norm_map] at h
  exact h.symm

theorem apa4_it_le (k : ℕ) (α : ℝ≥0) {s : Set E7} (f : E7 → W) {j : ℕ} (hj : j ≤ k) {x : E7}
    (hx : x ∈ s) : ‖iteratedFDeriv ℝ j f x‖ₑ ≤ holderENormOn k α s f := by
  unfold holderENormOn
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ⨆ y ∈ s, ‖iteratedFDeriv ℝ j f y‖ₑ)
    (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  exact le_iSup₂ (f := fun y _ => ‖iteratedFDeriv ℝ j f y‖ₑ) x hx

theorem apa4_holder_le {s : Set E7} (G : E7 → W) {m : ℝ} (hm : 0 ≤ m)
    (h0 : ∀ x ∈ s, ‖G x‖ ≤ m) (h1 : ∀ x ∈ s, ‖fderiv ℝ G x‖ ≤ m)
    (h2 : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ m) :
    holderENormOn 2 0 s G ≤ ENNReal.ofReal (5 * m) := by
  have e : ∀ j, j ≤ 2 → ∀ x ∈ s, ‖iteratedFDeriv ℝ j G x‖ₑ ≤ ENNReal.ofReal m := by
    intro j hj x hx
    rw [← ofReal_norm_eq_enorm]
    apply ENNReal.ofReal_le_ofReal
    interval_cases j
    · rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map]; exact h0 x hx
    · rw [apa4_it1]; exact h1 x hx
    · rw [apa4_it2]; exact h2 x hx
  have hS : ∀ j, j ≤ 2 → (⨆ x ∈ s, ‖iteratedFDeriv ℝ j G x‖ₑ) ≤ ENNReal.ofReal m :=
    fun j hj => iSup₂_le fun x hx => e j hj x hx
  unfold holderENormOn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hH : eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ 2 G)) ≤ 2 * ENNReal.ofReal m := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
    calc edist (iteratedFDeriv ℝ 2 G x) (iteratedFDeriv ℝ 2 G y)
        ≤ ‖iteratedFDeriv ℝ 2 G x‖ₑ + ‖iteratedFDeriv ℝ 2 G y‖ₑ := by
          rw [edist_eq_enorm_sub]; exact enorm_sub_le
      _ ≤ ENNReal.ofReal m + ENNReal.ofReal m := add_le_add (e 2 le_rfl x hx) (e 2 le_rfl y hy)
      _ = 2 * ENNReal.ofReal m := by rw [two_mul]
  calc _ ≤ ENNReal.ofReal m + ENNReal.ofReal m + ENNReal.ofReal m + 2 * ENNReal.ofReal m := by
        gcongr
        · exact hS 0 (by norm_num)
        · exact hS 1 (by norm_num)
        · exact hS 2 (by norm_num)
    _ = ENNReal.ofReal (5 * m) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        have : (ENNReal.ofReal 5) = 5 := by simp
        rw [this]; ring

theorem apa4_diff_jets {s : Set E} (hs : IsOpen s) {a b : E → V} (ha : ContDiffOn ℝ 2 a s)
    (hb : ContDiffOn ℝ 2 b s) {x : E} (hx : x ∈ s) :
    fderiv ℝ (fun z => a z - b z) x = fderiv ℝ a x - fderiv ℝ b x ∧
    fderiv ℝ (fderiv ℝ (fun z => a z - b z)) x = fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fderiv ℝ b) x := by
  have had : ∀ y ∈ s, HasFDerivAt a (fderiv ℝ a y) y := fun y hy =>
    ((ha.contDiffAt (hs.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
  have hbd : ∀ y ∈ s, HasFDerivAt b (fderiv ℝ b y) y := fun y hy =>
    ((hb.contDiffAt (hs.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
  have hga : HasFDerivAt (fderiv ℝ a) (fderiv ℝ (fderiv ℝ a) x) x := by
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ a) x := (ha.contDiffAt (hs.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
    exact (h2.differentiableAt (by norm_num)).hasFDerivAt
  have hgb : HasFDerivAt (fderiv ℝ b) (fderiv ℝ (fderiv ℝ b) x) x := by
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ b) x := (hb.contDiffAt (hs.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
    exact (h2.differentiableAt (by norm_num)).hasFDerivAt
  have hsub : ∀ y ∈ s, fderiv ℝ (fun z => a z - b z) y = fderiv ℝ a y - fderiv ℝ b y := fun y hy =>
    ((had y hy).sub (hbd y hy)).fderiv
  refine ⟨hsub x hx, ?_⟩
  have : fderiv ℝ (fun z => a z - b z) =ᶠ[nhds x] fun y => fderiv ℝ a y - fderiv ℝ b y := by
    filter_upwards [hs.mem_nhds hx] with y hy using hsub y hy
  rw [this.fderiv_eq]
  exact (hga.sub hgb).fderiv

theorem apa4_holder_comp {Θ : V → W} {P K : Set V} (hP : IsOpen P) (hΘ : ContDiffOn ℝ 3 Θ P)
    (hK : IsCompact K) (hKP : K ⊆ P) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : Set E7}, IsOpen s → ∀ {a b : E7 → V}, ContDiffOn ℝ 2 a s →
      ContDiffOn ℝ 2 b s → (∀ y ∈ s, a y ∈ K) → (∀ y ∈ s, b y ∈ K) →
      (∀ y ∈ s, ‖fderiv ℝ a y‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ a) y‖ ≤ B) →
      (∀ y ∈ s, ‖fderiv ℝ b y‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ b) y‖ ≤ B) →
      holderENormOn 2 0 s (fun x => Θ (a x) - Θ (b x)) ≤
        ENNReal.ofReal C * holderENormOn 2 0 s (fun x => a x - b x) := by
  obtain ⟨C0, hC0, hC⟩ := apa4_comp_diff (E := E7) hP hΘ hK hKP B
  refine ⟨15 * (C0 + 1), by positivity, ?_⟩
  intro s hs a b ha hb haK hbK hBa hBb
  set D := holderENormOn 2 0 s (fun x => a x - b x) with hDdef
  by_cases hD : D = ⊤
  · rw [hD, ENNReal.mul_top (by simp; positivity)]; exact le_top
  have hDe : D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
  set d := D.toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdn : ∀ {U : Type _} [NormedAddCommGroup U] (v : U), ‖v‖ₑ ≤ D → ‖v‖ ≤ d := by
    intro U _ v h
    rw [hDe] at h
    rwa [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hd0] at h
  have hjet : ∀ x ∈ s, ‖a x - b x‖ ≤ d ∧ ‖fderiv ℝ a x - fderiv ℝ b x‖ ≤ d ∧
      ‖fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fderiv ℝ b) x‖ ≤ d := by
    intro x hx
    obtain ⟨j1, j2⟩ := apa4_diff_jets hs ha hb hx
    refine ⟨?_, ?_, ?_⟩
    · have := hdn _ ((apa4_it_le 2 0 (fun x => a x - b x) (j := 0) (by norm_num) hx))
      simpa [iteratedFDeriv_zero_eq_comp] using this
    · have := hdn _ ((apa4_it_le 2 0 (fun x => a x - b x) (j := 1) (by norm_num) hx))
      rwa [apa4_it1, j1] at this
    · have := hdn _ ((apa4_it_le 2 0 (fun x => a x - b x) (j := 2) le_rfl hx))
      rwa [apa4_it2, j2] at this
  have hm : 0 ≤ 3 * C0 * d := by positivity
  have hfin := apa4_holder_le (s := s) (fun x => Θ (a x) - Θ (b x)) hm ?_ ?_ ?_
  · refine hfin.trans ?_
    rw [hDe]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg hC0 hd0, hd0]
  · intro x hx
    obtain ⟨h0, h1, h2⟩ := hC hs ha hb haK hbK hBa hBb x hx
    obtain ⟨j0, j1, j2⟩ := hjet x hx
    refine h0.trans ?_
    nlinarith [mul_nonneg hC0 hd0]
  · intro x hx
    obtain ⟨h0, h1, h2⟩ := hC hs ha hb haK hbK hBa hBb x hx
    obtain ⟨j0, j1, j2⟩ := hjet x hx
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add j0 j1) hC0
    nlinarith [mul_nonneg hC0 hd0]
  · intro x hx
    obtain ⟨h0, h1, h2⟩ := hC hs ha hb haK hbK hBa hBb x hx
    obtain ⟨j0, j1, j2⟩ := hjet x hx
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add j0 j1) j2) hC0
    nlinarith [mul_nonneg hC0 hd0]

/-- Version of `apa4_holder_comp` with the `C²` bounds of `a, b` stated through `iteratedFDeriv`
(this avoids norms on `E7 →L E7 →L Alt 3`). -/
theorem apa4_holder_comp' {Θ : V → W} {P K : Set V} (hP : IsOpen P) (hΘ : ContDiffOn ℝ 3 Θ P)
    (hK : IsCompact K) (hKP : K ⊆ P) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : Set E7}, IsOpen s → ∀ {a b : E7 → V}, ContDiffOn ℝ 2 a s →
      ContDiffOn ℝ 2 b s → (∀ y ∈ s, a y ∈ K) → (∀ y ∈ s, b y ∈ K) →
      (∀ y ∈ s, ‖iteratedFDeriv ℝ 1 a y‖ₑ ≤ ENNReal.ofReal B ∧
        ‖iteratedFDeriv ℝ 2 a y‖ₑ ≤ ENNReal.ofReal B) →
      (∀ y ∈ s, ‖iteratedFDeriv ℝ 1 b y‖ₑ ≤ ENNReal.ofReal B ∧
        ‖iteratedFDeriv ℝ 2 b y‖ₑ ≤ ENNReal.ofReal B) →
      holderENormOn 2 0 s (fun x => Θ (a x) - Θ (b x)) ≤
        ENNReal.ofReal C * holderENormOn 2 0 s (fun x => a x - b x) := by
  obtain ⟨C, hC, h⟩ := apa4_holder_comp hP hΘ hK hKP B
  refine ⟨C, hC, fun {s} hs {a b} ha hb haK hbK hBa hBb => h hs ha hb haK hbK ?_ ?_⟩
  · intro y hy
    obtain ⟨h1, h2⟩ := hBa y hy
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hB, apa4_it1] at h1
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hB, apa4_it2] at h2
    exact ⟨h1, h2⟩
  · intro y hy
    obtain ⟨h1, h2⟩ := hBb y hy
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hB, apa4_it1] at h1
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hB, apa4_it2] at h2
    exact ⟨h1, h2⟩

/-- On a ball of radius `≤ 1`, the Hölder norm of exponent `0` is at most twice that of exponent `α ≤ 1`. -/
theorem apa4_holder0_le {α : ℝ≥0} (hα : α ≤ 1) {c : E7} {r : ℝ} (hr : r ≤ 1) (k : ℕ) (f : E7 → W) :
    holderENormOn k 0 (ball c r) f ≤ 2 * holderENormOn k α (ball c r) f := by
  have hH : eHolderNorm 0 ((ball c r).domRestrict (iteratedFDeriv ℝ k f)) ≤
      2 * eHolderNorm α ((ball c r).domRestrict (iteratedFDeriv ℝ k f)) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    have h1 := edist_le_holder_domRestrict (α := α) (s := ball c r) (iteratedFDeriv ℝ k f) hx hy
    have hd : edist x y ≤ 2 := by
      rw [edist_dist]
      have : dist x y ≤ 2 := by
        have := dist_triangle_right x y c
        have h3 : dist x c < r := hx
        have h4 : dist y c < r := hy
        linarith
      calc ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal this
        _ = 2 := by simp
    have h2 : edist x y ^ (α : ℝ) ≤ 2 := by
      calc edist x y ^ (α : ℝ) ≤ 2 ^ (α : ℝ) := ENNReal.rpow_le_rpow hd (by positivity)
        _ ≤ 2 ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hα)
        _ = 2 := ENNReal.rpow_one 2
    simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
    calc _ ≤ _ := h1
      _ ≤ eHolderNorm α ((ball c r).domRestrict (iteratedFDeriv ℝ k f)) * 2 := by gcongr
      _ = _ := mul_comm _ _
  unfold holderENormOn
  calc _ ≤ (∑ j ∈ Finset.range (k + 1), ⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ j f x‖ₑ) +
        2 * eHolderNorm α ((ball c r).domRestrict (iteratedFDeriv ℝ k f)) := by gcongr
    _ ≤ 2 * (∑ j ∈ Finset.range (k + 1), ⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ j f x‖ₑ) +
        2 * eHolderNorm α ((ball c r).domRestrict (iteratedFDeriv ℝ k f)) := by
        gcongr; exact le_mul_of_one_le_left zero_le (by norm_num)
    _ = _ := by rw [mul_add]

end AtlasPartsAux4
end Existence
end EinsteinSmallDiameter
