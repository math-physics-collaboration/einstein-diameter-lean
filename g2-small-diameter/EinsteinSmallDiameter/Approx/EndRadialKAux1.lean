import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux5
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds


/-!
# `endRadialK_framed_jets`: frame jets of the radial homotopy operator `K` (L4 extgamma, K2)

Proof of K2 of `ExtGammaLeaves.lean` as `endRadialK_framed_jets_X5` (`C_j = j + 1`): `nxFramed` commutes with `K`
(`nxFramed_endRadialK`); the slices `x ↦ (ι_{(0,x₂)} om(x₁, s x₂))∘m_s` have derivatives bounded by
`‖D^i om‖ ‖x₂‖ + i ‖D^{i-1} om‖` (`norm_iter_vs_le`, Leibniz with the linear slot); differentiation under `∫₀¹` after a
cut-off in `(s, x)` (`iteratedFDeriv_integral_slice`, `core_jets_aux`).
-/

open scoped ContDiff Manifold ENNReal Interval
open Filter Metric Set TauCeti

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil AHEndModel Models
open EndDefs

namespace EndRadialKAux

section Generic
variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_iter_clm_succ_succ (L : D →L[ℝ] F) (m : ℕ) (x : D) : ‖iteratedFDeriv ℝ (m + 2) L x‖ = 0 := by
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := (L : D → F)) (x := x) (n := m + 1)
  have e : fderiv ℝ (L : D → F) = fun _ => L := by
    funext y; exact L.fderiv
  rw [e, iteratedFDeriv_succ_const] at h
  simpa using h.symm

theorem norm_iter_clm_one (L : D →L[ℝ] F) (x : D) : ‖iteratedFDeriv ℝ 1 L x‖ ≤ ‖L‖ := by
  rw [norm_iteratedFDeriv_one, L.fderiv]

theorem norm_iteratedFDeriv_bil_clm {B : E →L[ℝ] F →L[ℝ] G} (hB : ∀ e f, ‖B e f‖ ≤ ‖e‖ * ‖f‖)
    {f : D → E} (Lg : D →L[ℝ] F) {s : Set D} (hs : IsOpen s) {N : ℕ} (hf : ContDiffOn ℝ N f s) {x : D}
    (hx : x ∈ s) {n : ℕ} (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (fun y => B (f y) (Lg y)) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖ * ‖Lg x‖ + n * ‖iteratedFDeriv ℝ (n - 1) f x‖ * ‖Lg‖ := by
  have hB1 : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    simpa using hB e w
  have hmain := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear B hf
    (Lg.contDiff.contDiffOn (n := (N : WithTop ℕ∞))) hs.uniqueDiffOn hx (by exact_mod_cast hn)
  have eG : ∀ (i : ℕ) (h : D → G), iteratedFDerivWithin ℝ i h s x = iteratedFDeriv ℝ i h x :=
    fun i h => iteratedFDerivWithin_of_isOpen i hs hx
  have eE : ∀ (i : ℕ) (h : D → E), iteratedFDerivWithin ℝ i h s x = iteratedFDeriv ℝ i h x :=
    fun i h => iteratedFDerivWithin_of_isOpen i hs hx
  have eF : ∀ (i : ℕ) (h : D → F), iteratedFDerivWithin ℝ i h s x = iteratedFDeriv ℝ i h x :=
    fun i h => iteratedFDerivWithin_of_isOpen i hs hx
  simp only [eG, eE, eF] at hmain
  refine hmain.trans ?_
  refine (mul_le_of_le_one_left (by positivity) hB1).trans ?_
  rcases n with _ | m
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hz : ∑ i ∈ Finset.range m, ((m + 1).choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (m + 1 - i) (fun y => Lg y) x‖ = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      obtain ⟨t, ht⟩ : ∃ t, m + 1 - i = t + 2 := ⟨m - 1 - i, by omega⟩
      rw [ht]
      have := norm_iter_clm_succ_succ Lg t x
      rw [this]; simp
    rw [hz]
    have h1 := norm_iter_clm_one Lg x
    have e1 : ‖iteratedFDeriv ℝ (m + 1 - m) (⇑Lg) x‖ ≤ ‖Lg‖ := by
      have : m + 1 - m = 1 := by omega
      rw [this]; exact h1
    have e2 : ‖iteratedFDeriv ℝ (m + 1 - (m + 1)) (⇑Lg) x‖ = ‖Lg x‖ := by
      have : m + 1 - (m + 1) = 0 := by omega
      rw [this]; simp
    have e3 : m + 1 - 1 = m := by omega
    simp only [Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_one, one_mul, zero_add, Nat.cast_add]
    rw [e2, e3]
    have := norm_nonneg (iteratedFDeriv ℝ m f x)
    nlinarith [mul_le_mul_of_nonneg_left e1 (by positivity : (0:ℝ) ≤ ((m:ℝ) + 1) * ‖iteratedFDeriv ℝ m f x‖)]

end Generic

/-- `α ↦ α∘m_s` as a continuous linear map. -/
noncomputable def Cs (k : ℕ) (s : ℝ) : (NX [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin k]→L[ℝ] ℝ) :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (mDil s)

theorem isBLM_curry (k : ℕ) : IsBoundedBilinearMap ℝ
    (fun p : (NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) × NX => p.1.curryLeft p.2) where
  add_left α₁ α₂ w := by
    ext v; simp
  smul_left c α w := by
    ext v; simp
  add_right α w₁ w₂ := by
    ext v; simp
  smul_right c α w := by
    ext v; simp
  bound := ⟨1, one_pos, fun α w => by
    rw [one_mul]
    calc ‖α.curryLeft w‖ ≤ ‖α.curryLeft‖ * ‖w‖ := α.curryLeft.le_opNorm w
      _ = ‖α‖ * ‖w‖ := by rw [ContinuousAlternatingMap.norm_curryLeft]⟩

/-- bilinear integrand of `K`: `(α, w) ↦ (ι_w α)∘m_s`. -/
noncomputable def Bs (k : ℕ) (s : ℝ) :
    (NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] NX →L[ℝ] (NX [⋀^Fin k]→L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ NX (NX [⋀^Fin k]→L[ℝ] ℝ) (NX [⋀^Fin k]→L[ℝ] ℝ)) (Cs k s)).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := NX) (F := ℝ) (n := k)).toContinuousLinearMap

theorem Bs_apply (k : ℕ) (s : ℝ) (α : NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (w : NX) :
    Bs k s α w = (α.curryLeft w).compContinuousLinearMap (mDil s) := rfl

theorem mDil_apply (s : ℝ) (x : NX) : mDil s x = (x.1, s • x.2) := by simp [mDil]; rfl

theorem norm_mDil_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ‖mDil s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [mDil_apply, Prod.norm_def, one_mul]
  refine max_le_max le_rfl ?_ |>.trans (le_of_eq rfl)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

theorem norm_Bs_apply_le {k : ℕ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (α : NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (w : NX) :
    ‖Bs k s α w‖ ≤ ‖α‖ * ‖w‖ := by
  rw [Bs_apply]
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hm := norm_mDil_le h0 h1
  calc ‖α.curryLeft w‖ * ‖mDil s‖ ^ k ≤ ‖α.curryLeft w‖ * 1 := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) hm
    _ = ‖α.curryLeft w‖ := mul_one _
    _ ≤ ‖α.curryLeft‖ * ‖w‖ := α.curryLeft.le_opNorm w
    _ = ‖α‖ * ‖w‖ := by rw [ContinuousAlternatingMap.norm_curryLeft]

/-- the linear map `x ↦ (0, x.2)` of `NX` -/
noncomputable def Lx : NX →L[ℝ] NX := (ContinuousLinearMap.inr ℝ E3 E3).comp (ContinuousLinearMap.snd ℝ E3 E3)

theorem Lx_apply (x : NX) : Lx x = (0, x.2) := rfl

theorem norm_Lx_apply (x : NX) : ‖Lx x‖ = ‖x.2‖ := by
  rw [Lx_apply, Prod.norm_def]; simp

theorem norm_Lx_le : ‖Lx‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [norm_Lx_apply, one_mul]
  exact (norm_snd_le v)

/-- the slice at time `s` of the integrand of `K`, as a function of the point -/
noncomputable def vs {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (s : ℝ) (x : NX) :
    NX [⋀^Fin k]→L[ℝ] ℝ :=
  Bs k s (om (mDil s x)) (Lx x)

theorem vs_eq {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (s : ℝ) (x : NX) :
    vs om s x = ((om (x.1, s • x.2)).curryLeft (0, x.2)).compContinuousLinearMap (mDil s) := by
  rw [vs, Bs_apply, mDil_apply, Lx_apply]

/-- bound on the derivatives of a slice (`D^i` of `x ↦ (ι_{(0,x₂)} om(x₁, s x₂))∘m_s`) -/
theorem norm_iter_vs_le {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) {r : ℝ} {j : ℕ}
    (hom : ContDiffOn ℝ j om {p : NX | ‖p.2‖ < r}) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {p : NX}
    (hp : ‖p.2‖ < r) {i : ℕ} (hi : i ≤ j) :
    ‖iteratedFDeriv ℝ i (vs om s) p‖ ≤
      ‖iteratedFDeriv ℝ i om (mDil s p)‖ * ‖p.2‖ + i * ‖iteratedFDeriv ℝ (i - 1) om (mDil s p)‖ := by
  have hopen : IsOpen (mDil s ⁻¹' {p : NX | ‖p.2‖ < r}) :=
    (isOpen_lt (continuous_snd.norm.comp (mDil s).continuous) continuous_const)
  have hmem : p ∈ mDil s ⁻¹' {p : NX | ‖p.2‖ < r} := by
    show ‖(mDil s p).2‖ < r
    rw [mDil_apply]
    show ‖s • p.2‖ < r
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hp
  have hopen0 : IsOpen {p : NX | ‖p.2‖ < r} := isOpen_lt (continuous_snd.norm) continuous_const
  have hf : ContDiffOn ℝ j (fun x => om (mDil s x)) (mDil s ⁻¹' {p : NX | ‖p.2‖ < r}) :=
    hom.comp (mDil s).contDiff.contDiffOn (fun x hx => hx)
  have hB := norm_iteratedFDeriv_bil_clm (B := Bs k s) (norm_Bs_apply_le h0 h1) (f := fun x => om (mDil s x))
    Lx hopen hf hmem hi
  have hD : ∀ l ≤ j, ‖iteratedFDeriv ℝ l (fun x => om (mDil s x)) p‖ ≤ ‖iteratedFDeriv ℝ l om (mDil s p)‖ := by
    intro l hl
    have h := (mDil s).iteratedFDerivWithin_comp_right (f := om) (s := {p : NX | ‖p.2‖ < r}) (i := l) hom
      hopen0.uniqueDiffOn hopen.uniqueDiffOn hmem (by exact_mod_cast hl)
    rw [iteratedFDerivWithin_of_isOpen _ hopen hmem, iteratedFDerivWithin_of_isOpen _ hopen0 (hmem : mDil s p ∈ _)] at h
    have e : (fun x => om (mDil s x)) = om ∘ mDil s := rfl
    rw [e, h]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_mDil_le h0 h1))
  have e : vs om s = fun x => Bs k s (om (mDil s x)) (Lx x) := rfl
  rw [e]
  refine hB.trans ?_
  have h2 := hD i hi
  have h3 : (i : ℝ) * ‖iteratedFDeriv ℝ (i - 1) (fun x => om (mDil s x)) p‖ * ‖Lx‖ ≤
      i * ‖iteratedFDeriv ℝ (i - 1) om (mDil s p)‖ := by
    have h4 := hD (i - 1) (le_trans (Nat.sub_le _ _) hi)
    have h5 := norm_Lx_le
    have : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
    calc (i : ℝ) * ‖iteratedFDeriv ℝ (i - 1) (fun x => om (mDil s x)) p‖ * ‖Lx‖
        ≤ i * ‖iteratedFDeriv ℝ (i - 1) om (mDil s p)‖ * 1 := by gcongr
      _ = _ := mul_one _
  rw [norm_Lx_apply] at *
  nlinarith [norm_nonneg p.2]


section Integral
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDeriv_slice {U : ℝ × E → F} {j : ℕ} (hU : ContDiff ℝ j U) {i : ℕ} (hi : i ≤ j) (s : ℝ) (x : E) :
    iteratedFDeriv ℝ i (fun y => U (s, y)) x =
      (iteratedFDeriv ℝ i U (s, x)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ E := by
  have hshift : ContDiff ℝ j fun p : ℝ × E => U (p + (s, 0)) := hU.comp (contDiff_id.add contDiff_const)
  have hcomp : (fun y => U (s, y)) = (fun p : ℝ × E => U (p + (s, 0))) ∘ ContinuousLinearMap.inr ℝ ℝ E := by
    funext y; simp
  rw [hcomp, (ContinuousLinearMap.inr ℝ ℝ E).iteratedFDeriv_comp_right hshift x (by exact_mod_cast hi),
    iteratedFDeriv_comp_add_right]
  simp

theorem norm_iteratedFDeriv_slice_le {U : ℝ × E → F} {j : ℕ} (hU : ContDiff ℝ j U) {i : ℕ} (hi : i ≤ j) (s : ℝ)
    (x : E) : ‖iteratedFDeriv ℝ i (fun y => U (s, y)) x‖ ≤ ‖iteratedFDeriv ℝ i U (s, x)‖ := by
  rw [iteratedFDeriv_slice hU hi]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)

variable [CompleteSpace F]

/-- derivatives under `∫₀¹` of a compactly supported `C^j` family -/
theorem iteratedFDeriv_integral_slice {U : ℝ × E → F} {j : ℕ} (hU : ContDiff ℝ j U) (hc : HasCompactSupport U)
    {i : ℕ} (hi : i ≤ j) :
    iteratedFDeriv ℝ i (fun x => ∫ s in (0 : ℝ)..1, U (s, x)) =
      fun x => ∫ s in (0 : ℝ)..1, iteratedFDeriv ℝ i (fun y => U (s, y)) x := by
  have hki {k : ℕ} (hk : k ≤ j) : (k : WithTop ℕ∞) ≤ j := by exact_mod_cast hk
  have hbd : ∀ k ≤ j, ∃ C, ∀ p, ‖iteratedFDeriv ℝ k U p‖ ≤ C := fun k hk =>
    (hU.continuous_iteratedFDeriv (hki hk)).norm.bddAbove_range_of_hasCompactSupport
      (hc.iteratedFDeriv k).norm |>.imp fun _ h p => h ⟨p, rfl⟩
  choose! C hC using hbd
  have hcont {k : ℕ} (hk : k ≤ j) (y : E) : Continuous fun s : ℝ => iteratedFDeriv ℝ k (fun y => U (s, y)) y := by
    simp_rw [iteratedFDeriv_slice hU hk]
    exact ((ContinuousMultilinearMap.compContinuousLinearMapL fun _ : Fin k => ContinuousLinearMap.inr ℝ ℝ E).continuous.comp
        ((hU.continuous_iteratedFDeriv (hki hk)).comp (continuous_id.prodMk continuous_const)))
  exact iteratedFDeriv_intervalIntegral (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (u := fun s y => U (s, y)) (N := j)
    (Filter.Eventually.of_forall fun s => hU.comp (contDiff_const.prodMk contDiff_id))
    (fun k hk y => (hcont hk y).aestronglyMeasurable)
    (bound := fun k _ => C k) (fun _ _ => intervalIntegrable_const)
    (fun k hk => Filter.Eventually.of_forall fun s y =>
      (norm_iteratedFDeriv_slice_le hU hk s y).trans (hC k hk _)) hi

end Integral

/-- gluing: a smooth cutoff times a function smooth on an open set containing the support of the cutoff -/
theorem contDiff_smul_of_tsupport {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {c : X → ℝ} {G : X → Y} {O : Set X} (hO : IsOpen O) {n : WithTop ℕ∞}
    (hc : ContDiff ℝ n c) (hG : ContDiffOn ℝ n G O) (hsupp : tsupport c ⊆ O) :
    ContDiff ℝ n (fun q => c q • G q) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q ∈ O
  · exact hc.contDiffAt.smul (hG.contDiffAt (hO.mem_nhds hq))
  · have : q ∉ tsupport c := fun h => hq (hsupp h)
    have h0 : c =ᶠ[nhds q] 0 := notMem_tsupport_iff_eventuallyEq.mp this
    refine (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp [hy]


theorem contDiff_mDil {n : WithTop ℕ∞} : ContDiff ℝ n (fun s : ℝ => mDil s) := by
  have e : (fun s : ℝ => mDil s) = fun s : ℝ =>
      (ContinuousLinearMap.id ℝ E3).prodMap (0 : E3 →L[ℝ] E3) + s • (0 : E3 →L[ℝ] E3).prodMap (ContinuousLinearMap.id ℝ E3) := by
    funext s; ext x <;> simp [mDil]
  rw [e]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

/-- joint smoothness of the integrand of `K` on the region where it makes sense -/
theorem contDiffOn_vs {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) {r : ℝ} {j : ℕ}
    (hom : ContDiffOn ℝ j om {p : NX | ‖p.2‖ < r}) :
    ContDiffOn ℝ j (fun q : ℝ × NX => vs om q.1 q.2) {q : ℝ × NX | ‖q.1 • q.2.2‖ < r} := by
  have hΦ : ContDiff ℝ j (fun q : ℝ × NX => ((q.2.1, q.1 • q.2.2) : NX)) :=
    (contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))
  have hf : ContDiffOn ℝ j (fun q : ℝ × NX => om (q.2.1, q.1 • q.2.2)) {q : ℝ × NX | ‖q.1 • q.2.2‖ < r} :=
    hom.comp hΦ.contDiffOn (fun q hq => hq)
  have hw : ContDiff ℝ j (fun q : ℝ × NX => Lx q.2) := Lx.contDiff.comp contDiff_snd
  have hcurr : ContDiffOn ℝ j (fun q : ℝ × NX => (om (q.2.1, q.1 • q.2.2)).curryLeft (Lx q.2))
      {q : ℝ × NX | ‖q.1 • q.2.2‖ < r} :=
    (isBLM_curry k).contDiff.comp_contDiffOn (hf.prodMk hw.contDiffOn)
  have hC : ContDiff ℝ j (fun q : ℝ × NX => Cs k q.1) :=
    (ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (E := NX) (F := NX) (G := ℝ)
      (ι := Fin k) j).comp (contDiff_mDil.comp contDiff_fst)
  exact hC.contDiffOn.clm_apply hcurr


/-- the cut-off integrand: `U (s, x) = χ₃(s) χ(x) vs om s x` -/
theorem core_jets_aux {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ)
    (hom : ContDiffOn ℝ j om {p : NX | ‖p.2‖ < 4 * ρ / 3}) (p : NX) (hp2 : ‖p.2‖ ≤ ρ) (i : ℕ) (hi : i ≤ j) :
    iteratedFDeriv ℝ i (endRadialK om) p = ∫ s in (0 : ℝ)..1, iteratedFDeriv ℝ i (vs om s) p := by
  let χ : ContDiffBump p := ⟨ρ / 12, ρ / 6, by positivity, by linarith⟩
  let χ₃ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 3 / 5, by norm_num, by norm_num⟩
  let c : ℝ × NX → ℝ := fun q => χ₃ q.1 * χ q.2
  let O : Set (ℝ × NX) := {q | ‖q.1 • q.2.2‖ < 4 * ρ / 3}
  let U : ℝ × NX → NX [⋀^Fin k]→L[ℝ] ℝ := fun q => c q • vs om q.1 q.2
  have hO : IsOpen O := isOpen_lt (continuous_fst.smul (continuous_snd.comp continuous_snd) |>.norm) continuous_const
  have hKc : IsCompact (closedBall (1 / 2 : ℝ) (3 / 5) ×ˢ closedBall p (ρ / 6)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hc0 : ∀ q : ℝ × NX, q ∉ closedBall (1 / 2 : ℝ) (3 / 5) ×ˢ closedBall p (ρ / 6) → c q = 0 := by
    intro q hq
    rw [mem_prod, not_and_or] at hq
    rcases hq with h | h
    · have : χ₃ q.1 = 0 := χ₃.zero_of_le_dist (by rw [mem_closedBall, not_le] at h; exact h.le)
      simp [c, this]
    · have : χ q.2 = 0 := χ.zero_of_le_dist (by rw [mem_closedBall, not_le] at h; exact h.le)
      simp [c, this]
  have hts : tsupport c ⊆ closedBall (1 / 2 : ℝ) (3 / 5) ×ˢ closedBall p (ρ / 6) :=
    closure_minimal (fun q hq => by_contra fun h => hq (hc0 q h)) (isClosed_closedBall.prod isClosed_closedBall)
  have hsubO : closedBall (1 / 2 : ℝ) (3 / 5) ×ˢ closedBall p (ρ / 6) ⊆ O := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    simp only [mem_closedBall, Real.dist_eq] at hs
    have hs' : |s| ≤ 11 / 10 := by
      rw [abs_le] at hs ⊢; constructor <;> linarith [hs.1, hs.2]
    have hx2 : ‖x.2‖ ≤ 7 * ρ / 6 := by
      have h1 : ‖x - p‖ ≤ ρ / 6 := by rwa [mem_closedBall, dist_eq_norm] at hx
      have h2 : ‖x.2 - p.2‖ ≤ ‖x - p‖ := norm_snd_le (x - p)
      have h3 : ‖x.2‖ ≤ ‖x.2 - p.2‖ + ‖p.2‖ := by
        have := norm_add_le (x.2 - p.2) p.2
        simpa using this
      linarith
    show ‖s • x.2‖ < 4 * ρ / 3
    rw [norm_smul, Real.norm_eq_abs]
    calc |s| * ‖x.2‖ ≤ (11 / 10) * (7 * ρ / 6) := mul_le_mul hs' hx2 (norm_nonneg _) (by norm_num)
      _ < 4 * ρ / 3 := by nlinarith
  have hU : ContDiff ℝ j U := by
    refine contDiff_smul_of_tsupport (O := O) hO ?_ ?_ (hts.trans hsubO)
    · exact (χ₃.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
    · exact contDiffOn_vs om hom
  have hUc : HasCompactSupport U := by
    refine HasCompactSupport.intro hKc fun q hq => ?_
    simp [U, hc0 q hq]
  -- agreement near p
  have hagree : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball p (ρ / 12), U (s, x) = vs om s x := by
    intro s hs x hx
    have h1 : χ₃ s = 1 := χ₃.one_of_mem_closedBall (by
      simp only [mem_closedBall, Real.dist_eq]
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
    have h2 : χ x = 1 := χ.one_of_mem_closedBall (by
      simp only [mem_closedBall]; exact le_of_lt (by simpa [dist_comm] using hx))
    simp [U, c, h1, h2]
  have hKeq : endRadialK om =ᶠ[nhds p] fun x => ∫ s in (0 : ℝ)..1, U (s, x) := by
    filter_upwards [ball_mem_nhds p (by positivity : 0 < ρ / 12)] with x hx
    unfold endRadialK
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [hagree s hs x hx, vs_eq]
  have hKn := (hKeq.iteratedFDeriv ℝ i).self_of_nhds
  rw [hKn, iteratedFDeriv_integral_slice hU hUc hi]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hs' : (fun y => U (s, y)) =ᶠ[nhds p] vs om s := by
    filter_upwards [ball_mem_nhds p (by positivity : 0 < ρ / 12)] with x hx
    exact hagree s hs x hx
  exact (hs'.iteratedFDeriv ℝ i).self_of_nhds


/-- the quantitative jet bound of `K` for a form with frame jets bounded on `{|n| ≤ L, |X| ≤ ρ}` -/
theorem core_jets (j : ℕ) {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (B L ρ : ℝ) (hρ : 0 < ρ) (hρL : ρ ≤ L)
    (hom : ContDiffOn ℝ j om {p : NX | ‖p.2‖ < 4 * ρ / 3})
    (hB : ∀ i ≤ j, ∀ p : NX, ‖p.1‖ ≤ L → ‖p.2‖ ≤ ρ → ‖iteratedFDeriv ℝ i om p‖ ≤ B * L ^ (-(i : ℤ)))
    (i : ℕ) (hi : i ≤ j) (p : NX) (hp1 : ‖p.1‖ ≤ L) (hp2 : ‖p.2‖ ≤ ρ) :
    ‖iteratedFDeriv ℝ i (endRadialK om) p‖ ≤ ((j : ℝ) + 1) * B * L ^ (1 - (i : ℤ)) := by
  have hL : 0 < L := lt_of_lt_of_le hρ hρL
  have hB0 : 0 ≤ B := by
    have := hB 0 (Nat.zero_le _) 0 (by simpa using hL.le) (by simpa using hρ.le)
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at this
    exact le_trans (norm_nonneg _) this
  have hLi : 0 ≤ L ^ (-(i : ℤ)) := (zpow_pos hL _).le
  have hL1 : L ^ (1 - (i : ℤ)) = L * L ^ (-(i : ℤ)) := by
    rw [show 1 - (i : ℤ) = 1 + -(i : ℤ) by ring, zpow_add₀ hL.ne', zpow_one]
  rw [core_jets_aux om ρ hρ j hom p hp2 i hi]
  have hbound : ∀ s ∈ Ι (0 : ℝ) 1, ‖iteratedFDeriv ℝ i (vs om s) p‖ ≤ ((i : ℝ) + 1) * B * L ^ (1 - (i : ℤ)) := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    have h0 : 0 ≤ s := hs.1.le
    have h1 : s ≤ 1 := hs.2
    have hsl := norm_iter_vs_le om (r := 4 * ρ / 3) hom h0 h1 (p := p) (by linarith) hi
    have hmem : ∀ l ≤ j, ‖iteratedFDeriv ℝ l om (mDil s p)‖ ≤ B * L ^ (-(l : ℤ)) := by
      intro l hl
      refine hB l hl _ ?_ ?_
      · rw [mDil_apply]; exact hp1
      · rw [mDil_apply]
        show ‖s • p.2‖ ≤ ρ
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
        exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hp2
    refine hsl.trans ?_
    have ha : ‖iteratedFDeriv ℝ i om (mDil s p)‖ * ‖p.2‖ ≤ B * L ^ (1 - (i : ℤ)) := by
      calc _ ≤ (B * L ^ (-(i : ℤ))) * ρ := mul_le_mul (hmem i hi) hp2 (norm_nonneg _) (by positivity)
        _ ≤ (B * L ^ (-(i : ℤ))) * L := by gcongr
        _ = _ := by rw [hL1]; ring
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simpa using ha
    · have hb : ‖iteratedFDeriv ℝ (i - 1) om (mDil s p)‖ ≤ B * L ^ (1 - (i : ℤ)) := by
        refine (hmem (i - 1) (le_trans (Nat.sub_le _ _) hi)).trans (le_of_eq ?_)
        congr 2
        omega
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_one, mul_one] at this
  refine this.trans ?_
  have hij : ((i : ℝ) + 1) ≤ (j : ℝ) + 1 := by
    have : (i : ℝ) ≤ j := by exact_mod_cast hi
    linarith
  have hpos : 0 ≤ B * L ^ (1 - (i : ℤ)) := by positivity
  nlinarith


theorem nxFrameL_comm (P : Params) (n₀ : E3) (s : ℝ) : (nxFrameL P n₀).comp (mDil s) = (mDil s).comp (nxFrameL P n₀) := by
  ext x <;> simp [nxFrameL, mDil]

theorem nxFrameL_Lx (P : Params) (n₀ : E3) (x : NX) : nxFrameL P n₀ (Lx x) = Lx x := by
  simp [nxFrameL, Lx_apply]

/-- `nxFramed` commutes with `K` (where `om` is continuous along the segment) -/
theorem nxFramed_endRadialK (P : Params) (n₀ : E3) {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (r : ℝ)
    (hc : ContinuousOn om {p : NX | ‖p.2‖ < r}) (x : NX) (hx : ‖x.2‖ < r) :
    nxFramed P n₀ (endRadialK om) x = endRadialK (nxFramed P n₀ om) x := by
  have hy : ‖(nxPt P n₀ x).2‖ < r := hx
  have hint := K_integrable_X1 om r hc (nxPt P n₀ x) hy
  unfold nxFramed
  have e := (ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (nxFrameL P n₀) :
      (NX [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin k]→L[ℝ] ℝ)) hint)
  simp only [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply] at e
  unfold endRadialK
  rw [← e]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h1 : nxPt P n₀ (x.1, s • x.2) = ((nxPt P n₀ x).1, s • (nxPt P n₀ x).2) := rfl
  have h2 : (nxPt P n₀ x).2 = x.2 := rfl
  simp only [nxFramed, h1, h2]
  rw [ContinuousAlternatingMap.curryLeft_compContinuousLinearMap]
  have h3 : nxFrameL P n₀ (0, x.2) = (0, x.2) := nxFrameL_Lx P n₀ x
  rw [h3, compCLM_comp_X1, compCLM_comp_X1, nxFrameL_comm]


theorem contDiffOn_nxFramed (P : Params) (n₀ : E3) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) {r : ℝ} {j : ℕ}
    (hom : ContDiffOn ℝ j om {p : NX | ‖p.2‖ < r}) :
    ContDiffOn ℝ j (nxFramed P n₀ om) {p : NX | ‖p.2‖ < r} := by
  have hpt : ContDiff ℝ j (nxPt P n₀) :=
    (contDiff_const.add (((nMulL n₀).comp (lamScale P 1)).contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have h1 : ContDiffOn ℝ j (fun p => om (nxPt P n₀ p)) {p : NX | ‖p.2‖ < r} :=
    hom.comp hpt.contDiffOn (fun p hp => hp)
  have h2 := (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (nxFrameL P n₀) :
      (NX [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin k]→L[ℝ] ℝ)).contDiff.comp_contDiffOn h1
  exact h2

end EndRadialKAux

/-- `endRadialK_framed_jets` (K2 of `ExtGammaLeaves.lean`), with `C_j = j + 1`. -/
theorem endRadialK_framed_jets_X5 (j : ℕ) : ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ (P : Params) (n₀ : E3) {k : ℕ}
    (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (B L ρ : ℝ), 0 < ρ → ρ ≤ L →
    ContDiffOn ℝ j om {p : NX | ‖p.2‖ < 4 * ρ / 3} →
    (∀ i ≤ j, ∀ p : NX, ‖p.1‖ ≤ L → ‖p.2‖ ≤ ρ → ‖iteratedFDeriv ℝ i (nxFramed P n₀ om) p‖ ≤ B * L ^ (-(i : ℤ))) →
    ∀ i ≤ j, ∀ p : NX, ‖p.1‖ ≤ L → ‖p.2‖ ≤ ρ →
      ‖iteratedFDeriv ℝ i (nxFramed P n₀ (endRadialK om)) p‖ ≤ Cj * B * L ^ (1 - (i : ℤ)) := by
  refine ⟨(j : ℝ) + 1, by positivity, ?_⟩
  intro P n₀ k om B L ρ hρ hρL hom hB i hi p hp1 hp2
  have hom' := EndRadialKAux.contDiffOn_nxFramed P n₀ om hom
  have hc : ContinuousOn om {p : NX | ‖p.2‖ < 4 * ρ / 3} := hom.continuousOn
  have heq : nxFramed P n₀ (endRadialK om) =ᶠ[nhds p] endRadialK (nxFramed P n₀ om) := by
    have hopen : IsOpen {x : NX | ‖x.2‖ < 4 * ρ / 3} := isOpen_lt continuous_snd.norm continuous_const
    filter_upwards [hopen.mem_nhds (show ‖p.2‖ < 4 * ρ / 3 by linarith)] with x hx
    exact EndRadialKAux.nxFramed_endRadialK P n₀ om _ hc x hx
  rw [(heq.iteratedFDeriv ℝ i).self_of_nhds]
  exact EndRadialKAux.core_jets j (nxFramed P n₀ om) B L ρ hρ hρL hom' hB i hi p hp1 hp2

end Approx
end EinsteinSmallDiameter
