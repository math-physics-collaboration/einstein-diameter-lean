import EinsteinSmallDiameter.Existence.Interface
import EinsteinSmallDiameter.Existence.SolvAbstract

/-!
# Replacing the solvability hypothesis by smooth solvability in the interface

The L2 interface (`Existence/Interface.lean`, `AnalyticPackage`) carries `hsurj` (the solvability hypothesis:
`𝔏` onto the Hölder target `Y`). Here the same package is restated with `hsurj` replaced by
**smooth solvability**: a set `Sm ⊆ X × V` of smooth triples and a set `Dm ⊆ Y` of smooth data
with `∀ f ∈ Dm, ∃ z ∈ Sm, 𝔏 z = f` (supplied by `SolvSmooth`, file `SolvSmooth.lean`), `0 ∈ Sm`,
and "smooth triples give smooth data" (`-(e + N η) ∈ Dm`; `T₁(φ)` and `Q_φ(η)` are smooth when `η`
is). The contraction then runs through smooth points (`Solv.exists_solution_of_restricted_inverse`)
and the top theorem is unchanged.

Everything in this file is proved from `Solv.exists_solution_of_restricted_inverse` (G-A4, lemma in
`SolvAbstract.lean`) and the L2 files.
-/

open Filter Metric
open scoped NNReal Topology Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Contraction step through smooth points (proved from G-A4).** Version of
`exists_solution_of_uniform_inverse` where `L` is only known to be onto a set `Dm` of data, with
preimages in a set `Sm`; `0 ∈ Sm` and `-(e + N z) ∈ Dm` for `z ∈ Sm` in the ball of radius `δ`. -/
theorem exists_solution_of_smooth_inverse {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (Sm : Set E) (Dm : Set F) (hsolv : ∀ f ∈ Dm, ∃ z ∈ Sm, L z = f)
    {C Lq : ℝ≥0} (hest : ∀ z, ‖z‖ ≤ C * ‖L z‖) {N : E → F} {δ : ℝ} (hN0 : N 0 = 0)
    (hN : ∀ x ∈ closedBall (0 : E) δ, ∀ y ∈ closedBall (0 : E) δ,
      ‖N x - N y‖ ≤ Lq / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    {e : F} (h0 : (0 : E) ∈ Sm) (hND : ∀ z ∈ Sm, ‖z‖ ≤ δ → -(e + N z) ∈ Dm)
    (hδ : 2 * C * ‖e‖ ≤ δ) (he : 2 * C ^ 2 * Lq * ‖e‖ < 1) :
    ∃ z : E, ‖z‖ ≤ 2 * C * ‖e‖ ∧ e + L z + N z = 0 := by
  set R : ℝ := 2 * C * ‖e‖ with hRdef
  have hC0 : (0 : ℝ) ≤ C := C.2
  have hLq0 : (0 : ℝ) ≤ Lq := Lq.2
  have he0 : 0 ≤ ‖e‖ := norm_nonneg e
  rcases (mul_nonneg (mul_nonneg zero_le_two hC0) he0).eq_or_lt with hR0 | hRpos
  · -- `R = 0`: `0` solves the equation.
    obtain ⟨z, hz, hLz⟩ := hsolv _ (hND 0 h0 (by rw [norm_zero]; linarith))
    have hz0 : z = 0 := by
      have h1 := hest z
      have hC' : (C : ℝ) * ‖e‖ = 0 := by linarith
      by_cases hCz : (C : ℝ) = 0
      · rw [hCz, zero_mul] at h1; exact norm_le_zero_iff.mp h1
      · have : ‖e‖ = 0 := by
          rcases mul_eq_zero.mp hC' with h | h
          · exact absurd h hCz
          · exact h
        have he' : e = 0 := norm_eq_zero.mp this
        rw [hLz, he', hN0, zero_add, neg_zero, norm_zero, mul_zero] at h1
        exact norm_le_zero_iff.mp h1
    refine ⟨0, by rw [norm_zero]; linarith, ?_⟩
    rw [hz0] at hLz
    rw [map_zero] at hLz ⊢
    rw [add_zero]
    exact neg_eq_zero.mp hLz.symm
  · have hRδ : R ≤ δ := hδ
    have hball : ∀ x : E, ‖x‖ ≤ R → x ∈ closedBall (0 : E) δ := fun x hx => by
      rw [mem_closedBall_zero_iff]; linarith
    have hNx : ∀ x : E, ‖x‖ ≤ R → ‖N x‖ ≤ Lq / 2 * R * R := by
      intro x hx
      have h := hN x (hball x hx) 0 (hball 0 (by rw [norm_zero]; linarith))
      rw [hN0, sub_zero, norm_zero, add_zero, sub_zero] at h
      calc ‖N x‖ ≤ Lq / 2 * ‖x‖ * ‖x‖ := h
        _ ≤ Lq / 2 * R * R := by
          have : (0 : ℝ) ≤ Lq / 2 := by positivity
          gcongr
    refine Solv.exists_solution_of_restricted_inverse L Sm Dm hC0 hRpos
      (q := C * Lq * R) (by positivity) ?_ hest hsolv e N h0
      (fun z hz hzR => hND z hz (hzR.trans hRδ)) ?_ ?_
    · -- `q = 2 C² L_q ‖e‖ < 1`
      have : (C : ℝ) * Lq * R = 2 * C ^ 2 * Lq * ‖e‖ := by rw [hRdef]; ring
      rw [this]; exact_mod_cast he
    · intro x hx
      have h1 := hNx x hx
      have h2 : ‖e + N x‖ ≤ ‖e‖ + Lq / 2 * R * R := (norm_add_le _ _).trans (by linarith)
      have h3 : (C : ℝ) * ‖e + N x‖ ≤ C * (‖e‖ + Lq / 2 * R * R) :=
        mul_le_mul_of_nonneg_left h2 hC0
      have h4 : (C : ℝ) * (‖e‖ + Lq / 2 * R * R) = R / 2 + R * (C ^ 2 * Lq * ‖e‖) := by
        rw [hRdef]; ring
      have h5 : R * (C ^ 2 * Lq * ‖e‖) ≤ R / 2 := by
        have : (C : ℝ) ^ 2 * Lq * ‖e‖ ≤ 1 / 2 := by
          have := he; linarith
        nlinarith
      linarith
    · intro x y hx hy
      have h := hN x (hball x hx) y (hball y hy)
      have hxy : ‖x‖ + ‖y‖ ≤ 2 * R := by linarith
      have h2 : Lq / 2 * (‖x‖ + ‖y‖) * ‖x - y‖ ≤ Lq / 2 * (2 * R) * ‖x - y‖ := by
        have : (0 : ℝ) ≤ Lq / 2 := by positivity
        gcongr
      have h3 : (C : ℝ) * ‖N x - N y‖ ≤ C * (Lq / 2 * (2 * R) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (h.trans h2) hC0
      linarith [show (C : ℝ) * (Lq / 2 * (2 * R) * ‖x - y‖) = C * Lq * R * ‖x - y‖ by ring]

/-- The analytic package of one datum with the solvability hypothesis replaced by smooth solvability. All fields
except the last five are those of `AnalyticPackage` (same names and meaning, see
`Existence/Interface.lean`). -/
structure AnalyticPackageS (D : G2Datum) where
  X : Type
  V : Type
  Y : Type
  W : Type
  [nX : NormedAddCommGroup X] [sX : NormedSpace ℝ X] [cX : CompleteSpace X]
  [nV : NormedAddCommGroup V] [sV : NormedSpace ℝ V] [cV : CompleteSpace V]
  [nY : NormedAddCommGroup Y] [sY : NormedSpace ℝ Y]
  [nW : NormedAddCommGroup W] [sW : NormedSpace ℝ W]
  toForm : X →ₗ[ℝ] TauCeti.RoughForm 𝓘₇ D.M ℝ 3
  toForm4 : Y →ₗ[ℝ] TauCeti.RoughForm 𝓘₇ D.M ℝ 4
  P : X →L[ℝ] Y
  μ : V →L[ℝ] Y
  B : Y →L[ℝ] W
  𝔻 : V →L[ℝ] W
  πK : Y →L[ℝ] EuclideanSpace ℝ (Fin 7)
  N : X → Y
  e : Y
  δ : ℝ
  Ce : ℝ
  Cg : ℝ
  CB : ℝ
  Cμ : ℝ
  Ck : ℝ
  ε : ℝ
  θ : ℝ
  Lq : ℝ≥0
  Csup : ℝ
  hCe : 0 ≤ Ce
  hCg : 0 ≤ Cg
  hCB : 0 ≤ CB
  hCμ : 0 ≤ Cμ
  hCk : 0 ≤ Ck
  hCsup : 0 ≤ Csup
  hP : ∀ η, toForm4 (P η) = D.P (toForm η)
  hN : ∀ η, ‖η‖ ≤ δ → toForm4 (N η) = -D.τ₀ • D.Q (toForm η)
  he : toForm4 e = D.T₁
  hC1 : ∀ η, TauCeti.IsSmoothForm 𝓘₇ 1 (toForm η)
  hsup : ∀ η x, formNorm (D.φ x) (toForm η x) ≤ Csup * ‖η‖
  hπK : ∀ f, ‖πK f‖ ≤ ‖f‖
  hcor : ∀ η, ‖η‖ ≤ Ce * (‖P η‖ + ‖πK (P η)‖)
  hEg : ∀ v, ‖v‖ ≤ Cg * ‖𝔻 v‖
  hB : ∀ f, ‖B f‖ ≤ CB * ‖f‖
  hBμ : ∀ v, ‖B (μ v) - 𝔻 v‖ ≤ ε * ‖v‖
  hBP : ∀ η, ‖B (P η)‖ ≤ ε * ‖η‖
  hμ : ∀ v, ‖μ v‖ ≤ Cμ * ‖v‖
  hπμ : ∀ v, ‖πK (μ v)‖ ≤ Ck * ‖v‖
  hN0 : N 0 = 0
  hNlip : ∀ η ∈ closedBall (0 : X) δ, ∀ η' ∈ closedBall (0 : X) δ,
    ‖N η - N η'‖ ≤ Lq / 2 * (‖η‖ + ‖η'‖) * ‖η - η'‖
  hmult : ∀ η v, e + (P η - μ v) + N η = 0 →
    ‖η‖ ≤ 2 * inverseConst Ce Cg CB Cμ Ck * ‖e‖ →
    ‖v‖ ≤ 2 * inverseConst Ce Cg CB Cμ Ck * ‖e‖ → ‖𝔻 v‖ ≤ θ * ‖v‖
  /-- Smooth triples (in the application: `η`, `V`, `u` smooth). -/
  Sm : Set (X × V)
  /-- Smooth data (in the application: smooth 4-forms in `Y`). -/
  Dm : Set Y
  /-- **Smooth solvability** (replaces `hsurj`; supplied by `SolvSmooth`). -/
  hsolv : ∀ f ∈ Dm, ∃ z ∈ Sm, P z.1 - μ z.2 = f
  h0 : (0 : X × V) ∈ Sm
  /-- Smooth triples give smooth data: `T₁(φ) - τ₀ Q_φ(η)` is smooth for smooth `η` in the ball. -/
  hND : ∀ z ∈ Sm, ‖z‖ ≤ δ → -(e + N z.1) ∈ Dm

attribute [instance] AnalyticPackageS.nX AnalyticPackageS.sX AnalyticPackageS.cX
  AnalyticPackageS.nV AnalyticPackageS.sV AnalyticPackageS.cV AnalyticPackageS.nY
  AnalyticPackageS.sY AnalyticPackageS.nW AnalyticPackageS.sW

namespace AnalyticPackageS

variable {D : G2Datum} (A : AnalyticPackageS D)

/-- The inverse bound `C₄`. -/
noncomputable def C4 : ℝ := inverseConst A.Ce A.Cg A.CB A.Cμ A.Ck

/-- Smallness conditions (as `AnalyticPackage.Small`). -/
structure Small : Prop where
  small₁ : A.Cg * A.ε ≤ 1 / 2
  small₂ : 2 * A.Ce * (A.Cμ + A.Ck) * A.Cg * A.ε ≤ 1 / 2
  smallθ : A.Cg * A.θ < 1
  smallδ : 2 * A.C4 * ‖A.e‖ ≤ A.δ
  smallL : 2 * A.C4 ^ 2 * A.Lq * ‖A.e‖ < 1

/-- Regularity hypothesis (as `AnalyticPackage.Regular`). -/
def Regular (c : ℝ) : Prop :=
  ∀ η : A.X, (∀ x, atPoint (k := 4) (TauCeti.mextDeriv (fun y => D.φ y + A.toForm η y)) x =
      D.τ₀ • Theta (D.φ x + A.toForm η x)) →
    (∀ x, formNorm (D.φ x) (A.toForm η x) ≤ c) → TauCeti.IsSmoothForm 𝓘₇ ∞ (A.toForm η)

/-- **One member.** As `AnalyticPackage.exists_solution`, from smooth solvability. -/
theorem exists_solution (hs : A.Small) :
    ∃ η : A.X, (∀ x, formNorm (D.φ x) (A.toForm η x) ≤ A.Csup * (2 * A.C4 * ‖A.e‖)) ∧
      ∀ x, atPoint (k := 4) (TauCeti.mextDeriv (fun y => D.φ y + A.toForm η y)) x =
        D.τ₀ • Theta (D.φ x + A.toForm η x) := by
  have hC40 : 0 ≤ A.C4 := by
    have := A.hCe; have := A.hCg; have := A.hCB; have := A.hCμ; have := A.hCk
    simp only [C4, inverseConst]; positivity
  let L : A.X × A.V →L[ℝ] A.Y :=
    A.P.comp (ContinuousLinearMap.fst ℝ A.X A.V) - A.μ.comp (ContinuousLinearMap.snd ℝ A.X A.V)
  have hL : ∀ z : A.X × A.V, L z = A.P z.1 - A.μ z.2 := fun z => rfl
  have hest : ∀ z : A.X × A.V, ‖z‖ ≤ (⟨A.C4, hC40⟩ : ℝ≥0) * ‖L z‖ := by
    intro z
    have ha := apriori_abstract A.P A.μ A.B A.𝔻 A.πK A.hCe A.hCg A.hCB A.hCμ A.hCk A.hcor A.hEg
      A.hB A.hBμ A.hBP A.hμ A.hπμ hs.small₁ hs.small₂ z.1 z.2
    have h1 : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]
      exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
    have h2 : ‖A.πK (A.P z.1 - A.μ z.2)‖ ≤ ‖A.P z.1 - A.μ z.2‖ := A.hπK _
    have := A.hCe; have := A.hCg; have := A.hCB; have := A.hCμ; have := A.hCk
    have h3 : 0 ≤ 4 * A.Ce * (1 + 2 * (A.Cμ + A.Ck) * A.Cg * A.CB) + 2 * A.Cg * A.CB := by
      positivity
    simp only [hL, C4, inverseConst]
    nlinarith [norm_nonneg (A.P z.1 - A.μ z.2)]
  have hN' : ∀ x ∈ closedBall (0 : A.X × A.V) A.δ, ∀ y ∈ closedBall (0 : A.X × A.V) A.δ,
      ‖A.N x.1 - A.N y.1‖ ≤ A.Lq / 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by
    intro x hx y hy
    have hx1 : x.1 ∈ closedBall (0 : A.X) A.δ := by
      rw [mem_closedBall_zero_iff] at hx ⊢; exact (norm_fst_le x).trans hx
    have hy1 : y.1 ∈ closedBall (0 : A.X) A.δ := by
      rw [mem_closedBall_zero_iff] at hy ⊢; exact (norm_fst_le y).trans hy
    refine (A.hNlip _ hx1 _ hy1).trans ?_
    have hxy : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
    have hLq : (0 : ℝ) ≤ A.Lq / 2 := by positivity
    gcongr
    · exact norm_fst_le x
    · exact norm_fst_le y
  obtain ⟨z, hz, heq⟩ := exists_solution_of_smooth_inverse L A.Sm A.Dm
    (fun f hf => by obtain ⟨z, hz, h⟩ := A.hsolv f hf; exact ⟨z, hz, by rw [hL]; exact h⟩)
    hest (N := fun z : A.X × A.V => A.N z.1) (by simpa using A.hN0) hN' A.h0 A.hND
    hs.smallδ hs.smallL
  have hz1 : ‖z.1‖ ≤ 2 * A.C4 * ‖A.e‖ := (norm_fst_le z).trans hz
  have hz2 : ‖z.2‖ ≤ 2 * A.C4 * ‖A.e‖ := (norm_snd_le z).trans hz
  have heq' : A.e + (A.P z.1 - A.μ z.2) + A.N z.1 = 0 := by rw [← hL]; exact heq
  have hv : z.2 = 0 :=
    eq_zero_of_small_dirac A.𝔻 A.hCg A.hEg hs.smallθ z.2 (A.hmult _ _ heq' hz1 hz2)
  rw [hv, map_zero, sub_zero] at heq'
  set η := z.1
  refine ⟨η, fun x => (A.hsup η x).trans (mul_le_mul_of_nonneg_left hz1 A.hCsup), fun x => ?_⟩
  have hηδ : ‖η‖ ≤ A.δ := hz1.trans hs.smallδ
  have h0 := congrArg (fun f => A.toForm4 f x) heq'
  simp only [map_add, map_zero, A.hP, A.hN η hηδ, A.he] at h0
  have h1 := D.T₁_add (A.toForm η) (A.hC1 η) x
  have h0' : D.T₁ x + D.P (A.toForm η) x + (-D.τ₀ • D.Q (A.toForm η)) x = 0 := h0
  have h2 : D.T₁ x + D.P (A.toForm η) x - D.τ₀ • D.Q (A.toForm η) x = 0 := by
    rw [← h0']
    simp only [Pi.smul_apply, sub_eq_add_neg]
    exact congrArg _ (neg_smul _ _).symm
  exact sub_eq_zero.mp (h1.trans h2)

end AnalyticPackageS

/-- **Top statement with smooth solvability.** `exists_nearlyParallelCorrection` with
`AnalyticPackage` replaced by `AnalyticPackageS` (no solvability hypothesis). -/
theorem exists_nearlyParallelCorrection_of_smooth (D : ℕ → G2Datum)
    (Pk : ∀ i, AnalyticPackageS (D i)) (hsmall : ∀ᶠ i in atTop, (Pk i).Small)
    (hlim : Tendsto (fun i => (Pk i).Csup * (2 * (Pk i).C4 * ‖(Pk i).e‖)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hreg : ∀ᶠ i in atTop, (Pk i).Regular c) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∃ η, IsNearlyParallelCorrection (D i) (e i) η := by
  obtain ⟨c₀, hc₀, hpos⟩ := exists_isPositive_add
  refine ⟨fun i => (Pk i).Csup * (2 * (Pk i).C4 * ‖(Pk i).e‖), hlim, ?_⟩
  have hlt : ∀ᶠ i in atTop, (Pk i).Csup * (2 * (Pk i).C4 * ‖(Pk i).e‖) < min c₀ c :=
    hlim.eventually (gt_mem_nhds (lt_min hc₀ hc))
  filter_upwards [hsmall, hreg, hlt] with i hs hr hl
  obtain ⟨η, hsupη, heqη⟩ := (Pk i).exists_solution hs
  refine ⟨(Pk i).toForm η, hr η heqη (fun x => (hsupη x).trans (hl.le.trans (min_le_right _ _))),
    fun x => hpos _ _ ((D i).positive x) ((hsupη x).trans_lt (hl.trans_le (min_le_left _ _))),
    heqη, hsupη⟩

end Existence
end EinsteinSmallDiameter
