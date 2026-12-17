import EinsteinSmallDiameter.Existence.RegularityHolder
import EinsteinSmallDiameter.Existence.RegularityPert
import EinsteinSmallDiameter.Existence.GenericArzela
import EinsteinSmallDiameter.Existence.RegularityStepAux2

/-!
# The bootstrap for perturbed Dirac systems (regularity node, layer S)

`DiracStruct lam Lam A K g U`: smooth `A, K` on the open set `U` with `‖A‖, ‖K‖ ≤ Lam`, the exact
Dirac factor `KᵢAⱼ + KⱼAᵢ = 2gᵢⱼ` and `lam ≤ g ≤ Lam`. No regularity of `g` is needed.

* `dirac_step_lin` (one step, difference quotients): for the LINEAR system
  `∑ⱼ(Aⱼ + Eⱼ)∂ⱼv + Bv = F` with `E, B, F ∈ C^{1,α}`, `‖E‖ ≤ ε₀`, a `C^{1,α}` solution is `C^{2,α}`.
* `dirac_step_lin_all` (induction on `m`, FIXED dimension): `E, B, F ∈ C^{m+1,α}` ⇒ `v ∈ C^{m+2,α}`;
  the step differentiates the equation once: `w = ∂ₑv` solves the same system with right-hand side
  `∂ₑF - ∑ⱼ(∂ₑAⱼ + ∂ₑEⱼ)∂ⱼv - (∂ₑB)v`.
* `quasilinear_regularity`: `E = Ê(p, u(p))`, `B = B̂(p, u(p))`, `F = f̂(p, u(p))` with smooth
  `Ê, B̂, f̂` and `‖E‖ ≤ ε₀`: a `C^{1,α}` solution is `C^∞`.
The threshold `ε₀` depends only on `α, lam, Lam` (and the dimensions), never on `m` or on the
solution: this is what makes the smallness in `regularity` universal.
-/

open Metric Set Filter
open scoped NNReal ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "R7" => EuclideanSpace ℝ (Fin 7)

variable {N R : ℕ}

local notation "VN" => EuclideanSpace ℝ (Fin N)
local notation "WR" => EuclideanSpace ℝ (Fin R)

/-- Structural hypotheses on the principal part over an open set `U` (see module docstring). -/
structure DiracStruct (lam Lam : ℝ) (A : Fin 7 → R7 → (VN →L[ℝ] WR))
    (K : Fin 7 → R7 → (WR →L[ℝ] VN)) (g : R7 → Matrix (Fin 7) (Fin 7) ℝ) (U : Set R7) : Prop where
  open_ : IsOpen U
  smoothA : ∀ j, ContDiffOn ℝ ∞ (A j) U
  smoothK : ∀ i, ContDiffOn ℝ ∞ (K i) U
  bd : ∀ x ∈ U, ∀ j, ‖A j x‖ ≤ Lam ∧ ‖K j x‖ ≤ Lam
  fac : ∀ x ∈ U, ∀ i j, (K i x).comp (A j x) + (K j x).comp (A i x) =
    (2 * g x i j) • ContinuousLinearMap.id ℝ VN
  symm : ∀ x ∈ U, ∀ i j, g x i j = g x j i
  ell : ∀ x ∈ U, ∀ ξ : Fin 7 → ℝ,
    lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, g x i j * ξ i * ξ j ∧
      ∑ i, ∑ j, g x i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2

/-- **Lemma (one bootstrap step, difference quotients).** There is `ε₀ = ε₀(α, lam, Lam)` such that
for the linear system `∑ⱼ (Aⱼ + Eⱼ)∂ⱼv + Bv = F` on an open `U`, with `DiracStruct`,
`‖Eⱼ‖ ≤ ε₀`, and `E, B, F, v ∈ C^{1,α}` (`HC α 1`), the solution `v` is `C^{2,α}`.

`ε₀` is the threshold of `dirac_estimate_pert` for `(α, lam, Lam)`.
Proof. By `HC.of_local` it suffices to work near `y ∈ U`.
(1) Choose `r ∈ (0, 1]` with `B(y, 8r) ⊆ U` and `DiracCoeff α lam Lam A K g B y (2r)` (possible
because `A, K` are smooth and `B ∈ C^{1,α}`: the scale-dependent bounds `2r‖DA‖ ≤ Lam`,
`(2r)^{1+α}[DA]_α ≤ Lam`, `2r‖B‖ ≤ Lam`, `(2r)^{1+α}[B]_α ≤ Lam` hold for `r` small, since the
quantities are finite near `y`; `Lam > 0` from `lam ≤ g ≤ Lam`) and `(2r)^α[E]_α ≤ Lam`; and
uniform bounds for `Dv, DE, DB, DF` (sup and Hölder constant) on `B(y, 8r)`.
(2) For `e = eₖ`, `0 < h < r`: `v_h(x) = (v(x + he) - v(x))/h` is `C¹` on `B(y, 4r)` with
`Dv_h(x) = (Dv(x+he) - Dv(x))/h`, `α`-Hölder there; it solves on `B(y, 2r)`
`∑(Aⱼ+Eⱼ)∂ⱼv_h + Bv_h = G_h := F_h - ∑ⱼ (Aⱼ+Eⱼ)_h ∂ⱼv(·+he) - B_h v(·+he)`, and
`sup|G_h|`, `[G_h]_α` are bounded independently of `h` (for a `C^{1,α}` function `φ`:
`|φ_h| ≤ sup|Dφ|`, `[φ_h]_α ≤ [Dφ]_α` by the mean value inequality applied to
`t ↦ φ(x+te) - φ(x'+te)`; products as in `HC.bilin`). `|v_h| ≤ sup|Dv|`.
(3) `dirac_estimate_pert` on `B(y, 2r)` (a-priori `Ku` = Hölder constant of `Dv_h`, finite):
`sup_{B(y,r)}|Dv_h| + [Dv_h]_{α,B(y,r)} ≤ C'` independent of `h`.
(4) `exists_subseq_tendsto_C1` on `B(y, r)` with `h_n = r/(n+2)`: a subsequence `v_{h_n} → w`
with `Dv_{h_n} → Dw` locally uniformly; `v_h(x) → pd v k x` pointwise (`hasDerivAt` of
`t ↦ v(x+te)` at `0`, `HasDerivAt.tendsto_slope_zero`), so `w = pd v k` on `B(y,r)`; the Hölder
bound passes to the limit (`le_of_tendsto`). Hence `pd v k ∈ HC α 1 (B(y, r))` for each `k`,
and `v ∈ HC α 2 (B(y,r))`. -/
theorem dirac_step_lin {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ ε₀ > 0, ∀ {U : Set R7} {A E : Fin 7 → R7 → (VN →L[ℝ] WR)} {K : Fin 7 → R7 → (WR →L[ℝ] VN)}
      {g : R7 → Matrix (Fin 7) (Fin 7) ℝ} {B : R7 → (VN →L[ℝ] WR)} {v : R7 → VN} {F : R7 → WR},
      DiracStruct lam Lam A K g U → (∀ x ∈ U, ∀ j, ‖E j x‖ ≤ ε₀) →
      (∀ j, HC α 1 U (E j)) → HC α 1 U B → HC α 1 U F → HC α 1 U v →
      (∀ x ∈ U, ∑ j, (A j x + E j x) (pd v j x) + B x (v x) = F x) →
      HC α 2 U v := by
  obtain ⟨ε₀, hε₀, Cp, hCp, hP⟩ := pertEst_exists (N := N) (R := R) hα hα1 Lam hlam
  refine ⟨ε₀, hε₀, ?_⟩
  intro U A E K g B v F hS hEb hEc hB hF hv heq
  have hU := hS.open_
  have hα1' : α ≤ 1 := hα1.le
  refine HC.of_local hU fun y hy => ?_
  have hLam : 0 < Lam := hc_one_aux hlam hy hS.ell
  -- local `Nice` data
  obtain ⟨RA, hRA, -, hAU, SA, HA, hNA⟩ :=
    HC.exists_nice_fam hU (fun j => HC.of_contDiffOn hU hα1' (hS.smoothA j)) hy
  obtain ⟨RK, hRK, -, -, SK, HK, hNK⟩ :=
    HC.exists_nice_fam hU (fun j => HC.of_contDiffOn hU hα1' (hS.smoothK j)) hy
  obtain ⟨RE, hRE, -, -, SE, HE, hNE⟩ := HC.exists_nice_fam hU hEc hy
  obtain ⟨RB, hRB, -, -, SB, HB, hNB⟩ := hB.exists_nice hU hy
  obtain ⟨RF, hRF, -, -, SF, HF, hNF⟩ := hF.exists_nice hU hy
  obtain ⟨Rv, hRv, -, hvU, Sv, Hv, hNv⟩ := hv.exists_nice hU hy
  -- common scale data
  set R0 := min RA (min RK (min RE (min RB (min RF Rv)))) with hR0def
  set S : ℝ≥0 := SA ⊔ SK ⊔ SE ⊔ SB ⊔ SF ⊔ Sv with hSdef
  set H : ℝ≥0 := HA ⊔ HK ⊔ HE ⊔ HB ⊔ HF ⊔ Hv with hHdef
  have hR0 : 0 < R0 := lt_min hRA (lt_min hRK (lt_min hRE (lt_min hRB (lt_min hRF hRv))))
  have hR0A : R0 ≤ RA := by simp [R0]
  have hR0K : R0 ≤ RK := by simp [R0]
  have hR0E : R0 ≤ RE := by simp [R0]
  have hR0B : R0 ≤ RB := by simp [R0]
  have hR0F : R0 ≤ RF := by simp [R0]
  have hR0v : R0 ≤ Rv := by simp [R0]
  have hA0 : ∀ j, Nice α (A j) y R0 S H := fun j =>
    (hNA j).mono hR0A (by simp [S]) (by simp [H])
  have hK0 : ∀ j, Nice α (K j) y R0 S H := fun j =>
    (hNK j).mono hR0K (by simp [S]) (by simp [H])
  have hE0 : ∀ j, Nice α (E j) y R0 S H := fun j =>
    (hNE j).mono hR0E (by simp [S]) (by simp [H])
  have hB0 : Nice α B y R0 S H :=
    hNB.mono hR0B (by simp [S]) (by simp [H])
  have hF0 : Nice α F y R0 S H :=
    hNF.mono hR0F (by simp [S]) (by simp [H])
  have hv0 : Nice α v y R0 S H :=
    hNv.mono hR0v (by simp [S]) (by simp [H])
  set Tsm : ℝ≥0 := S + H + ‖B y‖₊ with hTsm
  obtain ⟨δ, hδ, hδ1, hsmall⟩ := small_scale hα hα1' hLam Tsm
  set r : ℝ := min (1 / 8) (min (R0 / 4) (δ / 2)) with hrdef
  have hr : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hr18 : r ≤ 1 / 8 := min_le_left _ _
  have h4R : 4 * r ≤ R0 := by
    have : r ≤ R0 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h2δ : 2 * r ≤ δ := by
    have : r ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hb2 : ball y (2 * r) ⊆ ball y (4 * r) := ball_subset_ball (by linarith)
  have hb4 : ball y (4 * r) ⊆ U := (ball_subset_ball (h4R.trans hR0A)).trans hAU
  have hA4 : ∀ j, Nice α (A j) y (4 * r) S H := fun j => (hA0 j).mono h4R le_rfl le_rfl
  have hK4 : ∀ j, Nice α (K j) y (4 * r) S H := fun j => (hK0 j).mono h4R le_rfl le_rfl
  have hE4 : ∀ j, Nice α (E j) y (4 * r) S H := fun j => (hE0 j).mono h4R le_rfl le_rfl
  have hB4 : Nice α B y (4 * r) S H := hB0.mono h4R le_rfl le_rfl
  have hF4 : Nice α F y (4 * r) S H := hF0.mono h4R le_rfl le_rfl
  have hv4 : Nice α v y (4 * r) S H := hv0.mono h4R le_rfl le_rfl
  obtain ⟨s1, s2, s3⟩ := hsmall (2 * r) (by positivity) h2δ
  have hSle : (S : ℝ) ≤ Tsm := by
    simp only [Tsm, NNReal.coe_add]
    have := H.coe_nonneg; have := (‖B y‖₊).coe_nonneg; linarith
  have hHle : (H : ℝ) ≤ Tsm := by
    simp only [Tsm, NNReal.coe_add]
    have := S.coe_nonneg; have := (‖B y‖₊).coe_nonneg; linarith
  have hBle : ((‖B y‖₊ : ℝ≥0) : ℝ) ≤ Tsm := by
    simp only [Tsm, NNReal.coe_add]
    have := S.coe_nonneg; have := H.coe_nonneg; linarith
  have h2r : 0 < 2 * r := by positivity
  have hρ1 : 2 * r ≤ 1 := by linarith
  -- the coefficient hypotheses at scale 2r
  have hcoef : DiracCoeff α lam Lam A K g B y (2 * r) := by
    refine ⟨fun j => ?_, fun j => ?_, fun x hx j => ?_, fun j => ?_, fun j => ?_,
      fun x hx i j => hS.fac x (hb4 (hb2 hx)) i j, fun x hx i j => hS.symm x (hb4 (hb2 hx)) i j,
      fun x hx ξ => hS.ell x (hb4 (hb2 hx)) ξ, fun x hx => ?_, ?_⟩
    · exact ((hS.smoothA j).of_le (mod_cast le_top)).mono (hb2.trans hb4)
    · exact ((hS.smoothK j).of_le (mod_cast le_top)).mono (hb2.trans hb4)
    · have a := hS.bd x (hb4 (hb2 hx)) j
      have b1 := (hA4 j).2.1 x (hb2 hx)
      have b2 := (hK4 j).2.1 x (hb2 hx)
      refine ⟨a.1, a.2, ?_, ?_⟩
      · calc 2 * r * ‖fderiv ℝ (A j) x‖ ≤ 2 * r * S := by gcongr
          _ ≤ 2 * r * Tsm := by gcongr
          _ ≤ Lam := by linarith [s1]
      · calc 2 * r * ‖fderiv ℝ (K j) x‖ ≤ 2 * r * S := by gcongr
          _ ≤ 2 * r * Tsm := by gcongr
          _ ≤ Lam := by linarith [s1]
    · refine (((hA4 j).2.2.mono hb2).mono_const ?_)
      refine (le_toNNReal_of h2r (p := 1 + (α : ℝ)) ?_)
      calc (H : ℝ) * (2 * r) ^ ((1 : ℝ) + α) ≤ Tsm * (2 * r) ^ ((1 : ℝ) + α) := by gcongr
        _ ≤ Lam := s2
    · refine (((hK4 j).2.2.mono hb2).mono_const ?_)
      refine (le_toNNReal_of h2r (p := 1 + (α : ℝ)) ?_)
      calc (H : ℝ) * (2 * r) ^ ((1 : ℝ) + α) ≤ Tsm * (2 * r) ^ ((1 : ℝ) + α) := by gcongr
        _ ≤ Lam := s2
    · have h1 := hB4.norm_le (by linarith) (hb2 hx)
      calc 2 * r * ‖B x‖ ≤ 2 * r * (‖B y‖ + S) := by gcongr
        _ ≤ 2 * r * Tsm := by
            have : ((‖B y‖₊ : ℝ≥0) : ℝ) = ‖B y‖ := rfl
            gcongr
            simp only [Tsm, NNReal.coe_add]; linarith [H.coe_nonneg]
        _ ≤ Lam := by linarith [s1]
    · refine (((hB4.holder (by linarith) hα1').mono hb2).mono_const ?_)
      refine (le_toNNReal_of h2r (p := 1 + (α : ℝ)) ?_)
      calc (S : ℝ) * (2 * r) ^ ((1 : ℝ) + α) ≤ Tsm * (2 * r) ^ ((1 : ℝ) + α) := by gcongr
        _ ≤ Lam := s2
  have hEH : ∀ j, HolderOnWith (Lam * (2 * r) ^ (-(α : ℝ))).toNNReal α (E j) (ball y (2 * r)) :=
    fun j => (((hE4 j).holder (by linarith) hα1').mono hb2).mono_const (le_toNNReal_of h2r (by
      calc (S : ℝ) * (2 * r) ^ (α : ℝ) ≤ Tsm * (2 * r) ^ (α : ℝ) := by gcongr
        _ ≤ Lam := s3))
  have hEb' : ∀ x ∈ ball y (2 * r), ∀ j, ‖E j x‖ ≤ ε₀ := fun x hx j => hEb x (hb4 (hb2 hx)) j
  have heq' : ∀ x ∈ ball y (4 * r), ∑ j, (A j x + E j x) (pd v j x) + B x (v x) = F x :=
    fun x hx => heq x (hb4 hx)
  -- derivative of `v` in each coordinate direction is `C^{1,α}` on `B(y, r)`
  have hbr : ball y r ⊆ U := (ball_subset_ball (by linarith)).trans hb4
  have hdiffv : DifferentiableOn ℝ v (ball y r) := hv.1.mono hbr
  have hdir : ∀ k : Fin 7, ContDiffOn ℝ 1 (fun x => fderiv ℝ v x (EuclideanSpace.single k 1))
      (ball y r) ∧ ∃ C : ℝ≥0, HolderOnWith C α
        (fderiv ℝ (fun x => fderiv ℝ v x (EuclideanSpace.single k 1))) (ball y r) := by
    intro k
    have he : ‖(EuclideanSpace.single k (1 : ℝ) : R7)‖ ≤ 1 := by simp
    obtain ⟨C', hC'⟩ := dq_uniform hα hα1' hCp hP hr hr18 he hcoef hEb' hEH hA4 hE4 hB4 hF4 hv4 heq'
    have hpos : ∀ n : ℕ, 0 < r / ((n : ℝ) + 2) := fun n => by positivity
    have hlim : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hle : ∀ n : ℕ, r / ((n : ℝ) + 2) ≤ r := fun n => by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have := limit_C1 hα (y := y) (r := r) (EuclideanSpace.single k (1 : ℝ)) hdiffv hpos hlim
      (fun n => (hC' _ (hpos n) (hle n)).1) (C := C')
      (fun n => ⟨(hC' _ (hpos n) (hle n)).2.1, (hC' _ (hpos n) (hle n)).2.2⟩)
    exact ⟨this.1, C', this.2⟩
  refine ⟨ball y r, hbr, isOpen_ball, mem_ball_self hr, ?_⟩
  refine ⟨hdiffv, fun k => ⟨((hdir k).1.differentiableOn one_ne_zero), fun j => ?_⟩⟩
  obtain ⟨C, hC⟩ := (hdir k).2
  have hH : HolderOnWith C α (pd (pd v k) j) (ball y r) := holderOnWith_pd_of_fderiv hC j
  refine ⟨hH.continuousOn hα, fun z hz => ?_⟩
  refine ⟨r - dist z y, by linarith [mem_ball.1 hz], ball_subset_ball' (by linarith), C, ?_⟩
  exact hH.mono (ball_subset_ball' (by linarith))

/-- `∂_b ∂_a v (x) = D²v(x)(e_b, e_a)`. -/
theorem pd_pd_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : R7 → F} {x : R7}
    (hd : DifferentiableAt ℝ (fderiv ℝ v) x) (a b : Fin 7) :
    pd (pd v a) b x = fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
  unfold pd
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- Symmetry of second partial derivatives for a `C²` function on an open set. -/
theorem pd_pd_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set R7}
    (hU : IsOpen U) {v : R7 → F} (hv : ContDiffOn ℝ 2 v U) (i j : Fin 7) {x : R7} (hx : x ∈ U) :
    pd (pd v i) j x = pd (pd v j) i x := by
  have hc : ContDiffAt ℝ 2 v x := hv.contDiffAt (hU.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [pd_pd_eq hd, pd_pd_eq hd]
  exact (hc.isSymmSndFDerivAt (by simp)) _ _


/-- **Differentiated equation.** If `v ∈ C²` solves `∑ⱼ (Aⱼ + Eⱼ)∂ⱼv + Bv = F` on the open set
`U` with `A, E, B, F` differentiable, then `w = ∂ₑv` solves
`∑ⱼ (Aⱼ + Eⱼ)∂ⱼw + Bw = ∂ₑF - ∑ⱼ (∂ₑAⱼ + ∂ₑEⱼ)∂ⱼv - (∂ₑB)v` on `U`.
Proof: differentiate the identity (it holds on a neighbourhood of every point of `U`:
`Filter.EventuallyEq.fderiv_eq`), product rule (`fderiv_clm_apply`, `fderiv_sum`), and
`pd_pd_comm`. -/
theorem diff_equation {U : Set R7} (hU : IsOpen U) {A E : Fin 7 → R7 → (VN →L[ℝ] WR)}
    {B : R7 → (VN →L[ℝ] WR)} {v : R7 → VN} {F : R7 → WR}
    (hA : ∀ j, DifferentiableOn ℝ (A j) U) (hE : ∀ j, DifferentiableOn ℝ (E j) U)
    (hB : DifferentiableOn ℝ B U) (hv : ContDiffOn ℝ 2 v U)
    (heq : ∀ x ∈ U, ∑ j, (A j x + E j x) (pd v j x) + B x (v x) = F x) (e : Fin 7) :
    ∀ x ∈ U, ∑ j, (A j x + E j x) (pd (pd v e) j x) + B x (pd v e x) =
      pd F e x - ∑ j, (pd (A j) e x + pd (E j) e x) (pd v j x) - pd B e x (v x) := by
  intro x hx
  have hn : U ∈ 𝓝 x := hU.mem_nhds hx
  have hc : ContDiffAt ℝ 2 v x := hv.contDiffAt hn
  have hd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hvd : HasFDerivAt v (fderiv ℝ v x) x := (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hpv : ∀ j, HasFDerivAt (pd v j) (fderiv ℝ (pd v j) x) x := fun j =>
    (hd.clm_apply (differentiableAt_const _)).hasFDerivAt
  have hAE : ∀ j, HasFDerivAt (fun y => A j y + E j y) (fderiv ℝ (A j) x + fderiv ℝ (E j) x) x :=
    fun j => ((hA j x hx).differentiableAt hn).hasFDerivAt.add ((hE j x hx).differentiableAt hn).hasFDerivAt
  have hBd : HasFDerivAt B (fderiv ℝ B x) x := ((hB x hx).differentiableAt hn).hasFDerivAt
  have hG := (HasFDerivAt.sum (u := Finset.univ) fun j _ => (hAE j).clm_apply (hpv j)).add
    (hBd.clm_apply hvd)
  have hGF : fderiv ℝ (fun y => ∑ j ∈ Finset.univ, (A j y + E j y) (pd v j y) + B y (v y)) x =
      fderiv ℝ F x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem hn fun y hy => heq y hy)
  have key : pd F e x = ∑ j, ((A j x + E j x) (pd (pd v j) e x) +
      (pd (A j) e x + pd (E j) e x) (pd v j x)) + (B x (pd v e x) + pd B e x (v x)) := by
    have := congrArg (fun L => L (EuclideanSpace.single e 1)) (hGF.symm.trans hG.fderiv)
    rw [show pd F e x = fderiv ℝ F x (EuclideanSpace.single e 1) from rfl, this]
    simp
    rfl
  have hsym : ∀ j, pd (pd v j) e x = pd (pd v e) j x := fun j => pd_pd_comm hU hv j e hx
  simp only [hsym] at key
  rw [key, Finset.sum_add_distrib]
  abel


/-- **Bootstrap (induction on `m`, fixed dimension).** With the threshold `ε₀` of
`dirac_step_lin`: if `E, B, F ∈ C^{m+1,α}` and `v ∈ C^{1,α}` solves the system, then
`v ∈ C^{m+2,α}`. Proof: induction on `m`; `m = 0` is `dirac_step_lin`. Step: the induction
hypothesis gives `v ∈ C^{m+2,α}`; for each `e`, `w = ∂ₑv ∈ C^{1,α}` solves the differentiated
system (`diff_equation`) whose right-hand side is `C^{m+1,α}` (`HC.sub`, `HC.sum`, `HC.bilin`
with the evaluation pairing `ContinuousLinearMap.apply`; `∂ₑA` smooth: `HC.of_contDiffOn`); the
induction hypothesis applied to `w` gives `w ∈ C^{m+2,α}`; hence `v ∈ C^{m+3,α}`. -/
theorem dirac_step_lin_all {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ ε₀ > 0, ∀ (m : ℕ) {U : Set R7} {A E : Fin 7 → R7 → (VN →L[ℝ] WR)}
      {K : Fin 7 → R7 → (WR →L[ℝ] VN)}
      {g : R7 → Matrix (Fin 7) (Fin 7) ℝ} {B : R7 → (VN →L[ℝ] WR)} {v : R7 → VN} {F : R7 → WR},
      DiracStruct lam Lam A K g U → (∀ x ∈ U, ∀ j, ‖E j x‖ ≤ ε₀) →
      (∀ j, HC α (m + 1) U (E j)) → HC α (m + 1) U B → HC α (m + 1) U F → HC α 1 U v →
      (∀ x ∈ U, ∑ j, (A j x + E j x) (pd v j x) + B x (v x) = F x) →
      HC α (m + 2) U v := by
  obtain ⟨ε₀, hε₀, H1⟩ := dirac_step_lin (N := N) (R := R) hα hα1 hlam
  refine ⟨ε₀, hε₀, fun m => ?_⟩
  have hα1' : α ≤ 1 := hα1.le
  induction m with
  | zero => exact fun hS hsm hE hB hF hv heq => H1 hS hsm hE hB hF hv heq
  | succ m ih =>
    intro U A E K g B v F hS hsm hE hB hF hv heq
    have hU := hS.open_
    have hv2 : HC α (m + 2) U v := ih hS hsm (fun j => (hE j).of_succ hU hα1')
      (hB.of_succ hU hα1') (hF.of_succ hU hα1') hv heq
    have hAs : ∀ j k, HC α k U (A j) := fun j k => HC.of_contDiffOn hU hα1' (hS.smoothA j)
    have hC2 : ContDiffOn ℝ 2 v U := by
      have := (hv2.of_le hU hα1' (k := 2) (by omega)).contDiffOn hU
      exact_mod_cast this
    refine ⟨hv2.1, fun e => ?_⟩
    have hw1 : HC α 1 U (pd v e) := (hv2.2 e).of_le hU hα1' (by omega)
    have hdeq := diff_equation hU (fun j => (hAs j 1).1) (fun j => (hE j).1) hB.1 hC2 heq e
    have hpv : ∀ j, HC α (m + 1) U (pd v j) := fun j => hv2.2 j
    have hF' : HC α (m + 1) U (fun x => pd F e x - ∑ j, (pd (A j) e x + pd (E j) e x) (pd v j x) -
        pd B e x (v x)) := by
      refine ((hF.2 e).sub hU (HC.sum hU hα1' Finset.univ fun j _ => ?_)).sub hU ?_
      · exact HC.bilin hU hα1' (ContinuousLinearMap.apply ℝ WR) (hpv j)
          (((hAs j (m + 2)).2 e).add hU ((hE j).2 e))
      · exact HC.bilin hU hα1' (ContinuousLinearMap.apply ℝ WR) (hv2.of_succ hU hα1') (hB.2 e)
    exact ih hS hsm (fun j => (hE j).of_succ hU hα1') (hB.of_succ hU hα1') hF' hw1 hdeq

/-- **Quasilinear regularity.** With `ε₀` of `dirac_step_lin_all`: let `Ê, B̂, f̂` be smooth on
`U ×ˢ O` (`O` open), `u ∈ C^{1,α}(U)` with values in `O`, `‖Ê(p, u(p))‖ ≤ ε₀`, solving
`∑ⱼ (Aⱼ + Êⱼ(p,u))∂ⱼu + B̂(p,u)u = f̂(p,u)`. Then `u` is `C^∞` on `U`.
Proof: `HC α (m+1) U u` for all `m` by induction (`HC.comp` makes the coefficients `C^{m+1,α}`,
then `dirac_step_lin_all`), and `HC.contDiffOn_infty`. -/
theorem quasilinear_regularity {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam : ℝ}
    (hlam : 0 < lam) :
    ∃ ε₀ > 0, ∀ {U : Set R7} {O : Set VN} {A : Fin 7 → R7 → (VN →L[ℝ] WR)}
      {K : Fin 7 → R7 → (WR →L[ℝ] VN)} {g : R7 → Matrix (Fin 7) (Fin 7) ℝ}
      {Eh : Fin 7 → R7 → VN → (VN →L[ℝ] WR)} {Bh : R7 → VN → (VN →L[ℝ] WR)}
      {fh : R7 → VN → WR} {u : R7 → VN},
      DiracStruct lam Lam A K g U → IsOpen O →
      (∀ j, ContDiffOn ℝ ∞ (fun q : R7 × VN => Eh j q.1 q.2) (U ×ˢ O)) →
      ContDiffOn ℝ ∞ (fun q : R7 × VN => Bh q.1 q.2) (U ×ˢ O) →
      ContDiffOn ℝ ∞ (fun q : R7 × VN => fh q.1 q.2) (U ×ˢ O) →
      HC α 1 U u → (∀ p ∈ U, u p ∈ O) → (∀ p ∈ U, ∀ j, ‖Eh j p (u p)‖ ≤ ε₀) →
      (∀ p ∈ U, ∑ j, (A j p + Eh j p (u p)) (pd u j p) + Bh p (u p) (u p) = fh p (u p)) →
      ContDiffOn ℝ ∞ u U := by
  obtain ⟨ε₀, hε₀, H⟩ := dirac_step_lin_all (N := N) (R := R) hα hα1 hlam
  refine ⟨ε₀, hε₀, ?_⟩
  intro U O A K g Eh Bh fh u hS hO hE hB hf hu huO hsmall heq
  have hU := hS.open_
  have hα1' : α ≤ 1 := hα1.le
  have hUO : IsOpen (U ×ˢ O) := hU.prod hO
  have hmem : ∀ p ∈ U, (p, u p) ∈ U ×ˢ O := fun p hp => ⟨hp, huO p hp⟩
  have key : ∀ m : ℕ, HC α (m + 1) U u := by
    intro m
    induction m with
    | zero => exact hu
    | succ m ih =>
      have hE' : ∀ j, HC α (m + 1) U (fun p => Eh j p (u p)) := fun j =>
        HC.comp hU hα1' hUO (hE j) ih hmem
      have hB' : HC α (m + 1) U (fun p => Bh p (u p)) := HC.comp hU hα1' hUO hB ih hmem
      have hf' : HC α (m + 1) U (fun p => fh p (u p)) := HC.comp hU hα1' hUO hf ih hmem
      exact H m hS hsmall hE' hB' hf' hu heq
  refine HC.contDiffOn_infty (α := α) hU fun m => ?_
  cases m with
  | zero => exact (key 0).of_succ hU hα1'
  | succ m => exact key m

end Existence
end EinsteinSmallDiameter
