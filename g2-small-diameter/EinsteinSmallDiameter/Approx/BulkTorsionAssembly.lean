import EinsteinSmallDiameter.Approx.TStdSmoothAux
import EinsteinSmallDiameter.Approx.VerifyAux

/-!
# Assembly of the bulk torsion bound `bt_tStd_bound`

`DIter`: frame derivatives in the coordinates of `ℝ⁶` (`efdIter_eq_DIter'`), calculus of `DIter` (linear maps, sums, chain rule of
order `≤ 2`), the decomposition `DIter_tStd` of `t = β∧J₀ + Σ(dh_F)_∥∧χ_F + m̃𝒜(c)`, and `bt_tStd_assembly`: the bound of `t`
from the bounds of `β`, `(dh_F)_∥`, `c_F − 1` (statements `CFBoundStmt`, `BetaBoundStmt`, `ParBoundStmt` = the three analytic lemmas of
`BulkTorsion.lean`). Also `bt_eps_formula`, `bt_eps_small`.
-/

open scoped ContDiff Manifold Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv Curv.CS Curv.CD

section Calc

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The frame field `E_a` as a function of the coordinates `z ∈ ℝ⁶`. -/
noncomputable def Xf (P : Params) (a : Fin 6) (z : E6) : E6 := frameVec P (toE6.symm z) a

/-- Iterated frame derivative of a function on `ℝ⁶` (coordinate version of `efdIter`). -/
noncomputable def DIter (P : Params) : List (Fin 6) → (E6 → V) → E6 → V
  | [], g => g
  | a :: l, g => fun z ↦ fderiv ℝ (DIter P l g) z (Xf P a z)

theorem efdIter_eq_DIter (P : Params) (l : List (Fin 6)) (f : H → V) (z : E6) :
    efdIter P l f (toE6.symm z) = DIter P l (f ∘ toE6.symm) z := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    have h : (efdIter P l f) ∘ toE6.symm = DIter P l (f ∘ toE6.symm) := funext fun w ↦ ih w
    simp only [efdIter, efd, DIter, Xf, h, Equiv.apply_symm_apply]

theorem DIter_contDiffAt (P : Params) {U : Set E6} (g : E6 → V) (hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g z) :
    ∀ (l : List (Fin 6)), ∀ z ∈ U, ContDiffAt ℝ ∞ (DIter P l g) z := by
  intro l
  induction l with
  | nil => exact hg
  | cons a l ih =>
    intro z hz
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (DIter P l g)) z := (ih z hz).fderiv_right (m := ∞) (by simp)
    exact h1.clm_apply (contDiff_frameVec P a).contDiffAt

theorem DIter_clm (P : Params) {U : Set E6} (hU : IsOpen U) (g : E6 → V) (L : V →L[ℝ] W)
    (hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g z) :
    ∀ (l : List (Fin 6)), ∀ z ∈ U, DIter P l (fun w ↦ L (g w)) z = L (DIter P l g z) := by
  intro l
  induction l with
  | nil => intro z hz; rfl
  | cons a l ih =>
    intro z hz
    have hev : DIter P l (fun w ↦ L (g w)) =ᶠ[nhds z] fun w ↦ L (DIter P l g w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw ↦ ih w hw)
    have hd : DifferentiableAt ℝ (DIter P l g) z :=
      ((DIter_contDiffAt P g hg l z hz).differentiableAt (by simp))
    show fderiv ℝ (DIter P l (fun w ↦ L (g w))) z (Xf P a z) = L (fderiv ℝ (DIter P l g) z (Xf P a z))
    rw [hev.fderiv_eq]
    have : (fun w ↦ L (DIter P l g w)) = L ∘ DIter P l g := rfl
    rw [this, fderiv_comp z L.differentiableAt hd, L.fderiv]
    rfl

theorem DIter_add (P : Params) {U : Set E6} (hU : IsOpen U) (g h : E6 → V)
    (hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g z) (hh : ∀ z ∈ U, ContDiffAt ℝ ∞ h z) :
    ∀ (l : List (Fin 6)), ∀ z ∈ U, DIter P l (fun w ↦ g w + h w) z = DIter P l g z + DIter P l h z := by
  intro l
  induction l with
  | nil => intro z hz; rfl
  | cons a l ih =>
    intro z hz
    have hev : DIter P l (fun w ↦ g w + h w) =ᶠ[nhds z] fun w ↦ DIter P l g w + DIter P l h w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw ↦ ih w hw)
    have hd1 : DifferentiableAt ℝ (DIter P l g) z :=
      ((DIter_contDiffAt P g hg l z hz).differentiableAt (by simp))
    have hd2 : DifferentiableAt ℝ (DIter P l h) z :=
      ((DIter_contDiffAt P h hh l z hz).differentiableAt (by simp))
    show fderiv ℝ (DIter P l (fun w ↦ g w + h w)) z (Xf P a z) =
      fderiv ℝ (DIter P l g) z (Xf P a z) + fderiv ℝ (DIter P l h) z (Xf P a z)
    rw [hev.fderiv_eq]
    exact congrArg (fun A => A (Xf P a z)) (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv

theorem DIter_smul (P : Params) {U : Set E6} (hU : IsOpen U) (g : E6 → V) (c : ℝ)
    (hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g z) :
    ∀ (l : List (Fin 6)), ∀ z ∈ U, DIter P l (fun w ↦ c • g w) z = c • DIter P l g z := by
  intro l z hz
  exact DIter_clm P hU g (c • ContinuousLinearMap.id ℝ V) hg l z hz

theorem DIter_sum (P : Params) {U : Set E6} (hU : IsOpen U) {ι : Type*} (s : Finset ι) (g : ι → E6 → V)
    (hg : ∀ i, ∀ z ∈ U, ContDiffAt ℝ ∞ (g i) z) :
    ∀ (l : List (Fin 6)), ∀ z ∈ U, DIter P l (fun w ↦ ∑ i ∈ s, g i w) z = ∑ i ∈ s, DIter P l (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro l
    induction l with
    | nil => intro z hz; simp [DIter]
    | cons a l ih =>
      intro z hz
      have : (fun w : E6 ↦ ∑ i ∈ (∅ : Finset ι), g i w) = fun _ ↦ (0 : V) := by funext w; simp
      rw [this]
      show fderiv ℝ (DIter P l (fun _ ↦ (0 : V))) z (Xf P a z) = _
      have h0 : DIter P l (fun _ ↦ (0 : V)) = fun _ ↦ 0 := by
        clear ih
        induction l with
        | nil => rfl
        | cons b l ihl => funext w; simp [DIter, ihl]
      simp [h0]
  | insert j s hj ih =>
    intro l z hz
    have hs : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun w ↦ ∑ i ∈ s, g i w) z :=
      fun z hz ↦ ContDiffAt.sum fun i _ ↦ hg i z hz
    have e : (fun w ↦ ∑ i ∈ insert j s, g i w) = fun w ↦ g j w + ∑ i ∈ s, g i w := by
      funext w; rw [Finset.sum_insert hj]
    rw [e, DIter_add P hU (g j) _ (hg j) hs l z hz, ih l z hz, Finset.sum_insert hj]


theorem DIter_add_const (P : Params) (g : E6 → V) (k : V) :
    ∀ (l : List (Fin 6)), l ≠ [] → DIter P l (fun w ↦ g w + k) = DIter P l g := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _
    cases l with
    | nil =>
      funext z
      show fderiv ℝ (fun w ↦ g w + k) z (Xf P a z) = fderiv ℝ g z (Xf P a z)
      rw [fderiv_add_const]
    | cons b l' =>
      funext z
      show fderiv ℝ (DIter P (b :: l') (fun w ↦ g w + k)) z (Xf P a z) =
        fderiv ℝ (DIter P (b :: l') g) z (Xf P a z)
      rw [ih (by simp)]

/-- Chain rule, order one. -/
theorem DIter_comp_one (P : Params) {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (g : C → W) (c : E6 → C)
    (z : E6) (hg : DifferentiableAt ℝ g (c z)) (hc : DifferentiableAt ℝ c z) (a : Fin 6) :
    DIter P [a] (fun w ↦ g (c w)) z = fderiv ℝ g (c z) (DIter P [a] c z) := by
  show fderiv ℝ (fun w ↦ g (c w)) z (Xf P a z) = fderiv ℝ g (c z) (fderiv ℝ c z (Xf P a z))
  have := fderiv_comp z hg hc
  have e : (fun w ↦ g (c w)) = g ∘ c := rfl
  rw [e, this]
  rfl

/-- Chain rule, order two. -/
theorem DIter_comp_two (P : Params) {U : Set E6} (hU : IsOpen U) {C : Type*} [NormedAddCommGroup C]
    [NormedSpace ℝ C] (g : C → W) (c : E6 → C)
    (hc : ∀ z ∈ U, ContDiffAt ℝ ∞ c z) (hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g (c z))
    (z : E6) (hz : z ∈ U) (a b : Fin 6) :
    DIter P [a, b] (fun w ↦ g (c w)) z =
      fderiv ℝ (fderiv ℝ g) (c z) (DIter P [a] c z) (DIter P [b] c z) +
        fderiv ℝ g (c z) (DIter P [a, b] c z) := by
  have hev : DIter P [b] (fun w ↦ g (c w)) =ᶠ[nhds z] fun w ↦ fderiv ℝ g (c w) (DIter P [b] c w) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw ↦
      DIter_comp_one P g c w ((hg w hw).differentiableAt (by simp)) ((hc w hw).differentiableAt (by simp)) b)
  show fderiv ℝ (DIter P [b] (fun w ↦ g (c w))) z (Xf P a z) = _
  rw [hev.fderiv_eq]
  have hcz : DifferentiableAt ℝ c z := (hc z hz).differentiableAt (by simp)
  have hgz : ContDiffAt ℝ ∞ g (c z) := hg z hz
  have h1 : HasFDerivAt (fun w ↦ fderiv ℝ g (c w))
      ((fderiv ℝ (fderiv ℝ g) (c z)).comp (fderiv ℝ c z)) z := by
    have hd : DifferentiableAt ℝ (fderiv ℝ g) (c z) :=
      (hgz.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    exact hd.hasFDerivAt.comp z hcz.hasFDerivAt
  have hη : DifferentiableAt ℝ (DIter P [b] c) z := by
    have := DIter_contDiffAt P c hc [b] z hz
    exact this.differentiableAt (by simp)
  have h2 := h1.clm_apply hη.hasFDerivAt
  rw [h2.fderiv]
  show _ = _ + _
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]
  rfl

/-- Bound for the second derivative term through `iteratedFDeriv 2`. -/
theorem norm_fderiv_fderiv_le {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (g : C → W) (x : C)
    (u v : C) : ‖fderiv ℝ (fderiv ℝ g) x u v‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ * (‖u‖ * ‖v‖) := by
  have h := iteratedFDeriv_two_apply (𝕜 := ℝ) g x ![u, v]
  have h2 := (iteratedFDeriv ℝ 2 g x).le_opNorm ![u, v]
  rw [h] at h2
  simpa [Fin.prod_univ_two] using h2

/-- `u ↦ u ∧ J₀` as a continuous linear map `Λ² → Λ⁴`. -/
noncomputable def clmB1 : Alt 2 →L[ℝ] Alt 4 := LinearMap.toContinuousLinearMap
  { toFun := fun u ↦ w22 u J0s
    map_add' := fun u v ↦ by unfold w22; exact ContinuousAlternatingMap.wedge_add_left _ _ _
    map_smul' := fun c u ↦ by
      simp only [RingHom.id_apply]; unfold w22; exact ContinuousAlternatingMap.wedge_smul_left _ _ _ }

/-- `u ↦ u ∧ χ_F` as a continuous linear map `Λ¹ → Λ⁴`. -/
noncomputable def clmB2 (F : Fin 4) : Alt 1 →L[ℝ] Alt 4 := LinearMap.toContinuousLinearMap
  { toFun := fun u ↦ w13 u (chis F)
    map_add' := fun u v ↦ by unfold w13; exact ContinuousAlternatingMap.wedge_add_left _ _ _
    map_smul' := fun c u ↦ by
      simp only [RingHom.id_apply]; unfold w13; exact ContinuousAlternatingMap.wedge_smul_left _ _ _ }

theorem clmB1_apply (u : Alt 2) : clmB1 u = w22 u J0s := rfl
theorem clmB2_apply (F : Fin 4) (u : Alt 1) : clmB2 F u = w13 u (chis F) := rfl

/-- The good open set. -/
def goodSet (P : Params) (δ : ℝ) : Set E6 :=
  {z | 0 < rmin P.L2 P.L3 P.LT (toE6.symm z) ∧ cvec P (toE6.symm z) ∈ Metric.ball (1 : Fin 4 → ℝ) δ}

theorem cvec_smooth_of_rmin (P : Params) (h23 : P.L2 = P.L3) (z : E6)
    (hz : 0 < rmin P.L2 P.L3 P.LT (toE6.symm z)) :
    ContDiffAt ℝ ∞ (fun w : E6 => cvec P (toE6.symm w)) z :=
  contDiffAt_pi.2 fun F => cF_smooth_of_rmin P h23 (famOf F) z hz

theorem isOpen_goodSet (P : Params) (h23 : P.L2 = P.L3) (δ : ℝ) : IsOpen (goodSet P δ) := by
  have h0 : IsOpen {z : E6 | 0 < rmin P.L2 P.L3 P.LT (toE6.symm z)} :=
    isOpen_lt continuous_const
      ((continuous_rmin P.L2_pos P.L3_pos P.LT_pos).comp continuous_toE6_symm)
  have hc : ContinuousOn (fun w : E6 => cvec P (toE6.symm w)) {z : E6 | 0 < rmin P.L2 P.L3 P.LT (toE6.symm z)} :=
    fun z hz => (cvec_smooth_of_rmin P h23 z hz).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage h0 Metric.isOpen_ball

theorem DIter_tStd (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) (δ : ℝ)
    (hpos : ∀ c ∈ Metric.ball (1 : Fin 4 → ℝ) δ, IsPositive (stdForm c))
    (l : List (Fin 6)) (z : E6) (hz : z ∈ goodSet I.P δ) :
    DIter I.P l (tStd I ∘ toE6.symm) z =
      clmB1 (DIter I.P l (fun w ↦ betaStd I (toE6.symm w)) z) +
        ∑ F : Fin 4, clmB2 F (DIter I.P l (fun w ↦ parStd I.P F (toE6.symm w)) z) +
        Scales.mt I.P • DIter I.P l (fun w ↦ aStd (cvec I.P (toE6.symm w))) z := by
  have hU := isOpen_goodSet I.P h23 δ
  have hβ : ∀ z ∈ goodSet I.P δ, ContDiffAt ℝ ∞ (fun w : E6 => betaStd I (toE6.symm w)) z :=
    fun z hz => betaStd_smooth I hF h23 z hz.1
  have hp : ∀ F : Fin 4, ∀ z ∈ goodSet I.P δ, ContDiffAt ℝ ∞ (fun w : E6 => parStd I.P F (toE6.symm w)) z :=
    fun F z hz => parStd_smooth I.P h23 F z hz.1
  have hA : ∀ z ∈ goodSet I.P δ, ContDiffAt ℝ ∞ (fun w : E6 => aStd (cvec I.P (toE6.symm w))) z :=
    fun z hz => aStd_cvec_smooth I.P h23 z hz.1 (hpos _ hz.2)
  have e : (tStd I ∘ toE6.symm) = fun w ↦ (clmB1 (betaStd I (toE6.symm w)) +
      ∑ F : Fin 4, clmB2 F (parStd I.P F (toE6.symm w))) + Scales.mt I.P • aStd (cvec I.P (toE6.symm w)) := rfl
  have hB1 : ∀ z ∈ goodSet I.P δ, ContDiffAt ℝ ∞ (fun w : E6 => clmB1 (betaStd I (toE6.symm w))) z :=
    fun z hz => clmB1.contDiff.contDiffAt.comp z (hβ z hz)
  have hB2 : ∀ F : Fin 4, ∀ z ∈ goodSet I.P δ,
      ContDiffAt ℝ ∞ (fun w : E6 => clmB2 F (parStd I.P F (toE6.symm w))) z :=
    fun F z hz => (clmB2 F).contDiff.contDiffAt.comp z (hp F z hz)
  have hS : ∀ z ∈ goodSet I.P δ, ContDiffAt ℝ ∞ (fun w : E6 =>
      ∑ F : Fin 4, clmB2 F (parStd I.P F (toE6.symm w))) z :=
    fun z hz => ContDiffAt.sum fun F _ => hB2 F z hz
  have hg : ∀ z ∈ goodSet I.P δ, ContDiffAt ℝ ∞ (fun w : E6 => clmB1 (betaStd I (toE6.symm w)) +
      ∑ F : Fin 4, clmB2 F (parStd I.P F (toE6.symm w))) z :=
    fun z hz => (hB1 z hz).add (hS z hz)
  rw [e]
  rw [DIter_add I.P hU _ _ hg (fun z hz => (hA z hz).const_smul _) l z hz]
  rw [DIter_add I.P hU _ _ hB1 hS l z hz, DIter_sum I.P hU Finset.univ _ hB2 l z hz,
    DIter_clm I.P hU _ clmB1 hβ l z hz, DIter_smul I.P hU _ _ hA l z hz]
  rw [Finset.sum_congr rfl (fun F _ => DIter_clm I.P hU _ (clmB2 F) (hp F) l z hz)]

theorem efdIter_eq_DIter' (P : Params) (l : List (Fin 6)) (f : H → V) (y : H) :
    efdIter P l f y = DIter P l (fun w ↦ f (toE6.symm w)) (toE6 y) := by
  have := efdIter_eq_DIter P l f (toE6 y)
  rwa [Equiv.symm_apply_apply] at this

/-- Bound on `DIter l (𝒜∘c)`. -/
theorem DIter_As_bound (P : Params) (h23 : P.L2 = P.L3) (δ K Cc E ρ : ℝ) (hK0 : 0 ≤ K) (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (hρ : 0 ≤ ρ)
    (hsm : ContDiffOn ℝ ∞ aStd (Metric.ball (1 : Fin 4 → ℝ) δ))
    (hK : ∀ c ∈ Metric.ball (1 : Fin 4 → ℝ) δ, ‖aStd c‖ ≤ K * ‖c - 1‖ ∧
        ‖fderiv ℝ aStd c‖ ≤ K ∧ ‖iteratedFDeriv ℝ 2 aStd c‖ ≤ K)
    (y : H) (hr : 0 < rmin P.L2 P.L3 P.LT y) (hnear : cvec P y ∈ Metric.ball (1 : Fin 4 → ℝ) δ)
    (hcb : ∀ (F : Fin 4) (l : List (Fin 6)), l.length ≤ 2 →
      ‖efdIter P l (fun y ↦ cF P (famOf F) y - 1) y‖ ≤ Cc * E * ρ ^ l.length)
    (l : List (Fin 6)) (hl : l.length ≤ 2) :
    ‖DIter P l (fun w ↦ aStd (cvec P (toE6.symm w))) (toE6 y)‖ ≤ K * (|Cc| + Cc ^ 2) * E * ρ ^ l.length := by
  set z0 := toE6 y with hz0
  have hsy : toE6.symm z0 = y := Equiv.symm_apply_apply _ _
  set U := goodSet P δ with hUdef
  have hU : IsOpen U := isOpen_goodSet P h23 δ
  have hzU : z0 ∈ U := by rw [hUdef]; exact ⟨by rw [hsy]; exact hr, by rw [hsy]; exact hnear⟩
  set c : E6 → (Fin 4 → ℝ) := fun w ↦ cvec P (toE6.symm w) with hc
  have hcs : ∀ z ∈ U, ContDiffAt ℝ ∞ c z := fun z hz ↦ cvec_smooth_of_rmin P h23 z hz.1
  have hgs : ∀ z ∈ U, ContDiffAt ℝ ∞ aStd (c z) :=
    fun z hz ↦ hsm.contDiffAt (Metric.isOpen_ball.mem_nhds hz.2)
  have hcz : c z0 ∈ Metric.ball (1 : Fin 4 → ℝ) δ := by simpa [hc, hsy] using hnear
  -- the vector `c - 1`
  set c1 : E6 → (Fin 4 → ℝ) := fun w ↦ c w - 1 with hc1
  have hc1s : ∀ z ∈ U, ContDiffAt ℝ ∞ c1 z := fun z hz ↦ (hcs z hz).sub contDiffAt_const
  have hcc : c = fun w ↦ c1 w + 1 := by funext w; simp [hc1]
  have hcomp : ∀ (l : List (Fin 6)), l.length ≤ 2 → ‖DIter P l c1 z0‖ ≤ |Cc| * E * ρ ^ l.length := by
    intro l hl
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun F ↦ ?_
    have h1 := DIter_clm P hU c1 (ContinuousLinearMap.proj F) hc1s l z0 hzU
    have h2 := hcb F l hl
    rw [efdIter_eq_DIter'] at h2
    have h3 : DIter P l c1 z0 F = DIter P l (fun w ↦ cF P (famOf F) (toE6.symm w) - 1) z0 :=
      h1.symm
    rw [Real.norm_eq_abs, h3, ← Real.norm_eq_abs]
    refine h2.trans ?_
    have : Cc * E * ρ ^ l.length ≤ |Cc| * E * ρ ^ l.length := by
      have : 0 ≤ E * ρ ^ l.length := by positivity
      nlinarith [le_abs_self Cc]
    exact this
  have hK1 := hK _ hcz
  rcases l with _ | ⟨a, _ | ⟨b, l'⟩⟩
  · -- order 0
    have h0 := hcomp [] (by simp)
    simp only [DIter, List.length_nil, pow_zero, mul_one] at h0 ⊢
    have hz1 : c z0 - 1 = c1 z0 := rfl
    calc ‖aStd (cvec P (toE6.symm z0))‖ ≤ K * ‖c z0 - 1‖ := hK1.1
      _ ≤ K * (|Cc| * E) := mul_le_mul_of_nonneg_left (by rw [hz1]; exact h0) hK0
      _ ≤ K * (|Cc| + Cc ^ 2) * E := by nlinarith [mul_nonneg hK0 hE0, sq_nonneg Cc, abs_nonneg Cc, mul_nonneg (mul_nonneg hK0 hE0) (sq_nonneg Cc)]
  · -- order 1
    have hd := DIter_comp_one P aStd c z0 ((hgs z0 hzU).differentiableAt (by simp))
      ((hcs z0 hzU).differentiableAt (by simp)) a
    have h1 : DIter P [a] c z0 = DIter P [a] c1 z0 := by
      rw [hcc, DIter_add_const P c1 1 [a] (by simp)]
    have h2 := hcomp [a] (by simp)
    simp only [List.length_singleton, pow_one] at h2 ⊢
    rw [hd, h1]
    calc ‖fderiv ℝ aStd (c z0) (DIter P [a] c1 z0)‖ ≤ ‖fderiv ℝ aStd (c z0)‖ * ‖DIter P [a] c1 z0‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * (|Cc| * E * ρ) := mul_le_mul hK1.2.1 h2 (norm_nonneg _) hK0
      _ ≤ K * (|Cc| + Cc ^ 2) * E * ρ := by
          have : 0 ≤ K * E * ρ := by positivity
          nlinarith [mul_nonneg this (sq_nonneg Cc), mul_nonneg this (abs_nonneg Cc)]
  · -- order 2
    have hl2 : l' = [] := by
      cases l' with
      | nil => rfl
      | cons x t => simp at hl
    subst hl2
    have hd := DIter_comp_two P hU aStd c hcs hgs z0 hzU a b
    have h1 : DIter P [a] c z0 = DIter P [a] c1 z0 := by
      rw [hcc, DIter_add_const P c1 1 [a] (by simp)]
    have h1b : DIter P [b] c z0 = DIter P [b] c1 z0 := by
      rw [hcc, DIter_add_const P c1 1 [b] (by simp)]
    have h1ab : DIter P [a, b] c z0 = DIter P [a, b] c1 z0 := by
      rw [hcc, DIter_add_const P c1 1 [a, b] (by simp)]
    have ha := hcomp [a] (by simp)
    have hb := hcomp [b] (by simp)
    have hab := hcomp [a, b] (by simp)
    simp only [List.length_singleton, pow_one, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at ha hb hab ⊢
    rw [hd, h1, h1b, h1ab]
    have t1 : ‖fderiv ℝ (fderiv ℝ aStd) (c z0) (DIter P [a] c1 z0) (DIter P [b] c1 z0)‖ ≤
        K * ((|Cc| * E * ρ) * (|Cc| * E * ρ)) := by
      refine (norm_fderiv_fderiv_le aStd (c z0) _ _).trans ?_
      exact mul_le_mul hK1.2.2 (mul_le_mul ha hb (norm_nonneg _) (by positivity)) (by positivity) hK0
    have t2 : ‖fderiv ℝ aStd (c z0) (DIter P [a, b] c1 z0)‖ ≤ K * (|Cc| * E * ρ ^ 2) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hK1.2.1 hab (norm_nonneg _) hK0)
    refine (norm_add_le _ _).trans ?_
    have hρ2 : 0 ≤ ρ ^ 2 := by positivity
    have hq : (|Cc| * E * ρ) * (|Cc| * E * ρ) ≤ Cc ^ 2 * E * ρ ^ 2 := by
      have e2 : (|Cc| * E * ρ) * (|Cc| * E * ρ) = Cc ^ 2 * (E * E) * ρ ^ 2 := by
        rw [← sq_abs Cc]; ring
      rw [e2]
      have : E * E ≤ E := by nlinarith
      have : Cc ^ 2 * (E * E) ≤ Cc ^ 2 * E := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right this hρ2]
    nlinarith [mul_le_mul_of_nonneg_left hq hK0, mul_nonneg hK0 (mul_nonneg hE0 hρ2),
      mul_nonneg (mul_nonneg hK0 (mul_nonneg hE0 hρ2)) (sq_nonneg Cc)]

end Calc

variable {Is : ℕ → ConstructionInput}

/-- Statement of the lemma `bt_cF_bound`. -/
def CFBoundStmt (Is : ℕ → ConstructionInput) : Prop :=
    ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ∀ (F : Fin 4) (l : List (Fin 6)), l.length ≤ 2 →
        ‖efdIter (Is N).P l (fun y ↦ cF (Is N).P (famOf F) y - 1) y‖ ≤
          C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) *
            (varrho (Is N).P y)⁻¹ ^ l.length

/-- Statement of the lemma `bt_beta_bound`. -/
def BetaBoundStmt (Is : ℕ → ConstructionInput) : Prop :=
    ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ∀ l : List (Fin 6), l.length ≤ 2 →
        ‖efdIter (Is N).P l (betaStd (Is N)) y‖ ≤
          C * Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) *
            (varrho (Is N).P y)⁻¹ ^ l.length

/-- Statement of the lemma `bt_par_bound`. -/
def ParBoundStmt (Is : ℕ → ConstructionInput) : Prop :=
    ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ∀ (F : Fin 4) (l : List (Fin 6)), l.length ≤ 2 →
        ‖efdIter (Is N).P l (parStd (Is N).P F) y‖ ≤
          C * Scales.mt (Is N).P * Scales.ε (Is N).P * (varrho (Is N).P y)⁻¹ ^ l.length

theorem varrho_pos (P : Params) (y : H) (hr : 0 < rmin P.L2 P.L3 P.LT y) : 0 < varrho P y := by
  unfold varrho Scales.Lb
  exact lt_min hr (Real.sqrt_pos.mpr (mul_pos P.L2_pos P.L3_pos))

theorem mt_pos (P : Params) : 0 < Scales.mt P := by
  unfold Scales.mt
  have := P.LT_pos; have := P.L2_pos; have := P.L3_pos
  positivity

/-- **Assembly of `bt_tStd_bound`** from the bounds of `β`, `(dh_F)_∥` and `c_F − 1`. -/
theorem bt_tStd_assembly (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hepsS : ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → 0 < Scales.ε (Is N).P ∧ Scales.ε (Is N).P ≤ 1 / 3 ∧
      Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ≤ δ)
    (hc : CFBoundStmt Is) (hb : BetaBoundStmt Is) (hp : ParBoundStmt Is) :
    ∃ (C N₀ : ℝ), 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ∀ l : List (Fin 6), l.length ≤ 2 →
        ‖efdIter (Is N).P l (tStd (Is N)) y‖ ≤
          |Scales.τ₀ (Is N).P| * (C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) *
            (varrho (Is N).P y)⁻¹ ^ l.length := by
  obtain ⟨Cc, Nc, hc⟩ := hc
  obtain ⟨Cb, Nb, hb⟩ := hb
  obtain ⟨Cp, Np, hp⟩ := hp
  obtain ⟨δ, K, hδ, hK0, hsm, hK⟩ := bt_aStd_bound
  set δ' : ℝ := min 1 (δ / (|Cc| + 1)) with hδ'
  have hδ'pos : 0 < δ' := lt_min one_pos (by positivity)
  obtain ⟨Ne, hεs⟩ := hepsS δ' hδ'pos
  set Cs : ℝ := ‖clmB1‖ * |Cb| + ∑ F : Fin 4, ‖clmB2 F‖ * |Cp| + K * (|Cc| + Cc ^ 2) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨Cs / 2, max (max Nc Nb) (max Np Ne), by positivity, fun N hN y hy l hl ↦ ?_⟩
  have hNc : Nc ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNb : Nb ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNp : Np ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNe : Ne ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  set P := (Is N).P with hP
  have hLT := P.LT_pos
  have hr : 0 < rmin P.L2 P.L3 P.LT y := lt_of_lt_of_le (by positivity) hy
  have hvr := varrho_pos P y hr
  set ρ : ℝ := (varrho P y)⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := inv_nonneg.mpr hvr.le
  obtain ⟨hε0, hε3, hεδ⟩ := hεs N hNe
  set e := Scales.ε P with he
  set E := e * Real.log (1 / e) with hE
  have hlog1 : 1 ≤ Real.log (1 / e) := by
    have h3 : (3 : ℝ) ≤ 1 / e := by rw [le_div_iff₀ hε0]; linarith
    have := Real.log_le_log (by norm_num) h3
    have h4 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hE0 : 0 ≤ E := by positivity
  have hE1 : E ≤ 1 := hεδ.trans (min_le_left _ _)
  have heE : e ≤ E := by
    have : e * 1 ≤ e * Real.log (1 / e) := mul_le_mul_of_nonneg_left hlog1 hε0.le
    linarith
  have hm := mt_pos P
  set m := Scales.mt P with hmdef
  -- near
  have hnear : cvec P y ∈ Metric.ball (1 : Fin 4 → ℝ) δ := by
    rw [mem_ball_iff_norm, pi_norm_lt_iff hδ]
    intro F
    have h1 := hc N hNc y hy F [] (by simp)
    simp only [efdIter, List.length_nil, pow_zero, mul_one] at h1
    have h2 : |cF P (famOf F) y - 1| ≤ |Cc| * E := by
      rw [← Real.norm_eq_abs]
      refine h1.trans ?_
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hE0
    have h3 : |Cc| * E ≤ |Cc| * (δ / (|Cc| + 1)) :=
      mul_le_mul_of_nonneg_left (hεδ.trans (min_le_right _ _)) (abs_nonneg _)
    have h4 : |Cc| * (δ / (|Cc| + 1)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg Cc]
    simpa [cvec, Real.norm_eq_abs] using h2.trans_lt (h3.trans_lt h4)
  have hpos := fun c hcb ↦ (hK c hcb).1
  have hz0 : toE6 y ∈ goodSet P δ := by
    unfold goodSet
    simp only [Set.mem_setOf_eq, Equiv.symm_apply_apply]
    exact ⟨hr, hnear⟩
  have hid := DIter_tStd (Is N) (hF N) (hI.L2_eq_L3 N) δ (fun c hcb ↦ (hK c hcb).1) l (toE6 y) hz0
  have e0 : efdIter P l (tStd (Is N)) y = DIter P l (tStd (Is N) ∘ toE6.symm) (toE6 y) :=
    efdIter_eq_DIter' P l (tStd (Is N)) y
  have hβ' : ‖DIter P l (fun w ↦ betaStd (Is N) (toE6.symm w)) (toE6 y)‖ ≤ Cb * m * E * ρ ^ l.length := by
    rw [← efdIter_eq_DIter']; exact hb N hNb y hy l hl
  have hp' : ∀ F : Fin 4, ‖DIter P l (fun w ↦ parStd P F (toE6.symm w)) (toE6 y)‖ ≤
      Cp * m * e * ρ ^ l.length := by
    intro F; rw [← efdIter_eq_DIter']; exact hp N hNp y hy F l hl
  have hA := DIter_As_bound P (hI.L2_eq_L3 N) δ K Cc E ρ hK0 hE0 hE1 hρ0 hsm
    (fun c hcb ↦ (hK c hcb).2) y hr hnear (fun F l hl ↦ hc N hNc y hy F l hl) l hl
  rw [e0, hid]
  set n := l.length with hn
  have hQ : 0 ≤ m * E * ρ ^ n := by positivity
  have s1 : ‖clmB1 (DIter P l (fun w ↦ betaStd (Is N) (toE6.symm w)) (toE6 y))‖ ≤
      ‖clmB1‖ * (|Cb| * (m * E * ρ ^ n)) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hβ'.trans ?_) (norm_nonneg _))
    have : Cb * (m * E * ρ ^ n) ≤ |Cb| * (m * E * ρ ^ n) := mul_le_mul_of_nonneg_right (le_abs_self _) hQ
    linarith [this]
  have s2 : ∀ F : Fin 4, ‖clmB2 F (DIter P l (fun w ↦ parStd P F (toE6.symm w)) (toE6 y))‖ ≤
      ‖clmB2 F‖ * (|Cp| * (m * E * ρ ^ n)) := by
    intro F
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ((hp' F).trans ?_) (norm_nonneg _))
    have h1 : Cp * (m * e * ρ ^ n) ≤ |Cp| * (m * e * ρ ^ n) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h2 : |Cp| * (m * e * ρ ^ n) ≤ |Cp| * (m * E * ρ ^ n) :=
      mul_le_mul_of_nonneg_left (by gcongr) (abs_nonneg _)
    linarith [h1, h2]
  have s3 : ‖m • DIter P l (fun w ↦ aStd (cvec P (toE6.symm w))) (toE6 y)‖ ≤
      K * (|Cc| + Cc ^ 2) * (m * E * ρ ^ n) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
    calc m * ‖DIter P l (fun w ↦ aStd (cvec P (toE6.symm w))) (toE6 y)‖
        ≤ m * (K * (|Cc| + Cc ^ 2) * E * ρ ^ n) := mul_le_mul_of_nonneg_left hA hm.le
      _ = K * (|Cc| + Cc ^ 2) * (m * E * ρ ^ n) := by ring
  have hτ : |Scales.τ₀ P| = 2 * m := by
    unfold Scales.τ₀
    rw [abs_mul, abs_neg, abs_two, abs_of_pos hm]
  rw [hτ]
  have n1 := norm_add_le (clmB1 (DIter P l (fun w ↦ betaStd (Is N) (toE6.symm w)) (toE6 y)) +
    ∑ F : Fin 4, clmB2 F (DIter P l (fun w ↦ parStd P F (toE6.symm w)) (toE6 y)))
    (m • DIter P l (fun w ↦ aStd (cvec P (toE6.symm w))) (toE6 y))
  have n2 := norm_add_le (clmB1 (DIter P l (fun w ↦ betaStd (Is N) (toE6.symm w)) (toE6 y)))
    (∑ F : Fin 4, clmB2 F (DIter P l (fun w ↦ parStd P F (toE6.symm w)) (toE6 y)))
  have n3 := norm_sum_le Finset.univ (fun F : Fin 4 ↦ clmB2 F (DIter P l (fun w ↦ parStd P F (toE6.symm w)) (toE6 y)))
  have n4 : ∑ F : Fin 4, ‖clmB2 F (DIter P l (fun w ↦ parStd P F (toE6.symm w)) (toE6 y))‖ ≤
      ∑ F : Fin 4, ‖clmB2 F‖ * (|Cp| * (m * E * ρ ^ n)) := Finset.sum_le_sum fun F _ ↦ s2 F
  refine le_trans (b := ‖clmB1‖ * (|Cb| * (m * E * ρ ^ n)) + ∑ F : Fin 4, ‖clmB2 F‖ * (|Cp| * (m * E * ρ ^ n)) +
      K * (|Cc| + Cc ^ 2) * (m * E * ρ ^ n)) (by linarith [n1, n2, n3, n4, s1, s3]) (le_of_eq ?_)
  have hsum : ∑ F : Fin 4, ‖clmB2 F‖ * (|Cp| * (m * E * ρ ^ n)) =
      (∑ F : Fin 4, ‖clmB2 F‖ * |Cp|) * (m * E * ρ ^ n) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun F _ ↦ by ring)
  rw [hsum, hCs]
  ring

/-- `ε = 3/(2π(N + N₁))` along the family. -/
theorem bt_eps_formula (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ N : ℕ, 0 < N + N₁ ∧
      Scales.ε (Is N).P = 3 / (2 * Real.pi * ((N + N₁ : ℕ) : ℝ)) := by
  obtain ⟨N₁, h⟩ := famV_rel hI
  refine ⟨N₁, fun N ↦ ?_⟩
  obtain ⟨hpos, ht, hsq, hgs, -⟩ := h N
  refine ⟨hpos, ?_⟩
  have hK : (0 : ℝ) < ((N + N₁ : ℕ) : ℝ) := by exact_mod_cast hpos
  have hpi := Real.pi_pos
  unfold Scales.ε
  rw [hgs, hsq]
  field_simp

/-- `ε → 0` and `ε log(1/ε) → 0` along the family, as an explicit threshold. -/
theorem bt_eps_small (hI : FamilyScales Is) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → 0 < Scales.ε (Is N).P ∧ Scales.ε (Is N).P ≤ 1 / 3 ∧
      Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ≤ δ := by
  obtain ⟨N₁, h⟩ := bt_eps_formula hI
  set η : ℝ := min (min (1 / 3) δ) (δ ^ 2 / 4) with hη
  have hηpos : 0 < η := by positivity
  have hpi := Real.pi_pos
  refine ⟨3 / (2 * Real.pi * η) + 1, fun N hN ↦ ?_⟩
  obtain ⟨hK, he⟩ := h N
  have hKr : (0 : ℝ) < ((N + N₁ : ℕ) : ℝ) := by exact_mod_cast hK
  have hNK : (N : ℝ) ≤ ((N + N₁ : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)]
  have hεpos : 0 < Scales.ε (Is N).P := by rw [he]; positivity
  have hεlt : Scales.ε (Is N).P < η := by
    rw [he, div_lt_iff₀ (by positivity)]
    have h1 : 3 / (2 * Real.pi * η) < ((N + N₁ : ℕ) : ℝ) := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  have hε3 : Scales.ε (Is N).P ≤ 1 / 3 := (hεlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  refine ⟨hεpos, hε3, ?_⟩
  -- ε log(1/ε) ≤ 2 √ε ≤ δ
  set e := Scales.ε (Is N).P with hedef
  have hs : 0 < Real.sqrt e := Real.sqrt_pos.mpr hεpos
  have hsq : Real.sqrt e ^ 2 = e := Real.sq_sqrt hεpos.le
  have hlog : Real.log (1 / e) = -2 * Real.log (Real.sqrt e) := by
    rw [Real.log_sqrt hεpos.le, one_div, Real.log_inv]; ring
  have hl : -Real.log (Real.sqrt e) ≤ (Real.sqrt e)⁻¹ - 1 := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv] at this
    exact this
  have h2 : e * Real.log (1 / e) ≤ 2 * Real.sqrt e := by
    rw [hlog]
    have : e * (-2 * Real.log (Real.sqrt e)) = 2 * e * (-Real.log (Real.sqrt e)) := by ring
    rw [this]
    calc 2 * e * (-Real.log (Real.sqrt e)) ≤ 2 * e * ((Real.sqrt e)⁻¹ - 1) := by
          apply mul_le_mul_of_nonneg_left hl; positivity
      _ ≤ 2 * Real.sqrt e := by
          have : e * (Real.sqrt e)⁻¹ = Real.sqrt e := by
            calc e * (Real.sqrt e)⁻¹ = (Real.sqrt e * Real.sqrt e) * (Real.sqrt e)⁻¹ := by
                  rw [Real.mul_self_sqrt hεpos.le]
              _ = Real.sqrt e := by field_simp
          nlinarith [this, hεpos]
  have h3 : Real.sqrt e ≤ δ / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : e ≤ δ ^ 2 / 4 := (hεlt.le.trans ((min_le_right _ _)))
    nlinarith
  linarith


end BulkTorsion
end Approx
end EinsteinSmallDiameter
