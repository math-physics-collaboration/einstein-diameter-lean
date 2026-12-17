import EinsteinSmallDiameter.Approx.BulkTorsionDefs
import EinsteinSmallDiameter.Approx.BulkTorsionTheta
import EinsteinSmallDiameter.Approx.BulkTorsionAux
import EinsteinSmallDiameter.Approx.BulkTorsionCoframe
import EinsteinSmallDiameter.Approx.BulkTorsionIdent
import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC6
import EinsteinSmallDiameter.Existence.CorePhiNAlgebra
import EinsteinSmallDiameter.Approx.AtlasParts
import EinsteinSmallDiameter.Approx.ShellParts
import EinsteinSmallDiameter.Approx.ACoreSmoothAux
import EinsteinSmallDiameter.Approx.BulkTorsionAssembly
import EinsteinSmallDiameter.Approx.CFBound
import EinsteinSmallDiameter.Approx.BulkTorsionEarlyAux
import EinsteinSmallDiameter.Approx.ParBoundAux3
import EinsteinSmallDiameter.Approx.BetaBound12
import EinsteinSmallDiameter.Approx.ChartNormMain

/-!
# Decomposition of `torsion_chart_bulkType` and `bulk_torsion_pointwise`

`bulk_torsion_pointwise'` and `torsion_chart_bulkType'` are proved from the sub-lemmas below. Every sub-lemma is stated for the actual objects of the project (`phiAdd`, `curvF`/`I.F`,
`hF`, `cF`), on `H` with the frame `E_a = Curv.frameVec`.

**Sub-lemmas (name: content).**
* `bt_cofr_iso`: the coframe `(θ,e^a)` of the bulk cover is invertible (needed for positivity of `φ_add`);
* `bt_phiAdd_std`: `φ_add = (θ,e)^*φ(c)`, `φ(c) = e⁰∧J₀ + Σc_FV_F` (algebra);
* `bt_identity` (b): `T₁(φ_add) = (θ,e)^*(β∧J₀ + Σ(dh_F)_∥∧χ_F + m̃𝒜(c))` (exact);
* `bt_aStd_bound` (f) (`BulkTorsionTheta.lean`): `𝒜` smooth near `1`, `|𝒜(c)| ≤ K|c−1|`, derivatives bounded, `φ(c)` positive;
* `bt_beta_bound` (c): frame derivatives of the components of `β` (the curvature lemma, (iii));
* `bt_par_bound` (d): frame derivatives of `(dh_F)_∥` (the potentials lemma, (iv));
* `bt_cF_bound` (e): frame derivatives of `c_F − 1` (the potentials lemma, (iii));
* `bt_hF_smooth`: smoothness off the planes (`bt_tStd_smooth'` is in `TStdSmoothAux.lean`);
* `bt_tStd_bound`: assembly of (c)–(f) (chain rule) into `‖E_l t‖ ≤ C|τ₀|ε log(1/ε) ϱ^{-|l|}`;
* `bt_chart_norm` (h): chart calculus, from frame bounds on `H` to the `C^{1,α}` norm of the chart reading;
* `bt_transfer`: naturality, chart reading of `T₁(φ_app)` = chart reading of `T₁(φ_add)` where `r > 2r_c`;
* `bt_tube` (g): bulk-type charts meeting `{r ≤ 2r_c}`;
* `bt_early`: crude bound for every fixed member (finitely many members are not covered by the asymptotics).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

variable {Is : ℕ → ConstructionInput}

/-! ### Pointwise algebra and the exact identity (b) -/

/-- The coframe `(θ_p, e¹_p, …, e⁶_p)` of the bulk cover is a linear isomorphism
`T_pM → ℝ⁷`: `dπ_p` is onto `ℝ⁶` (local section) with kernel `ℝ·ξ` (the generator of the circle action,
`θ(ξ) = g_s ≠ 0`), and `e^a = η^a ∘ dπ` form a basis of `(ℝ⁶)^*`. -/
theorem bt_cofr_iso (I : ConstructionInput) (p : BulkCover I.D) :
    ∃ B : E7 ≃L[ℝ] E7, (B : E7 →L[ℝ] E7) = cofr I p := bt_cofr_iso_aux I p

theorem elemForm3_eq_wedge (a b c : Fin 7) :
    (elemForm ![a, b, c] : Alt 3) = ContinuousAlternatingMap.wedge
      (ContinuousAlternatingMap.wedge (e1s a) (e1s b) : Alt 2) (e1s c) := by
  ext v
  rw [elemForm_apply3, Existence.wedge3_apply]
  simp only [e1s, elemForm_one', Matrix.cons_val_zero]
  ring

theorem bt_wedge_assoc (a b c : Alt 1) :
    (ContinuousAlternatingMap.wedge a (ContinuousAlternatingMap.wedge b c : Alt 2) : Alt 3) =
      ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge a b : Alt 2) c := by
  ext v
  rw [wedge12_apply, wedge111_apply, ContinuousAlternatingMap.wedge_apply_one_one,
    ContinuousAlternatingMap.wedge_apply_one_one, ContinuousAlternatingMap.wedge_apply_one_one]

theorem pullAlt_cofr_e3 (I : ConstructionInput) (p : BulkCover I.D) (a b c : Fin 7) :
    pullAlt (cofr I p) (e3s a b c) = ContinuousAlternatingMap.wedge (covAlt I p a)
      (ContinuousAlternatingMap.wedge (covAlt I p b) (covAlt I p c) : Alt 2) := by
  unfold e3s
  rw [elemForm3_eq_wedge, bt_pullAlt_wedge, bt_pullAlt_wedge, pullAlt_cofr_e1s, pullAlt_cofr_e1s,
    pullAlt_cofr_e1s, bt_wedge_assoc]

theorem stdPhi_eq_e3s : stdPhi = -e3s 0 1 6 - e3s 0 2 4 + e3s 0 3 5 + e3s 1 2 3 + e3s 1 4 5 + e3s 3 4 6 + e3s 2 5 6 := rfl

theorem bt_wedge_neg_right {k l : ℕ} (φ : Alt k) (ψ : Alt l) :
    (ContinuousAlternatingMap.wedge φ (-ψ) : Alt (k + l)) = -ContinuousAlternatingMap.wedge φ ψ := by
  have h := ContinuousAlternatingMap.wedge_add_right φ ψ (-ψ)
  rw [add_neg_cancel, ContinuousAlternatingMap.wedge_zero_right] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem bt_wedge_sub_right {k l : ℕ} (φ : Alt k) (ψ ψ' : Alt l) :
    (ContinuousAlternatingMap.wedge φ (ψ - ψ') : Alt (k + l)) =
      ContinuousAlternatingMap.wedge φ ψ - ContinuousAlternatingMap.wedge φ ψ' := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.wedge_add_right, bt_wedge_neg_right, ← sub_eq_add_neg]

/-- **Algebra.** `φ_add = (θ,e)^*φ(c)`: `θ∧J₀ + Σ_F c_F V_F` is the pull-back of the standard
form with coefficients `c_F(π p)` by the coframe map (pull-back commutes with `∧` — `wedge_compContinuousLinearMap`;
`elemForm ![a,b,c]` is the wedge of the coordinate forms). -/
theorem bt_phiAdd_std (I : ConstructionInput) (p : BulkCover I.D) :
    atPoint (phiAdd I) p = pullAlt (cofr I p) (stdForm (cvec I.P (bulkProj I.D p))) := by
  have h3 := pullAlt_cofr_e3 I p
  have hc : ∀ i : Fin 6, coframeCover I.D i p = covAlt I p i.succ := fun i ↦ rfl
  have ht : ((thetaCover I.D).val p : Alt 1) = covAlt I p 0 := rfl
  unfold stdForm Vs
  rw [stdPhi_eq_e3s]
  simp only [bt_pullAlt_add, bt_pullAlt_smul, bt_pullAlt_neg, bt_pullAlt_sub, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h3, cvec, famOf]
  unfold phiAdd
  simp only [atPoint, e3, w12, w11, eC]
  simp only [hc, ht]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have e1 : ((3 : Fin 6).succ : Fin 7) = 4 := rfl
  have e2 : ((4 : Fin 6).succ : Fin 7) = 5 := rfl
  have e3' : ((5 : Fin 6).succ : Fin 7) = 6 := rfl
  have e4 : ((2 : Fin 6).succ : Fin 7) = 3 := rfl
  simp only [e1, e2, e3', e4]
  simp only [ContinuousAlternatingMap.wedge_add_right, bt_wedge_neg_right, bt_wedge_sub_right]
  module


/-- **Lemma (b), the exact identity of the bulk torsion proposition.** Where `φ(c)` is positive and the potentials
are smooth, `T₁(φ_add) = dφ_add − τ₀Θ(φ_add) = (θ,e)^*(β∧J₀ + Σ_F (dh_F)_∥∧χ_F + m̃𝒜(c))`, with `τ₀ = −2m̃`,
`dθ = π^*F` (`EqPrequantumDatum.dθ`), `β = F − F₀ + Σ⋆^F_⊥dh_F` (`betaAt`).
Proof plan: `mextDeriv` of the wedge products (Leibniz); `d(coframeCover i)`
from `eta_structure_*`; `d(c_F∘π) = Σ_{F'≠F} dh_{F'}`; `Theta_pullAlt` for the coframe iso `bt_cofr_iso`;
then the coframe algebra `Assembly.Formal.{d_J0, d_V, d_phi0, starPerp_wedge_J0, sum_wedge_rearrange}` and
`Θ(φ₀) = ψ₀`. -/
theorem bt_identity (I : ConstructionInput) (p : BulkCover I.D)
    (hsm : ∀ F, ContDiffAt ℝ ∞ (hFi I.P F ∘ toE6.symm) (toE6 (bulkProj I.D p)))
    (hpos : IsPositive (stdForm (cvec I.P (bulkProj I.D p)))) :
    IsFrameForm I (tStd I) p := by
  obtain ⟨B, hB⟩ := bt_cofr_iso I p
  have hT : Theta (pullAlt (cofr I p) (stdForm (cvec I.P (bulkProj I.D p)))) =
      pullAlt (cofr I p) (Theta (stdForm (cvec I.P (bulkProj I.D p)))) := by
    rw [← hB]; exact Theta_pullAlt hpos B
  have hτ : Scales.τ₀ I.P = -(2 * Scales.mt I.P) := by unfold Scales.τ₀; ring
  have hd := bt_dphiAdd I p hsm
  have hs : atPoint (phiAdd I) p = pullAlt (cofr I p) (stdForm (cvec I.P (bulkProj I.D p))) :=
    bt_phiAdd_std I p
  have hf := bt_std_final I p
  show atPoint (k := 4) (TauCeti.mextDeriv (phiAdd I)) p - Scales.τ₀ I.P • Theta (atPoint (phiAdd I) p) =
    pullAlt (cofr I p) (tStd I (bulkProj I.D p))
  rw [hd, hs, hT, hτ, ← bt_pullAlt_smul, ← bt_pullAlt_sub, hf]

/-! ### Smoothness -/

/-- **Lemma.** The potentials `h_F` are smooth off the planes (`h_σ`: Green function, cut-off array
parts; all arrays disjoint since `L₂ = L₃`, `ρ₀ = L₂/4`). -/
theorem bt_hF_smooth (hI : FamilyScales Is) (N : ℕ) (F : Fin 4) (y : H)
    (hy : 0 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y) :
    ContDiffAt ℝ ∞ (hFi (Is N).P F ∘ toE6.symm) (toE6 y) :=
  -- `hσ` is smooth on the axes too (`hσ_eq_reg`), so only the planes matter.
  hF_smooth_of_rPlane (Is N).P (hI.L2_eq_L3 N) (famOf F) y
    (fun a b c hp ↦ lt_of_lt_of_le hy (rmin_le_rPlane _ _ _ ⟨famOf F, a, b, c, hp⟩ y))

/-! ### Analytic bounds on `H` (region `r ≥ L_T/64`; `ϱ = min{r, L_b}`; frame derivatives of order `≤ 2`) -/

/-- **Lemma (e), the potentials lemma, (iii).** `|∇^k(c_F − 1)| ≤ C(g_s/ϱ + ε log(1/ε))ϱ^{-k}`, `k ≤ 2`; on
`{r ≥ L_T/64}` `g_s/ϱ ≤ 64ε` (for `ε ≤ 1/64`, `ϱ ≥ L_T/64`), so the right side is `Cε log(1/ε)ϱ^{-k}`.
(Order `0` is `cF_near_one`.) The constant is outside `N`, `y`, `F`, `l`. -/
theorem bt_cF_bound (hI : FamilyScales Is) :
    ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ∀ (F : Fin 4) (l : List (Fin 6)), l.length ≤ 2 →
        ‖efdIter (Is N).P l (fun y ↦ cF (Is N).P (famOf F) y - 1) y‖ ≤
          C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) *
            (varrho (Is N).P y)⁻¹ ^ l.length := by
  obtain ⟨C, N₀, h⟩ := CFBoundStmt_of' (bt_cF_bound' hI)
  exact ⟨C, N₀, h⟩

/-- **Lemma (c), the curvature lemma, (iii).** `|∇^kβ| ≤ C m̃ (g_s/r + ε log(1/ε) + |x|/m̃ + |y|/m̃) ϱ^{-k}`
for the components of `β` (`betaStd`), with `|x|,|y| ≤ πεm̃` (`HasPaperCurvature`, `IsEta24/35`: the form `ω` has
constant frame components). -/
theorem bt_beta_bound (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ∀ l : List (Fin 6), l.length ≤ 2 →
        ‖efdIter (Is N).P l (betaStd (Is N)) y‖ ≤
          C * Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) *
            (varrho (Is N).P y)⁻¹ ^ l.length := by
  exact bt_beta_bound_proved hI hF

/-- **Lemma (d), the potentials lemma, (iv).** `|∇^k(dh_F)_∥| ≤ C m̃ (g_s/r_F + ε) ϱ_F^{-k}`; the parallel
components are `−2m̃χ ∂_zH^{ch}((X⁵−b⁵)e² + (X⁴−b⁴)e³)` (the frame derivatives: `E₂ = −2m̃X⁵∂_z`, `E₃ = −2m̃X⁴∂_z` on array
coordinates; `E_a` of base functions vanish for `a = 1,2,3`). -/
theorem bt_par_bound (hI : FamilyScales Is) :
    ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ∀ (F : Fin 4) (l : List (Fin 6)), l.length ≤ 2 →
        ‖efdIter (Is N).P l (parStd (Is N).P F) y‖ ≤
          C * Scales.mt (Is N).P * Scales.ε (Is N).P * (varrho (Is N).P y)⁻¹ ^ l.length := by
  exact bt_par_bound' hI

/-- **Lemma (assembly of (c)–(f)).** `‖E_l t‖ ≤ C|τ₀|ε log(1/ε)ϱ^{-|l|}`, `|l| ≤ 2`, for `t = tStd`, on
`{r ≥ L_T/64}`: sums and wedge with constant forms are bounded linear maps (they commute with `E_a`);
`𝒜∘c` by the chain rule from `bt_aStd_bound` and `bt_cF_bound` (`|c − 1| ≤ δ` for large `N`). -/
theorem bt_tStd_bound (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ∀ l : List (Fin 6), l.length ≤ 2 →
        ‖efdIter (Is N).P l (tStd (Is N)) y‖ ≤
          |Scales.τ₀ (Is N).P| * (C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) *
            (varrho (Is N).P y)⁻¹ ^ l.length :=
  bt_tStd_assembly hI hF (fun δ hδ ↦ bt_eps_small hI δ hδ) (bt_cF_bound hI) (bt_beta_bound hI hF) (bt_par_bound hI)

/-! ### Chart-level lemmas -/

/-- The right side of the torsion assumption at a chart of the member `k`. -/
noncomputable def torsionRHS (D : G2Datum) (C : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * (D.gs / D.LT) * Real.log (D.LT / D.gs) * |D.τ₀|)

/-- **Pointwise naturality of `T₁` under `bulkMap`** (helper of `bt_transfer`): where `r > 2r_c`, the reading of `T₁(φ_app)` in
`bulkMap ∘ Φ` is the reading of `T₁(φ_add)` in `Φ` (`bulk_eq`, naturality of `d` and of `Θ`, chain rule). -/
theorem bt_transfer_pt (I : ConstructionInput) {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K)
    (Φ : E7 → BulkCover I.D) (hΦ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ) (p : E7)
    (hq : 2 * Scales.rc I.P < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Φ p))) :
    chartReading (bulkMap I ∘ Φ) (fun y => atPoint (k := 4) (TauCeti.mextDeriv S.φ) y -
        Scales.τ₀ I.P • Theta (S.φ y)) p =
      chartReading Φ (torsionOf (Scales.τ₀ I.P) (phiAdd I)) p := by
  have hdl := bulkMap_localDiffeo I (Φ p)
  let B : E7 ≃L[ℝ] E7 := hdl.mfderivToContinuousLinearEquiv (by simp)
  have hB : ∀ u, B u = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) (Φ p) u := fun u => rfl
  have hbm : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) (Φ p) :=
    (bulkMap_smooth I).mdifferentiableAt (by simp)
  have hΦm : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p := hΦ.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I ∘ Φ) p =
      (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) (Φ p)).comp (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p) :=
    mfderiv_comp p hbm hΦm
  -- the open set where `bulk_eq` holds
  have hU : IsOpen {q : BulkCover I.D | 2 * Scales.rc I.P < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q)} :=
    isOpen_lt continuous_const
      ((continuous_rmin I.P.L2_pos I.P.L3_pos I.P.LT_pos).comp
        (bt_bulkProj_smooth I.D).continuous)
  have hev : ∀ᶠ y in nhds (Φ p), TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) S.φ y = phiAdd I y := by
    filter_upwards [hU.mem_nhds hq] with y hy
    exact S.bulk_eq y (le_of_lt hy)
  have hnat := TauCeti.mpullback_mextDeriv_at (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7))
    ((bulkMap_smooth I).contMDiffAt.of_le (by simp) : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) 2 (bulkMap I) (Φ p))
    (((TauCeti.isSmoothForm_def ∞ S.φ).mp S.smooth (bulkMap I (Φ p))).of_le (by simp))
  have hd : (atPoint (TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) S.φ)) (Φ p) : Alt 4) =
      atPoint (TauCeti.mextDeriv (phiAdd I)) (Φ p) := by
    show TauCeti.mextDeriv _ (Φ p) = TauCeti.mextDeriv _ (Φ p)
    exact TauCeti.mextDeriv_congr_of_eventuallyEq hev
  have h1 : pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv S.φ) (bulkMap I (Φ p))) =
      atPoint (k := 4) (TauCeti.mextDeriv (phiAdd I)) (Φ p) := by
    rw [← hd]
    ext v
    have := congrArg (fun A => A v) hnat
    exact this
  have hpb : atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) S.φ) (Φ p) =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint S.φ (bulkMap I (Φ p))) := by
    ext v
    have := TauCeti.mpullback_apply (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7)) (bulkMap I) S.φ (Φ p) v
    refine this.trans ?_
    rfl
  have h2 : pullAlt (B : E7 →L[ℝ] E7) (Theta (atPoint S.φ (bulkMap I (Φ p)))) = Theta (atPoint (phiAdd I) (Φ p)) := by
    have e : atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) S.φ) (Φ p) =
        atPoint (phiAdd I) (Φ p) := S.bulk_eq (Φ p) (le_of_lt hq)
    rw [← e, hpb]
    exact (Theta_pullAlt (S.positive _) B).symm
  have key : pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv S.φ) (bulkMap I (Φ p)) -
      Scales.τ₀ I.P • Theta (atPoint S.φ (bulkMap I (Φ p)))) = torsionOf (Scales.τ₀ I.P) (phiAdd I) (Φ p) := by
    rw [bt_pullAlt_sub, bt_pullAlt_smul, h1, h2]
    rfl
  unfold chartReading
  rw [hcomp]
  have e3 : ∀ (w : Alt 4), w.compContinuousLinearMap
      ((mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) (Φ p)).comp (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p)) =
      (pullAlt (B : E7 →L[ℝ] E7) w).compContinuousLinearMap (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p) :=
    fun w => by ext v; rfl
  exact (e3 _).trans (congrArg (fun w => w.compContinuousLinearMap (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p)) key)


/-- **Lemma (naturality).** Where `r > 2r_c` on the chart ball, `bulk_eq` gives `bulkMap^*φ_app = φ_add` on an
open set, `T₁` is natural under the local diffeomorphism `bulkMap` (`mextDeriv` of a pull-back, `Theta_pullAlt`), so the
chart norm of `T₁(φ_app)` is that of `T₁(φ_add)` in `Φ`. -/
theorem bt_transfer (hI : FamilyScales Is) (Sf : SolFamily Is) (G : HGeometry (Sf.datum hI) α₀)
    (k : ℕ) (x : (Sf.datum hI k).M) (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D)
    (hΦ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ) (hch : (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ)
    (hfar : ∀ p ∈ Metric.ball (0 : E7) G.c₀, 2 * Scales.rc (Is (k + Sf.N₀)).P <
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ p))) :
    torsionChart (Sf.datum hI k) (G.atlas k) x =
      holderENormOn 1 α₀ (Metric.ball 0 G.c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is (k + Sf.N₀)).P) (phiAdd (Is (k + Sf.N₀)))) p) := by
  unfold torsionChart
  rw [hch]
  refine holderENormOn_congr_open 1 α₀ Metric.isOpen_ball (fun p hp => ?_)
  show ((Sf.datum hI k).ρ x)⁻¹ ^ 4 • chartReading (Sf.bulkMapD hI k ∘ Φ) (Sf.datum hI k).T₁ p =
    ((Sf.datum hI k).ρ x)⁻¹ ^ 4 • chartReading Φ (torsionOf (Scales.τ₀ (Is (k + Sf.N₀)).P)
      (phiAdd (Is (k + Sf.N₀)))) p
  exact congrArg (fun w => ((Sf.datum hI k).ρ x)⁻¹ ^ 4 • w)
    (bt_transfer_pt (Is (k + Sf.N₀)) (Sf.S k) Φ hΦ p (hfar p hp))

/-- **Chart calculus (h) of the bulk torsion proposition** (`ChartNorm*`). (The chart `Φ` is an
ARBITRARY lift of the atlas chart through `bulkMap`, so the `C³` bound `A₀` and the metric lower bound of the reading
`ρ⁻³Φ^*φ_add` must be hypotheses on THIS `Φ`; they cannot be read off `CoverAtlas`, whose witness may be another lift.
`hG` is therefore replaced by the explicit constant `A₀` and the two hypotheses, exactly as in `bt_band`.)
Let `Φ` be a bulk-type chart (`C³` bound `A₀` of `ρ⁻³Φ^*φ_add`, metric `≥ A₀⁻¹`) with image in `{r ≥ L_T/64}`. If
`t : H → Λ⁴` has frame derivatives `‖E_l t‖ ≤ B ϱ^{-|l|}` (`|l| ≤ 2`) along the image and `Φ^*T₁(φ_add) = Φ^*(θ,e)^*t`,
then `‖ρ⁻⁴Φ^*T₁(φ_add)‖_{C^{1,α}(B_{c₀})} ≤ K B`, `K = K(A₀)` independent of the member and the chart.
Proof: `ChartNormMain.lean` (Koszul formula for the scaled chart coframe `Λ = ρ⁻¹(θ,e)∘dΦ`, `ChartNormAT.lean`; structure
equations `ChartNormStr.lean`; frame chain rule `ChartNormFC.lean`; jets `ChartNormKData/R.lean`). -/
theorem bt_chart_norm (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (G : HGeometry (Sf.datum hI) α₀) (A₀ : ℝ) :
    ∃ (K : ℝ) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k → ∀ (x : (Sf.datum hI k).M)
      (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D), ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, (Is (k + Sf.N₀)).P.LT / 64 ≤
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p))) →
      holderENormOn 3 0 (Metric.ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) ≤
          ENNReal.ofReal A₀ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) v‖ ^ 2) →
      ∀ (t : H → Alt 4) (B : ℝ), 0 ≤ B →
      ContDiffOn ℝ ∞ (t ∘ toE6.symm)
        {z | 0 < rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (toE6.symm z) ∧
          IsPositive (stdForm (cvec (Is (k + Sf.N₀)).P (toE6.symm z)))} →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, ∀ l : List (Fin 6), l.length ≤ 2 →
        ‖efdIter (Is (k + Sf.N₀)).P l t (bulkProj (Is (k + Sf.N₀)).D (Φ p))‖ ≤
          B * (varrho (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D (Φ p)))⁻¹ ^ l.length) →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, IsFrameForm (Is (k + Sf.N₀)) t (Φ p)) →
      holderENormOn 1 α₀ (Metric.ball 0 G.c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is (k + Sf.N₀)).P) (phiAdd (Is (k + Sf.N₀)))) p) ≤
        ENNReal.ofReal (K * B) :=
  ChartNorm.cn_chart_norm_main hI hF Sf G A₀

/-- **Lemma (crude bound for one member).** For every `k` there is a constant bounding `torsionChart` at all
centres: `ρ⁻⁴Φ^*dφ = ρ⁻¹d(ρ⁻³Φ^*φ)` and `ρ⁻⁴Φ^*Θ(φ) = Θ(ρ⁻³Φ^*φ)` are bounded in `C^{1,α}` by
`form_bound` (`C²`) and `metric_equiv` (the reading lies in the compact set of `isCompact_admissible`, on which `Θ`
is smooth), `ρ ≥ g_s`. Needed because the asymptotic lemmas hold for `k ≥ k₀` only. -/
theorem bt_early (hI : FamilyScales Is) (Sf : SolFamily Is) (G : HGeometry (Sf.datum hI) α₀) (k : ℕ) :
    ∃ C : ℝ, ∀ x : (Sf.datum hI k).M, torsionChart (Sf.datum hI k) (G.atlas k) x ≤ ENNReal.ofReal C := by
  exact BulkTorsionEarly.bt_early_proof hI Sf G k

end BulkTorsion
end Approx
end EinsteinSmallDiameter
