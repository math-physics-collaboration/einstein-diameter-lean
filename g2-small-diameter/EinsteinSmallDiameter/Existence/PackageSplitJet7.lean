import EinsteinSmallDiameter.Existence.PackageSplitJet3
import EinsteinSmallDiameter.Existence.PackageSplitJet4
import EinsteinSmallDiameter.Existence.PackageSplitJet5
import EinsteinSmallDiameter.Existence.PackageSplitJet6
import EinsteinSmallDiameter.Existence.PackageSplit1AuxC2
import EinsteinSmallDiameter.Existence.PackageSplit1AuxN3
import EinsteinSmallDiameter.Existence.PackageSplit1AuxW
import EinsteinSmallDiameter.Existence.PackageSplit1AuxM

/-!
# Helpers of `PackageSplit1.lean` (jet identities): `noether_P_bound`

`hj_noether_P_bound` is the statement of `noether_P_bound`. `dY(Pη) = -τ₀ dΘ'η` by uniqueness of the weak derivative;
`JetNoether.npc_main` (the lemma on B and P for `C¹` forms: `B(Pη) = τ₀⁻¹ 𝔞(η)`), `hj_aForm_eq`
(`τ₀⁻¹𝔞(η) = -𝔅₃₅(φ,η,dψ) - τ₀⁻¹𝔅₄₄(φ,dη,T₁)` in the `sdoRat` operators), the chart estimates `hj_chartB35`,
`hd_chartBil`, `hj_d_bound` (`‖dζ‖_{C^{0,α}_{δ;1}} ≤ (k+1)‖ζ‖_{C^{1,α}_δ}`), `dψ = -τ₀⁻¹ dT₁` (`hj_dpsi`) and
`H.torsion`: `ε i = (10 K₃₅ + 8 K₁)|ε₂ i|`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- `dψ = -τ₀⁻¹ dT₁` (`T₁ = dφ - τ₀ψ`, `d d φ = 0`). -/
theorem hj_dpsi (G : G2Datum) :
    TauCeti.mextDeriv G.ψ = (-G.τ₀)⁻¹ • TauCeti.mextDeriv G.T₁ := by
  have hφ1 : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.mextDeriv G.φ) :=
    (SolvOpsAux.sdo_dφ_smooth G).of_le (by norm_num)
  have hψ1 : TauCeti.IsSmoothForm 𝓘₇ 1 (((-G.τ₀) • G.ψ : TauCeti.RoughForm 𝓘₇ G.M ℝ 4)) :=
    ((SolvOpsAux.sdo_ψ_smooth G).of_le (by norm_num)).smul _
  have e : G.T₁ = TauCeti.mextDeriv G.φ + (-G.τ₀) • G.ψ := by
    funext x
    simp only [G2Datum.T₁, G2Datum.ψ, Pi.add_apply, Pi.smul_apply, sub_eq_add_neg, neg_smul]
    rfl
  have hdd : TauCeti.mextDeriv (TauCeti.mextDeriv G.φ) = 0 :=
    TauCeti.SmoothForm.mextDeriv_mextDeriv (⟨G.φ, G.smooth.mem_smoothBundleForms⟩ :
      TauCeti.SmoothForm 𝓘₇ G.M ℝ 3)
  funext x
  have hd1 : DifferentiableWithinAt ℝ ((TauCeti.mextDeriv G.φ).inChartAt x) (Set.range 𝓘₇)
      (extChartAt 𝓘₇ x x) :=
    (hφ1.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  have hd2 : DifferentiableWithinAt ℝ ((((-G.τ₀) • G.ψ : TauCeti.RoughForm 𝓘₇ G.M ℝ 4)).inChartAt x)
      (Set.range 𝓘₇) (extChartAt 𝓘₇ x x) :=
    (hψ1.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  have h1 : TauCeti.mextDeriv G.T₁ x = TauCeti.mextDeriv (TauCeti.mextDeriv G.φ) x +
      TauCeti.mextDeriv ((-G.τ₀) • G.ψ) x := by
    rw [e]; exact TauCeti.mextDeriv_add hd1 hd2
  rw [TauCeti.mextDeriv_smul, hdd] at h1
  show TauCeti.mextDeriv G.ψ x = (-G.τ₀)⁻¹ • TauCeti.mextDeriv G.T₁ x
  rw [h1]
  have hτ : (-G.τ₀) ≠ 0 := neg_ne_zero.2 G.τ₀_ne
  show _ = (-G.τ₀)⁻¹ • ((0 : TauCeti.RoughForm 𝓘₇ G.M ℝ 5) x + ((-G.τ₀) • TauCeti.mextDeriv G.ψ) x)
  rw [Pi.zero_apply, zero_add, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hτ, one_smul]

set_option maxRecDepth 200000 in
theorem hj_noether_P_bound (H : L2Hyps D α δ) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (P : S.X →L[ℝ] S.Y),
      (∀ η, S.toForm4 (P η) = (D i).P (S.toForm η)) →
      ∀ η : S.X, ((H.G.atlas i).weightedNorm 0 δ 1
        (noetherForm (D i).φ (D i).τ₀ (S.toForm4 (P η)) (S.dY (P η)))).toReal ≤ ε i * ‖η‖ := by
  obtain ⟨K35, hK350, hK35⟩ := hj_chartB35 (c₀ := H.G.c₀) (C₀ := H.G.C₀) (α := α)
    H.G.c₀_lt_one.le H.hα1.le
  obtain ⟨K1, hK10, hK1⟩ := hd_chartBil (c₀ := H.G.c₀) (C₀ := H.G.C₀) (α := α)
    H.G.c₀_lt_one.le H.hα1.le
  obtain ⟨e, he, -, hT⟩ := H.torsion.ε₂
  refine ⟨fun i => (10 * K35 + 8 * K1) * |e i|, ?_, Filter.Eventually.of_forall fun i S P hP η => ?_⟩
  · have h : Tendsto (fun i => |e i|) atTop (𝓝 0) := by simpa using he.abs
    simpa using h.const_mul (10 * K35 + 8 * K1)
  have hτ := (D i).τ₀_ne
  have hτa : 0 < |(D i).τ₀| := abs_pos.2 hτ
  have hζ : TauCeti.IsSmoothForm 𝓘₇ 1 (S.toForm η) := S.c1X η
  -- `dY (Pη) = -τ₀ dΘ'η`
  have hzero : S.dY (P η) = -(D i).τ₀ • (D i).dThetaPrime (S.toForm η) := by
    have hweak1 : (H.G.atlas i).HasWeakExtDeriv (S.toForm4 (P η)) (S.dY (P η)) := S.weakY (P η)
    rw [hP η] at hweak1
    have hweak2 : (H.G.atlas i).HasWeakExtDeriv ((D i).P (S.toForm η))
        (-(D i).τ₀ • (D i).dThetaPrime (S.toForm η)) :=
      gh_weak_sub (H.G.atlas i) (S.toForm η) (ofPt fun x => (fderiv ℝ Theta (atPoint (k := 3) (D i).φ x)
          (atPoint (k := 3) (S.toForm η) x) : Alt 4)) (D i).τ₀ (S.c1X η)
        (gh_dTheta_smooth (D i).φ (S.toForm η) (D i).smooth (S.c1X η) (D i).positive)
    obtain ⟨C0, -, hC0⟩ := gh_dThetaP_wnorm H i S
    exact (H.G.atlas i).hasWeakExtDeriv_unique H.G.c₀_pos H.hα δ 1 (S.finY (P η)).2
      (hC0 η).1 hweak1 hweak2
  rw [hP η, hzero, JetNoether.npc_main (D i) (S.toForm η) hζ, hj_aForm_eq]
  set ηf := S.toForm η with hηf
  set NX := (H.G.atlas i).weightedNorm 1 δ 0 ηf with hNX
  have hNXe : NX = ENNReal.ofReal ‖η‖ := by
    rw [S.normX η, ENNReal.ofReal_toReal (S.finX η)]
  set ε' : ℝ := (10 * K35 + 8 * K1) * |e i| with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hdψ := hj_dpsi (D i)
  have hT1s : TauCeti.IsSmoothForm 𝓘₇ 1 (D i).T₁ :=
    (SolvOpsAux.sdo_T₁_smooth (D i)).of_le (by simp)
  have key : ∀ x, ScaleAtlas.weight (D i) δ 1 x *
      holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (k := 1)
          (fun y => (-1 : ℝ) • sdoRatB35 (atPoint (k := 3) (D i).φ y) (atPoint (k := 3) ηf y)
              (atPoint (k := 5) (TauCeti.mextDeriv (D i).ψ) y) +
            (-(D i).τ₀⁻¹) • sdoRatB44 (atPoint (k := 3) (D i).φ y)
              (atPoint (k := 4) (TauCeti.mextDeriv ηf) y) (atPoint (k := 4) (D i).T₁ y)) x) ≤
        ENNReal.ofReal ε' * NX := by
    intro x
    have hρ := (D i).ρ_pos x
    have hadm := scaledReading_phi_admissible (D i) (H.G.atlas i) x
    set η' : E7 → Alt 3 := (H.G.atlas i).scaledReading ηf x with hη'
    set Dψ : E7 → Alt 5 := (H.G.atlas i).scaledReading (k := 5) (TauCeti.mextDeriv (D i).ψ) x with hDψ
    set Dη : E7 → Alt 4 := (H.G.atlas i).scaledReading (k := 4) (TauCeti.mextDeriv ηf) x with hDη
    set T : E7 → Alt 4 := (H.G.atlas i).scaledReading (k := 4) (D i).T₁ x with hTdef
    set s := ball (0 : E7) H.G.c₀ with hs
    set a : ℝ≥0∞ := ENNReal.ofReal |(D i).τ₀|⁻¹ with ha
    have hττ : a * ENNReal.ofReal |(D i).τ₀| = 1 := by
      rw [ha, ← ENNReal.ofReal_mul (inv_nonneg.2 hτa.le), inv_mul_cancel₀ hτa.ne', ENNReal.ofReal_one]
    -- the pieces of the reading
    have hX := hK35 ((H.G.atlas i).scaledReading (D i).φ x) η' Dψ hadm
    have hY := hK1 ((H.G.atlas i).scaledReading (D i).φ x) Dη T hadm
    have hcong : holderENormOn 0 α s ((H.G.atlas i).scaledReading (k := 1)
          (fun y => (-1 : ℝ) • sdoRatB35 (atPoint (k := 3) (D i).φ y) (atPoint (k := 3) ηf y)
              (atPoint (k := 5) (TauCeti.mextDeriv (D i).ψ) y) +
            (-(D i).τ₀⁻¹) • sdoRatB44 (atPoint (k := 3) (D i).φ y)
              (atPoint (k := 4) (TauCeti.mextDeriv ηf) y) (atPoint (k := 4) (D i).T₁ y)) x) =
        holderENormOn 0 α s (((-1 : ℝ) • fun p => sdoRatB35
            (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (η' p) (Dψ p)) +
          ((-(D i).τ₀⁻¹) • fun p => hdB (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p)
            (Dη p) (T p))) :=
      gh_h0_congr α _ (fun p hp => by
        rw [hj_aP_reading (D i) (H.G.atlas i) ηf x p hp, hd_rat44_eq]
        rfl)
    have hadd := holderENormOn_add_le_of 0 α s ((-1 : ℝ) • fun p => sdoRatB35
            (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (η' p) (Dψ p))
          ((-(D i).τ₀⁻¹) • fun p => hdB (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p)
            (Dη p) (T p))
      (fun i hi x _ => by
        obtain rfl : i = 0 := Nat.le_zero.1 hi
        exact iteratedFDeriv_zero_add _ _ 0 le_rfl x (mem_univ x))
    have e1 := holderENormOn_smul_of 0 α s (-1 : ℝ) (fun p => sdoRatB35
            (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (η' p) (Dψ p))
      (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
    have e2 := holderENormOn_smul_of 0 α s (-(D i).τ₀⁻¹)
      (fun p => hdB (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (Dη p) (T p))
      (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
    have hn1 : ‖(-1 : ℝ)‖ₑ = 1 := by simp
    have hn2 : ‖-(D i).τ₀⁻¹‖ₑ = a := by
      rw [← ofReal_norm, norm_neg, Real.norm_eq_abs, abs_inv]
    rw [hn1, one_mul] at e1
    rw [hn2] at e2
    -- bounds for the factors
    set W0 := ScaleAtlas.weight (D i) δ 0 x with hW0
    set w1 := ScaleAtlas.weight (D i) δ 1 x with hw1
    have hw1e : w1 = W0 * ENNReal.ofReal ((D i).ρ x) := by
      rw [hw1, hW0, hj_weight_one, hj_weight_zero]
    have hNXle : W0 * holderENormOn 1 α s η' ≤ NX := by
      rw [hNX, ScaleAtlas.weightedNorm_eq]
      exact le_iSup (fun x => ScaleAtlas.weight (D i) δ 0 x *
        holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading ηf x)) x
    have hη'd : DifferentiableOn ℝ η' s :=
      (((H.G.atlas i).contDiff_scaledReading ηf hζ x).differentiable (by simp)).differentiableOn
    have hη0 : W0 * holderENormOn 0 α s η' ≤ 2 * NX := by
      have h := gh_h0_le_h1 (c := (0 : E7)) (r := H.G.c₀) H.hα1.le H.G.c₀_lt_one.le hη'd
      calc W0 * holderENormOn 0 α s η' ≤ W0 * (2 * holderENormOn 1 α s η') := by gcongr
        _ = 2 * (W0 * holderENormOn 1 α s η') := by ring
        _ ≤ 2 * NX := by gcongr
    have hDη0 : w1 * holderENormOn 0 α s Dη ≤ 4 * NX := by
      have h := hj_d_bound (D i) (H.G.atlas i) ηf hζ δ x
      have h4 : ENNReal.ofReal (((3 : ℕ) : ℝ) + 1) = 4 := by
        rw [show (((3 : ℕ) : ℝ) + 1) = 4 by norm_num]; simp
      rw [h4] at h
      calc w1 * holderENormOn 0 α s Dη ≤ 4 * (W0 * holderENormOn 1 α s η') := h
        _ ≤ 4 * NX := by gcongr
    -- smallness of `T̃`
    have hT1 : (H.G.atlas i).weightedNorm 1 0 0 (D i).T₁ ≤ ENNReal.ofReal (e i * |(D i).τ₀|) := hT i
    have hw00 : ScaleAtlas.weight (D i) 0 0 x = 1 := by
      unfold ScaleAtlas.weight G2Datum.w
      simp
    have hTsm : holderENormOn 1 α s T ≤ ENNReal.ofReal (|e i| * |(D i).τ₀|) := by
      have h1 : ScaleAtlas.weight (D i) 0 0 x * holderENormOn 1 α s T ≤
          (H.G.atlas i).weightedNorm 1 0 0 (D i).T₁ := by
        rw [ScaleAtlas.weightedNorm_eq]
        exact le_iSup (fun x => ScaleAtlas.weight (D i) 0 0 x *
          holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (D i).T₁ x)) x
      rw [hw00, one_mul] at h1
      refine h1.trans (hT1.trans ?_)
      gcongr
      exact le_abs_self _
    have hTd : DifferentiableOn ℝ T s :=
      (((H.G.atlas i).contDiff_scaledReading (D i).T₁ hT1s x).differentiable (by simp)).differentiableOn
    have haT : a * holderENormOn 0 α s T ≤ 2 * ENNReal.ofReal |e i| := by
      have h := gh_h0_le_h1 (c := (0 : E7)) (r := H.G.c₀) H.hα1.le H.G.c₀_lt_one.le hTd
      calc a * holderENormOn 0 α s T ≤ a * (2 * ENNReal.ofReal (|e i| * |(D i).τ₀|)) := by
            gcongr
            exact h.trans (by gcongr)
        _ = 2 * ENNReal.ofReal |e i| * (a * ENNReal.ofReal |(D i).τ₀|) := by
            rw [ENNReal.ofReal_mul (abs_nonneg _)]; ring
        _ = 2 * ENNReal.ofReal |e i| := by rw [hττ, mul_one]
    -- `ρ ‖dψ̃‖ ≤ 5 |e|`
    have hDψsm : Dψ = (-(D i).τ₀)⁻¹ •
        (H.G.atlas i).scaledReading (k := 5) (TauCeti.mextDeriv (D i).T₁) x := by
      funext p
      rw [hDψ, hdψ]
      exact hj_sr_smul (D i) (H.G.atlas i) _ _ x p
    have hDψn : ‖(-(D i).τ₀)⁻¹‖ₑ = a := by
      rw [← ofReal_norm, norm_inv, norm_neg, Real.norm_eq_abs]
    have hDψ0 : holderENormOn 0 α s Dψ = a * holderENormOn 0 α s
        ((H.G.atlas i).scaledReading (k := 5) (TauCeti.mextDeriv (D i).T₁) x) := by
      rw [hDψsm, holderENormOn_smul_of 0 α s ((-(D i).τ₀)⁻¹)
        ((H.G.atlas i).scaledReading (k := 5) (TauCeti.mextDeriv (D i).T₁) x)
        (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y)), hDψn]
    have hdT := hj_d_bound (D i) (H.G.atlas i) (D i).T₁ hT1s 0 x
    rw [hj_weight_one, hj_weight_zero] at hdT
    have hw0x : (D i).w 0 x = 1 := by
      unfold G2Datum.w; simp
    rw [hw0x] at hdT
    have hρDψ : ENNReal.ofReal ((D i).ρ x) * holderENormOn 0 α s Dψ ≤ 5 * ENNReal.ofReal |e i| := by
      rw [hDψ0]
      have h5 : ENNReal.ofReal (((4 : ℕ) : ℝ) + 1) = 5 := by
        rw [show (((4 : ℕ) : ℝ) + 1) = 5 by norm_num]; simp
      rw [h5] at hdT
      simp only [inv_one, ENNReal.ofReal_one, one_mul] at hdT
      have hH1 : holderENormOn 1 α s ((H.G.atlas i).scaledReading (D i).T₁ x) ≤
          ENNReal.ofReal (|e i| * |(D i).τ₀|) := hTsm
      calc ENNReal.ofReal ((D i).ρ x) * (a * holderENormOn 0 α s
              ((H.G.atlas i).scaledReading (k := 5) (TauCeti.mextDeriv (D i).T₁) x))
          = a * (ENNReal.ofReal ((D i).ρ x) * holderENormOn 0 α s
              ((H.G.atlas i).scaledReading (k := 5) (TauCeti.mextDeriv (D i).T₁) x)) := by ring
        _ ≤ a * (5 * ENNReal.ofReal (|e i| * |(D i).τ₀|)) := by
            refine mul_le_mul' le_rfl (hdT.trans ?_)
            exact mul_le_mul' le_rfl hH1
        _ = 5 * ENNReal.ofReal |e i| * (a * ENNReal.ofReal |(D i).τ₀|) := by
            rw [ENNReal.ofReal_mul (abs_nonneg _)]; ring
        _ = 5 * ENNReal.ofReal |e i| := by rw [hττ, mul_one]
    -- assemble
    rw [hcong]
    calc w1 * holderENormOn 0 α s (((-1 : ℝ) • fun p => sdoRatB35
            (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (η' p) (Dψ p)) +
          ((-(D i).τ₀⁻¹) • fun p => hdB (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p)
            (Dη p) (T p)))
        ≤ w1 * (holderENormOn 0 α s ((-1 : ℝ) • fun p => sdoRatB35
            (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (η' p) (Dψ p)) +
          holderENormOn 0 α s ((-(D i).τ₀⁻¹) • fun p => hdB
            (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (Dη p) (T p))) := by gcongr
      _ = w1 * (holderENormOn 0 α s (fun p => sdoRatB35
            (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (η' p) (Dψ p)) +
          a * holderENormOn 0 α s (fun p => hdB
            (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (Dη p) (T p))) := by
          rw [e1, e2]
      _ ≤ w1 * (ENNReal.ofReal K35 * holderENormOn 0 α s η' * holderENormOn 0 α s Dψ +
          a * (ENNReal.ofReal K1 * holderENormOn 0 α s Dη * holderENormOn 0 α s T)) := by gcongr
      _ = ENNReal.ofReal K35 * (W0 * holderENormOn 0 α s η') *
            (ENNReal.ofReal ((D i).ρ x) * holderENormOn 0 α s Dψ) +
          ENNReal.ofReal K1 * (w1 * holderENormOn 0 α s Dη) * (a * holderENormOn 0 α s T) := by
          rw [hw1e]; ring
      _ ≤ ENNReal.ofReal K35 * (2 * NX) * (5 * ENNReal.ofReal |e i|) +
          ENNReal.ofReal K1 * (4 * NX) * (2 * ENNReal.ofReal |e i|) := by gcongr
      _ = ENNReal.ofReal ε' * NX := by
          rw [hε', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
          simp only [ENNReal.ofReal_ofNat]
          ring
  have hbound : (H.G.atlas i).weightedNorm 0 δ 1 (fun y => (-1 : ℝ) • sdoRatB35 (atPoint (k := 3) (D i).φ y)
      (atPoint (k := 3) ηf y) (atPoint (k := 5) (TauCeti.mextDeriv (D i).ψ) y) +
      (-(D i).τ₀⁻¹) • sdoRatB44 (atPoint (k := 3) (D i).φ y)
        (atPoint (k := 4) (TauCeti.mextDeriv ηf) y) (atPoint (k := 4) (D i).T₁ y)) ≤
      ENNReal.ofReal ε' * NX :=
    (le_of_eq (ScaleAtlas.weightedNorm_eq (H.G.atlas i) 0 δ 1 _)).trans (iSup_le key)
  have hne : ENNReal.ofReal ε' * NX ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (S.finX η)
  have h := ENNReal.toReal_mono hne hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε'0, hNXe, ENNReal.toReal_ofReal (norm_nonneg _)] at h
  exact h

end Existence
end EinsteinSmallDiameter
