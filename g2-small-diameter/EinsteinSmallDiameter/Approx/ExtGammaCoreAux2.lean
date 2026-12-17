import EinsteinSmallDiameter.Approx.ExtGammaDefsU
import EinsteinSmallDiameter.Approx.ShellSplitAux4
import EinsteinSmallDiameter.Approx.PointRefChartsBase
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux1
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux3
import EinsteinSmallDiameter.Approx.ShellSplit

/-!
# X3: descent of a `Q₈`- and `coreGroup`-invariant form of `W` to the core cover (lemma `exists_descent` of `ExtGammaLeaves.lean`)

`x3_exists_descent'` (invariance only on `{g_s|z|² < 3r₁/2}`) and `x3_exists_descent` (the statement of `exists_descent`).
Route: `x3F : {R₁ < |z|²} → E3 × Y` is a local diffeomorphism for the `E7`-structure (`x3_endCore_localDiffeoAt`);
`c·ΓW` (`x3Cut`) is smooth on the whole source and invariant under the deck maps `x3Tau`; descent by
`IsLocalDiffeomorph.exists_mpullback_eq_iff` gives an ambient smooth form `G` (`x3_descent_G`), `Γ = Subtype.val^*G`.
`coreGroup`-invariance by the `SU(2)` lifts of `x3_exists_lift` and `x3_G_inv`.
-/

open scoped ContDiff Manifold ENNReal
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil AHEndModel Models
open EndDefs
open ShellWT

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem x3_endCore_localDiffeoAt (AH : AtiyahHitchinData) (w : W) (hw : AH.R₁ < sqNorm w.2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, W) 𝓘₇ ∞ (endCore AH) w := by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (id : E3 → E3) w.1 :=
    (Diffeomorph.refl 𝓘(ℝ, E3) E3 ∞).isLocalDiffeomorph _
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, C2) 𝓘₄ ∞ AH.endMap w.2 := AH.endMap_localDiffeo ⟨w.2, hw⟩
  have h3 := h1.prodMap h2
  rw [coreChartedSpace_eq]
  let _ := Φ37.toHomeomorph.chartedSpaceComp (E3 × AH.Y)
  let D := Φ37.chartedSpaceCompDiffeomorph (E3 × AH.Y)
  have h5 := h3.comp (hg := (D.symm.isLocalDiffeomorph _ : IsLocalDiffeomorphAt (𝓘(ℝ, E3).prod 𝓘₄) 𝓘₇ ∞ D.symm (Prod.map id AH.endMap (w.1, w.2))))
  rw [← modelWithCornersSelf_prod] at h5
  have e : (⇑D.symm ∘ Prod.map id AH.endMap : E3 × C2 → E3 × AH.Y) = endCore AH := rfl
  rw [e] at h5
  rw [chartedSpaceSelf_prod] at h5
  exact h5


/-- `(n, z) ↦ (n, τ z)` as a continuous linear map of `W`. -/
noncomputable def x3Tau (i : ℕ × Bool) : W →L[ℝ] W :=
  (ContinuousLinearMap.fst ℝ E3 C2).prod ((tauL i).comp (ContinuousLinearMap.snd ℝ E3 C2))

theorem x3Tau_apply (i : ℕ × Bool) (w : W) : x3Tau i w = (w.1, tauL i w.2) := rfl

/-- The open set `{R₁ < |z|², g_s|z|² < r₁}` of `W`. -/
def x3S (AH : AtiyahHitchinData) : TopologicalSpace.Opens W :=
  ⟨{w : W | AH.R₁ < sqNorm w.2}, isOpen_lt continuous_const (AHEndAux.sqNorm_cont.comp continuous_snd)⟩

theorem x3_mem_S {AH : AtiyahHitchinData} {w : W} :
    w ∈ x3S AH ↔ AH.R₁ < sqNorm w.2 := Iff.rfl

/-- The deck map on `S`. -/
noncomputable def x3Sigma (AH : AtiyahHitchinData) (i : ℕ × Bool) (x : x3S AH) : x3S AH :=
  ⟨x3Tau i x.1, by
    rw [x3_mem_S, x3Tau_apply]; simp only [sqNorm_tauL]; exact (x3_mem_S.1 x.2)⟩

theorem contMDiff_x3Sigma (AH : AtiyahHitchinData) (i : ℕ × Bool) :
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ (x3Sigma AH i) := by
  refine ContMDiff.of_comp_isLocalDiffeomorph (TauCeti.isLocalDiffeomorph_subtype_val (U := x3S AH))
    (Continuous.subtype_mk ((x3Tau i).continuous.comp continuous_subtypeVal) _) ?_
  exact ((x3Tau i).contDiff.contMDiff).comp contMDiff_subtypeVal

theorem mfderiv_x3Sigma (AH : AtiyahHitchinData) (i : ℕ × Bool) (x : x3S AH)
    (v : TangentSpace 𝓘(ℝ, W) x) :
    (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (x3Sigma AH i) x v : W) = x3Tau i (v : W) := by
  have hσ : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, W) (x3Sigma AH i) x :=
    (contMDiff_x3Sigma AH i).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, W) (Subtype.val : x3S AH → W) (x3Sigma AH i x) :=
    (contMDiff_subtypeVal (I := 𝓘(ℝ, W)) (n := ∞) (U := x3S AH)).mdifferentiableAt (by simp)
  have hval2 : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, W) (Subtype.val : x3S AH → W) x :=
    (contMDiff_subtypeVal (I := 𝓘(ℝ, W)) (n := ∞) (U := x3S AH)).mdifferentiableAt (by simp)
  have hc1 := mfderiv_comp x hval hσ
  have hc2 := mfderiv_comp x ((x3Tau i).differentiableAt.mdifferentiableAt (x := x.1)) hval2
  have e : (Subtype.val ∘ x3Sigma AH i : x3S AH → W) = (x3Tau i) ∘ Subtype.val := rfl
  rw [e] at hc1
  have h3 := congrArg (fun L => L v) (hc1.symm.trans hc2)
  simp only [ContinuousLinearMap.comp_apply] at h3
  rw [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.mfderiv_subtype_val] at h3
  rw [mfderiv_eq_fderiv, (x3Tau i).fderiv] at h3
  exact h3

/-- The covering map `S → E3 × Y`. -/
noncomputable def x3F (AH : AtiyahHitchinData) (x : x3S AH) : E3 × AH.Y := endCore AH x.1

theorem x3F_localDiffeo (AH : AtiyahHitchinData) :
    IsLocalDiffeomorph 𝓘(ℝ, W) 𝓘₇ ∞ (x3F AH) := fun x =>
  (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, W)) (n := ∞) (U := x3S AH) x).comp
    (hg := (x3_endCore_localDiffeoAt AH x.1 (x3_mem_S.1 x.2) : IsLocalDiffeomorphAt 𝓘(ℝ, W) 𝓘₇ ∞ (endCore AH) (Subtype.val x)))


/-- The tangent-space-valued form `ΓW` read on `S`. -/
def x3Alpha (AH : AtiyahHitchinData) {k : ℕ} (ΓW : EndRough k) :
    TauCeti.RoughForm 𝓘(ℝ, W) (x3S AH) ℝ k := fun x => ΓW x.1

theorem x3_alpha_smooth (AH : AtiyahHitchinData) {k : ℕ} (ΓW : EndRough k)
    (hs : ContDiffOn ℝ ∞ ΓW (x3S AH : Set W)) :
    TauCeti.IsSmoothForm 𝓘(ℝ, W) ∞ (x3Alpha AH ΓW) :=
  (TauCeti.isSmoothForm_opens_iff (U := x3S AH) (ω₀ := ΓW) (fun x => rfl)).2 hs

theorem x3_alpha_inv (AH : AtiyahHitchinData) {k : ℕ} (ΓW : EndRough k)
    (hinv : ∀ i : ℕ × Bool, EndInv ΓW (x3Tau i)) (i : ℕ × Bool) :
    TauCeti.mpullback 𝓘(ℝ, W) 𝓘(ℝ, W) (x3Sigma AH i) (x3Alpha AH ΓW) = x3Alpha AH ΓW := by
  funext x
  ext u
  rw [TauCeti.mpullback_apply]
  have : (fun l => (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (x3Sigma AH i) x (u l) : W)) = fun l => x3Tau i (u l : W) :=
    funext fun l => mfderiv_x3Sigma AH i x (u l)
  show ΓW (x3Tau i x.1) (fun l => (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (x3Sigma AH i) x (u l) : W)) = ΓW x.1 u
  rw [this]
  have h := congrArg (fun L => L u) (hinv i x.1)
  rw [(x3Tau i).fderiv] at h
  exact h

theorem x3_descent_amb (AH : AtiyahHitchinData) {k : ℕ} (ΓW : EndRough k)
    (hinv : ∀ i : ℕ × Bool, EndInv ΓW (x3Tau i)) :
    ∃ om : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ k,
      TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (x3F AH) om = x3Alpha AH ΓW := by
  have hf := x3F_localDiffeo AH
  refine (hf.exists_mpullback_eq_iff (by simp) (σ := x3Sigma AH)
    (fun i => (contMDiff_x3Sigma AH i).mdifferentiable (by simp))
    (fun i => funext fun x => ?_)
    (fun x y hxy => ?_)
    (α := x3Alpha AH ΓW)).2 (x3_alpha_inv AH ΓW hinv)
  · show endCore AH (x3Tau i x.1) = endCore AH x.1
    unfold endCore
    rw [x3Tau_apply]
    exact Prod.ext rfl (endMap_tauL AH i x.1.2 (x3_mem_S.1 x.2))
  · have hxy' : endCore AH x.1 = endCore AH y.1 := hxy
    have h1 : (x.1 : W).1 = (y.1 : W).1 := by simpa [endCore] using congrArg Prod.fst hxy'
    have h2 : AH.endMap (x.1 : W).2 = AH.endMap (y.1 : W).2 := by simpa [endCore] using congrArg Prod.snd hxy'
    obtain ⟨m, hm⟩ := (AH.endMap_eq_iff x.1.2 y.1.2 (x3_mem_S.1 x.2) (x3_mem_S.1 y.2)).1 h2
    rcases hm with hm | hm
    · right; exact ⟨(m, false), Subtype.ext (Prod.ext h1 (by simp [x3Sigma, x3Tau_apply, tauL_apply, hm]))⟩
    · right; exact ⟨(m, true), Subtype.ext (Prod.ext h1 (by simp [x3Sigma, x3Tau_apply, tauL_apply, hm]))⟩


/-- Cut-off `1` on `g_s|z|² ≤ r₁`, `0` on `g_s|z|² ≥ 5r₁/4`. -/
noncomputable def x3Cut (P : Params) (w : W) : ℝ :=
  Real.smoothTransition ((5 * P.r1 / 4 - P.gs * sqNorm w.2) / (P.r1 / 4))

theorem x3Cut_contDiff (P : Params) : ContDiff ℝ ∞ (x3Cut P) := by
  unfold x3Cut
  refine Real.smoothTransition.contDiff.comp ?_
  refine (contDiff_const.sub (contDiff_const.mul (AHEndAux.sqNorm_contDiff.comp contDiff_snd))).div_const _

theorem x3Cut_one (P : Params) (w : W) (h : P.gs * sqNorm w.2 ≤ P.r1) : x3Cut P w = 1 := by
  unfold x3Cut
  apply Real.smoothTransition.one_of_one_le
  have := P.r1_pos
  rw [le_div_iff₀ (by positivity)]; linarith

theorem x3Cut_zero (P : Params) (w : W) (h : 5 * P.r1 / 4 ≤ P.gs * sqNorm w.2) : x3Cut P w = 0 := by
  unfold x3Cut
  apply Real.smoothTransition.zero_of_nonpos
  have := P.r1_pos
  apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem x3Cut_tau (P : Params) (T : W → W) (hT : ∀ w, sqNorm (T w).2 = sqNorm w.2) (w : W) :
    x3Cut P (T w) = x3Cut P w := by
  unfold x3Cut; rw [hT]

/-- `α' = c · ΓW`: smooth on all of `W`. -/
theorem x3_cutForm_smooth (P : Params) {k : ℕ} (ΓW : EndRough k)
    (hs : ContDiffOn ℝ ∞ ΓW {w : W | P.gs * sqNorm w.2 < 3 * P.r1 / 2}) :
    ContDiff ℝ ∞ (fun w : W => x3Cut P w • ΓW w) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  have hopen : IsOpen {w : W | P.gs * sqNorm w.2 < 3 * P.r1 / 2} :=
    isOpen_lt (continuous_const.mul (AHEndAux.sqNorm_cont.comp continuous_snd)) continuous_const
  by_cases hw : P.gs * sqNorm w.2 < 3 * P.r1 / 2
  · exact ((x3Cut_contDiff P).contDiffAt).smul (hs.contDiffAt (hopen.mem_nhds hw))
  · have hr := P.r1_pos
    have hopen2 : IsOpen {w : W | 5 * P.r1 / 4 < P.gs * sqNorm w.2} :=
      isOpen_lt continuous_const (continuous_const.mul (AHEndAux.sqNorm_cont.comp continuous_snd))
    have hmem : w ∈ {w : W | 5 * P.r1 / 4 < P.gs * sqNorm w.2} := by
      rw [Set.mem_setOf_eq]; linarith [not_lt.mp hw]
    refine (contDiffAt_const (c := (0 : EndForm k))).congr_of_eventuallyEq ?_
    filter_upwards [hopen2.mem_nhds hmem] with w' hw'
    rw [x3Cut_zero P w' (le_of_lt hw'), zero_smul]



/-- Invariance of a form of `W` under `T` on the set `R` only. -/
def EndInvOn {k : ℕ} (fo : EndRough k) (T : W → W) (R : Set W) : Prop :=
  ∀ w ∈ R, (fo (T w)).compContinuousLinearMap (fderiv ℝ T w) = fo w

/-- The region `{g_s|z|² < 3r₁/2}` where `Γ_W` is smooth. -/
def x3R (P : Params) : Set W := {w : W | P.gs * sqNorm w.2 < 3 * P.r1 / 2}

/-- `Q₈`-invariance on the region `x3R P`. -/
def Q8InvOn {k : ℕ} (fo : EndRough k) (P : Params) : Prop :=
  EndInvOn fo (fun w ↦ (w.1, Complex.I • w.2)) (x3R P) ∧ EndInvOn fo (fun w ↦ (w.1, Jq w.2)) (x3R P)

/-- `coreGroup`-lift invariance on the region `x3R P`. -/
def CoreLiftInvOn {k : ℕ} (fo : EndRough k) (P : Params) : Prop :=
  ∀ (g : coreGroup) (L : C2 →L[ℝ] C2), (∀ z, sqNorm (L z) = sqNorm z) →
    (∀ z, L (Complex.I • z) = Complex.I • L z) → (∀ z, L (Jq z) = Jq (L z)) →
    (∀ z, xh (L z) = Matrix.mulVec ((rho g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) (xh z)) →
    EndInvOn fo (fun w ↦ (coreN g.1 w.1, L w.2)) (x3R P)

theorem x3_cutForm_endInv (P : Params) {k : ℕ} (ΓW : EndRough k) (T : W → W)
    (hT : ∀ w, sqNorm (T w).2 = sqNorm w.2) (h : EndInvOn ΓW T (x3R P)) :
    EndInv (fun w : W => x3Cut P w • ΓW w) T := by
  intro w
  have hc : x3Cut P (T w) = x3Cut P w := x3Cut_tau P _ hT w
  show (x3Cut P (T w) • ΓW (T w)).compContinuousLinearMap (fderiv ℝ T w) = x3Cut P w • ΓW w
  rw [hc]
  by_cases hw : w ∈ x3R P
  · have h' := h w hw
    ext v
    have hv := congrArg (fun F => F v) h'
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] at hv ⊢
    rw [hv]
  · have hr := P.r1_pos
    have h0 : x3Cut P w = 0 := x3Cut_zero P w (by
      have : 3 * P.r1 / 2 ≤ P.gs * sqNorm w.2 := not_lt.mp hw
      linarith)
    rw [h0, zero_smul, zero_smul]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl

theorem x3_descent_G (P : Params) (AH : AtiyahHitchinData) (hfar : 16 * P.gs * AH.R₁ < Scales.rc P)
    {k : ℕ} (ΓW : EndRough k)
    (hs : ContDiffOn ℝ ∞ ΓW {w : W | P.gs * sqNorm w.2 < 3 * P.r1 / 2})
    (h0 : ∀ w : W, P.gs * sqNorm w.2 ≤ Scales.rc P / 8 → ΓW w = 0)
    (hinv : ∀ i : ℕ × Bool, EndInvOn ΓW (x3Tau i) (x3R P)) :
    ∃ G : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ G ∧
      (∀ q : E3 × AH.Y, ¬ AH.R₁ < AH.r q.2 → G q = 0) ∧
      TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (x3F AH) G = x3Alpha AH (fun w => x3Cut P w • ΓW w) := by
  classical
  have hR : 0 < AH.R₁ := by linarith [AH.two_lt_R₁]
  have hα : ContDiff ℝ ∞ (fun w : W => x3Cut P w • ΓW w) := x3_cutForm_smooth P ΓW hs
  have hαinv : ∀ i : ℕ × Bool, EndInv (fun w : W => x3Cut P w • ΓW w) (x3Tau i) := fun i =>
    x3_cutForm_endInv P ΓW (x3Tau i) (fun w => by simp [x3Tau_apply, sqNorm_tauL]) (hinv i)
  obtain ⟨om, hom⟩ := x3_descent_amb AH (fun w : W => x3Cut P w • ΓW w) hαinv
  have hf := x3F_localDiffeo AH
  have hαs : TauCeti.IsSmoothForm 𝓘(ℝ, W) ∞ (x3Alpha AH (fun w : W => x3Cut P w • ΓW w)) :=
    x3_alpha_smooth AH _ hα.contDiffOn
  let G : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ k := fun q => if AH.R₁ < AH.r q.2 then om q else 0
  have hr_open : IsOpen {q : E3 × AH.Y | AH.R₁ < AH.r q.2} :=
    isOpen_lt continuous_const (AH.r_continuous.comp continuous_snd)
  refine ⟨G, ?_, fun q hq => by simp [G, hq], ?_⟩
  · rw [TauCeti.isSmoothForm_def]
    intro q
    by_cases hq : AH.R₁ < AH.r q.2
    · obtain ⟨z, hz, hzq⟩ := AH.endMap_surj q.2 hq
      let x : x3S AH := ⟨(q.1, z), hz⟩
      have hxq : x3F AH x = q := Prod.ext rfl hzq
      have hev : ∀ᶠ y in nhds q, AH.R₁ < AH.r y.2 := hr_open.mem_nhds hq
      have hs' := ((hf x).contMDiffAt_mpullback_form_iff (m := ∞) (by simp)).1
        (by rw [hom]; exact hαs.contMDiff x)
      rw [hxq] at hs'
      refine hs'.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      have hy' : AH.R₁ < AH.r y.2 := hy
      simp [G, hy']
    · have hlt : ∀ᶠ y in nhds q, AH.r y.2 < 3 * AH.R₁ / 2 :=
        (isOpen_lt (AH.r_continuous.comp continuous_snd) continuous_const).mem_nhds (by
          show AH.r q.2 < 3 * AH.R₁ / 2
          linarith [not_lt.mp hq])
      have hz := (TauCeti.IsSmoothForm.zero (I := 𝓘₇) (M := E3 × AH.Y) (F := ℝ) (k := k) ∞).contMDiff q
      refine hz.congr_of_eventuallyEq ?_
      filter_upwards [hlt] with y hy
      have hG0 : G y = 0 := by
        by_cases hy2 : AH.R₁ < AH.r y.2
        · obtain ⟨z, hz2, hzy⟩ := AH.endMap_surj y.2 hy2
          let x : x3S AH := ⟨(y.1, z), hz2⟩
          have hxy : x3F AH x = y := Prod.ext rfl hzy
          have hzs : sqNorm z < 3 * AH.R₁ / 2 := by rw [← AH.r_endMap z hz2, hzy]; exact hy
          have hrc : P.gs * sqNorm z ≤ Scales.rc P / 8 := by
            have := P.gs_pos
            nlinarith
          have h1 : TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (x3F AH) om x = 0 := by
            rw [hom]; show x3Cut P x.1 • ΓW x.1 = 0
            rw [h0 x.1 hrc, smul_zero]
          have h2 := ((hf x).mpullback_apply_eq_zero_iff (by simp)).1 h1
          rw [hxy] at h2
          show (if AH.R₁ < AH.r y.2 then om y else 0) = 0
          rw [if_pos hy2]; exact h2
        · show (if AH.R₁ < AH.r y.2 then om y else 0) = 0
          rw [if_neg hy2]
      simp [hG0]
  · funext x
    ext u
    rw [TauCeti.mpullback_apply]
    have hr : AH.R₁ < AH.r (x3F AH x).2 := by
      show AH.R₁ < AH.r (AH.endMap x.1.2)
      rw [AH.r_endMap _ (x3_mem_S.1 x.2)]; exact x3_mem_S.1 x.2
    have e : G (x3F AH x) = om (x3F AH x) := by simp [G, hr]
    rw [e, ← hom, TauCeti.mpullback_apply]

/-- `(z₁, z₂) ↦ (a z₁, b z₂)`. -/
noncomputable def x3Diag (a b : ℂ) : C2 →L[ℝ] C2 :=
  (((ContinuousLinearMap.mul ℝ ℂ a).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))).prod
    ((ContinuousLinearMap.mul ℝ ℂ b).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

/-- `(z₁, z₂) ↦ (a z₂, b z₁)`. -/
noncomputable def x3Anti (a b : ℂ) : C2 →L[ℝ] C2 :=
  (((ContinuousLinearMap.mul ℝ ℂ a).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).prod
    ((ContinuousLinearMap.mul ℝ ℂ b).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

theorem x3Diag_apply (a b : ℂ) (z : C2) : x3Diag a b z = (a * z.1, b * z.2) := rfl
theorem x3Anti_apply (a b : ℂ) (z : C2) : x3Anti a b z = (a * z.2, b * z.1) := rfl

/-- Lifts to `ℂ²` of the four diagonal sign matrices of determinant one. -/
theorem x3_exists_lift (a b c : ℝ)
    (h : (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = -1 ∧ b = -1 ∧ c = 1) ∨ (a = -1 ∧ b = 1 ∧ c = -1) ∨
      (a = 1 ∧ b = -1 ∧ c = -1)) :
    ∃ L : C2 →L[ℝ] C2, (∀ z, sqNorm (L z) = sqNorm z) ∧ (∀ z, L (Complex.I • z) = Complex.I • L z) ∧
      (∀ z, L (Jq z) = Jq (L z)) ∧
      (∀ z, xh (L z) = Matrix.mulVec (Matrix.diagonal ![a, b, c]) (xh z)) := by
  have hxh : ∀ z, xh z = ![2 * (z.1 * (starRingEnd ℂ) z.2).re, -2 * (z.1 * (starRingEnd ℂ) z.2).im,
      Complex.normSq z.1 - Complex.normSq z.2] := fun z => rfl
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨ContinuousLinearMap.id ℝ C2, fun z => rfl, fun z => rfl, fun z => rfl, fun z => ?_⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine ⟨x3Diag Complex.I (-Complex.I), fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
    · simp [x3Diag_apply, sqNorm, Complex.normSq_mul]
    · simp [x3Diag_apply]; try (constructor <;> try ring)
    · simp [x3Diag_apply, Jq, EndModel.J]
      try (constructor <;> try ring)
    · rw [hxh, hxh]
      ext i; fin_cases i <;> simp [x3Diag_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> try ring
  · refine ⟨x3Anti (-1) 1, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
    · simp [x3Anti_apply, sqNorm]; try ring
    · simp [x3Anti_apply]
    · simp [x3Anti_apply, Jq, EndModel.J]
      try (constructor <;> try ring)
    · rw [hxh, hxh]
      ext i; fin_cases i <;> simp [x3Anti_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> try ring
  · refine ⟨x3Anti Complex.I Complex.I, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
    · simp [x3Anti_apply, sqNorm, Complex.normSq_mul]; try ring
    · simp [x3Anti_apply]; try (constructor <;> try ring)
    · simp [x3Anti_apply, Jq, EndModel.J]; try (constructor <;> try ring)
    · rw [hxh, hxh]
      ext i; fin_cases i <;> simp [x3Anti_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> try ring


/-- Restriction to `S` of a smooth map `T` of `W` which preserves `|z|²`. -/
noncomputable def x3Res (AH : AtiyahHitchinData) (T : W → W) (hT : ∀ w, sqNorm (T w).2 = sqNorm w.2)
    (x : x3S AH) : x3S AH :=
  ⟨T x.1, by rw [x3_mem_S, hT]; exact x3_mem_S.1 x.2⟩

theorem contMDiff_x3Res (AH : AtiyahHitchinData) (T : W → W) (hT : ∀ w, sqNorm (T w).2 = sqNorm w.2)
    (hs : ContDiff ℝ ∞ T) : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ (x3Res AH T hT) := by
  refine ContMDiff.of_comp_isLocalDiffeomorph (TauCeti.isLocalDiffeomorph_subtype_val (U := x3S AH))
    (Continuous.subtype_mk (hs.continuous.comp continuous_subtypeVal) _) ?_
  exact (hs.contMDiff).comp contMDiff_subtypeVal

theorem mfderiv_x3Res (AH : AtiyahHitchinData) (T : W → W) (hT : ∀ w, sqNorm (T w).2 = sqNorm w.2)
    (hs : ContDiff ℝ ∞ T) (x : x3S AH) (v : TangentSpace 𝓘(ℝ, W) x) :
    (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (x3Res AH T hT) x v : W) = fderiv ℝ T x.1 (v : W) := by
  have hσ : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, W) (x3Res AH T hT) x :=
    (contMDiff_x3Res AH T hT hs).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, W) (Subtype.val : x3S AH → W) (x3Res AH T hT x) :=
    (contMDiff_subtypeVal (I := 𝓘(ℝ, W)) (n := ∞) (U := x3S AH)).mdifferentiableAt (by simp)
  have hval2 : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, W) (Subtype.val : x3S AH → W) x :=
    (contMDiff_subtypeVal (I := 𝓘(ℝ, W)) (n := ∞) (U := x3S AH)).mdifferentiableAt (by simp)
  have hc1 := mfderiv_comp x hval hσ
  have hc2 := mfderiv_comp x ((hs.differentiable (by simp)).differentiableAt.mdifferentiableAt (x := x.1)) hval2
  have e : (Subtype.val ∘ x3Res AH T hT : x3S AH → W) = T ∘ Subtype.val := rfl
  rw [e] at hc1
  have h3 := congrArg (fun L => L v) (hc1.symm.trans hc2)
  simp only [ContinuousLinearMap.comp_apply] at h3
  rw [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.mfderiv_subtype_val] at h3
  rw [mfderiv_eq_fderiv] at h3
  exact h3

theorem x3_mfderiv_F (AH : AtiyahHitchinData) (x : x3S AH) (v : TangentSpace 𝓘(ℝ, W) x) :
    mfderiv 𝓘(ℝ, W) 𝓘₇ (x3F AH) x v = mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) x.1 (v : W) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, W) 𝓘₇ (endCore AH) x.1 :=
    (x3_endCore_localDiffeoAt AH x.1 (x3_mem_S.1 x.2)).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, W) (Subtype.val : x3S AH → W) x :=
    (contMDiff_subtypeVal (I := 𝓘(ℝ, W)) (n := ∞) (U := x3S AH)).mdifferentiableAt (by simp)
  have : mfderiv 𝓘(ℝ, W) 𝓘₇ (x3F AH) x =
      (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) x.1).comp (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (Subtype.val : x3S AH → W) x) :=
    mfderiv_comp x hd1 hd2
  refine (congrArg (fun L => L v) this).trans ?_
  show (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) x.1) ((mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (Subtype.val : x3S AH → W) x) v) = _
  rw [TauCeti.Manifold.mfderiv_subtype_val]
  rfl


theorem x3_endInvOn_comp {k : ℕ} (fo : EndRough k) (R : Set W) (T T' : W →L[ℝ] W) (hT' : ∀ w ∈ R, T' w ∈ R)
    (h : EndInvOn fo T R) (h' : EndInvOn fo T' R) : EndInvOn fo (T.comp T') R := by
  intro w hw
  ext v
  have e1 := congrArg (fun F => F (fun j => T' (v j))) (h (T' w) (hT' w hw))
  have e2 := congrArg (fun F => F v) (h' w hw)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.fderiv] at e1 e2 ⊢
  exact e1.trans e2

theorem x3_endInv_id {k : ℕ} (fo : EndRough k) (R : Set W) : EndInvOn fo (ContinuousLinearMap.id ℝ W) R := by
  intro w _
  ext v
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

theorem x3Tau_succ (k : ℕ) (b : Bool) : x3Tau (k + 1, b) = (x3Tau (1, false)).comp (x3Tau (k, b)) := by
  refine ContinuousLinearMap.ext fun w => ?_
  refine Prod.ext rfl ?_
  simp only [x3Tau_apply, ContinuousLinearMap.comp_apply, tauL_apply]
  simp only [pow_succ', mul_smul, pow_one]
  cases b <;> simp

theorem x3_q8_all {k : ℕ} (fo : EndRough k) (P : Params) (hQ : Q8InvOn fo P) (i : ℕ × Bool) :
    EndInvOn fo (x3Tau i) (x3R P) := by
  have hpres : ∀ (T : W →L[ℝ] W), (∀ w, sqNorm (T w).2 = sqNorm w.2) → ∀ w ∈ x3R P, T w ∈ x3R P := by
    intro T hT w hw
    show P.gs * sqNorm (T w).2 < 3 * P.r1 / 2
    rw [hT]; exact hw
  have h1 : EndInvOn fo (x3Tau (1, false)) (x3R P) := by
    have e : (x3Tau (1, false) : W → W) = fun w => (w.1, Complex.I • w.2) := by
      funext w; simp [x3Tau_apply, tauL_apply]
    rw [e]; exact hQ.1
  have h2 : EndInvOn fo (x3Tau (0, true)) (x3R P) := by
    have e : (x3Tau (0, true) : W → W) = fun w => (w.1, Jq w.2) := by
      funext w; simp [x3Tau_apply, tauL_apply]
    rw [e]; exact hQ.2
  obtain ⟨m, b⟩ := i
  induction m with
  | zero =>
    cases b
    · have : x3Tau (0, false) = ContinuousLinearMap.id ℝ W := by
        refine ContinuousLinearMap.ext fun w => Prod.ext rfl ?_
        simp [x3Tau_apply, tauL_apply]
      rw [this]; exact x3_endInv_id fo _
    · exact h2
  | succ m ih =>
    rw [x3Tau_succ]
    exact x3_endInvOn_comp fo _ _ _ (hpres _ (fun w => by simp [x3Tau_apply, sqNorm_tauL])) h1 ih

theorem x3_alpha_inv_res (AH : AtiyahHitchinData) {k : ℕ} (A : EndRough k) (T : W → W)
    (hT : ∀ w, sqNorm (T w).2 = sqNorm w.2) (hs : ContDiff ℝ ∞ T) (h : EndInv A T) :
    TauCeti.mpullback 𝓘(ℝ, W) 𝓘(ℝ, W) (x3Res AH T hT) (x3Alpha AH A) = x3Alpha AH A := by
  funext x
  ext u
  rw [TauCeti.mpullback_apply]
  have : (fun l => (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (x3Res AH T hT) x (u l) : W)) = fun l => fderiv ℝ T x.1 (u l : W) :=
    funext fun l => mfderiv_x3Res AH T hT hs x (u l)
  show A (T x.1) (fun l => (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (x3Res AH T hT) x (u l) : W)) = A x.1 u
  rw [this]
  have h' := congrArg (fun L => L u) (h x.1)
  exact h'

theorem x3_G_inv (P : Params) (AH : AtiyahHitchinData) {k : ℕ} (ΓW : EndRough k)
    (G : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ k)
    (hGp : TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (x3F AH) G = x3Alpha AH (fun w => x3Cut P w • ΓW w))
    (hG0 : ∀ q : E3 × AH.Y, ¬ AH.R₁ < AH.r q.2 → G q = 0)
    (T : E3 × AH.Y → E3 × AH.Y) (hT : ContMDiff 𝓘₇ 𝓘₇ ∞ T) (Lt : W → W) (hLs : ContDiff ℝ ∞ Lt)
    (hnorm : ∀ w, sqNorm (Lt w).2 = sqNorm w.2)
    (hcomm : ∀ w : W, AH.R₁ < sqNorm w.2 → endCore AH (Lt w) = T (endCore AH w))
    (hr : ∀ q, AH.r (T q).2 = AH.r q.2) (hinv : EndInv (fun w : W => x3Cut P w • ΓW w) Lt) :
    TauCeti.mpullback 𝓘₇ 𝓘₇ T G = G := by
  have hf := x3F_localDiffeo AH
  have hfmd : MDifferentiable 𝓘(ℝ, W) 𝓘₇ (x3F AH) := hf.mdifferentiable (by simp)
  have hTmd : MDifferentiable 𝓘₇ 𝓘₇ T := hT.mdifferentiable (by simp)
  have hRmd : MDifferentiable 𝓘(ℝ, W) 𝓘(ℝ, W) (x3Res AH Lt hnorm) :=
    (contMDiff_x3Res AH Lt hnorm hLs).mdifferentiable (by simp)
  funext q
  by_cases hq : AH.R₁ < AH.r q.2
  · obtain ⟨z, hz, hzq⟩ := AH.endMap_surj q.2 hq
    let x : x3S AH := ⟨(q.1, z), hz⟩
    have hxq : x3F AH x = q := Prod.ext rfl hzq
    have key : TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (x3F AH) (TauCeti.mpullback 𝓘₇ 𝓘₇ T G) x =
        TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (x3F AH) G x := by
      have e1 : TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (T ∘ x3F AH) G =
          TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (x3F AH) (TauCeti.mpullback 𝓘₇ 𝓘₇ T G) :=
        TauCeti.mpullback_comp hfmd hTmd G
      have e2 : (T ∘ x3F AH) = (x3F AH ∘ x3Res AH Lt hnorm) := by
        funext y
        exact (hcomm y.1 (x3_mem_S.1 y.2)).symm
      have e3 : TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (x3F AH ∘ x3Res AH Lt hnorm) G =
          TauCeti.mpullback 𝓘(ℝ, W) 𝓘(ℝ, W) (x3Res AH Lt hnorm)
            (TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (x3F AH) G) :=
        TauCeti.mpullback_comp hRmd hfmd G
      rw [← e1, e2, e3, hGp, x3_alpha_inv_res AH _ Lt hnorm hLs hinv]
    have h := (TauCeti.mpullback_apply_eq_mpullback_apply_iff
      ((hf x).isInvertible_mfderiv (by simp)).surjective).1 key
    rw [hxq] at h
    exact h
  · have h1 : G q = 0 := hG0 q hq
    have h2 : G (T q) = 0 := hG0 (T q) (by rw [hr]; exact hq)
    rw [h1]
    ext u
    rw [TauCeti.mpullback_apply, h2]
    simp


/-- Pull-back by the inclusion of the core cover is the restriction. -/
theorem x3_valpull_apply (P : Params) (AH : AtiyahHitchinData) {k : ℕ}
    (G : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ k) (q : CoreCover P AH) :
    TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover P AH → E3 × AH.Y) G q = G q.1 := by
  ext u
  rw [TauCeti.mpullback_apply]
  have : (fun j => (mfderiv 𝓘₇ 𝓘₇ (Subtype.val : CoreCover P AH → E3 × AH.Y) q (u j) : E7)) = fun j => (u j : E7) :=
    funext fun j => TauCeti.Manifold.mfderiv_subtype_val_apply q (u j)
  show G q.1 (fun j => (mfderiv 𝓘₇ 𝓘₇ (Subtype.val : CoreCover P AH → E3 × AH.Y) q (u j) : E7)) = G q.1 u
  rw [this]

theorem x3_lift_of_core (g : coreGroup) :
    ∃ L : C2 →L[ℝ] C2, (∀ z, sqNorm (L z) = sqNorm z) ∧ (∀ z, L (Complex.I • z) = Complex.I • L z) ∧
      (∀ z, L (Jq z) = Jq (L z)) ∧
      (∀ z, xh (L z) = Matrix.mulVec ((rho g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) (xh z)) := by
  have hrho : ((rho g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal ![rhoMat g.1 0 0, rhoMat g.1 1 1, rhoMat g.1 2 2] := by
    show rhoMat g.1 = _
    ext a b; fin_cases a <;> fin_cases b <;> simp [rhoMat, Matrix.diagonal_apply]
  obtain ⟨L, h1, h2, h3, h4⟩ := x3_exists_lift (rhoMat g.1 0 0) (rhoMat g.1 1 1) (rhoMat g.1 2 2) (by
    rcases Pi_signs g.2.1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp [rhoMat, a, b, c])
  exact ⟨L, h1, h2, h3, fun z => by rw [hrho]; exact h4 z⟩


theorem x3_exists_descent' (I : ConstructionInput) (hfar : 16 * I.P.gs * I.AH.R₁ < Scales.rc I.P)
    (hr1 : I.P.r1 = 2 * Scales.rc I.P) (ΓW : EndRough 2)
    (hs : ContDiffOn ℝ ∞ ΓW {w : W | I.P.gs * sqNorm w.2 < 3 * I.P.r1 / 2})
    (h0 : ∀ w : W, I.P.gs * sqNorm w.2 ≤ Scales.rc I.P / 8 → ΓW w = 0) (hQ : Q8InvOn ΓW I.P)
    (hC : CoreLiftInvOn ΓW I.P) :
    ∃ Γ : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ 2,
      TauCeti.IsSmoothForm 𝓘₇ ∞ Γ ∧
      (∀ (g : coreGroup) (q : CoreCover I.P I.AH),
        atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (fun q' : CoreCover I.P I.AH ↦ g • q') Γ) q = atPoint Γ q) ∧
      PullsTo I.P I.AH Γ ΓW 0 ∧
      PullsTo I.P I.AH (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv Γ) q) (fun w ↦ extDeriv ΓW w) 0 := by
  classical
  have hinv := x3_q8_all ΓW I.P hQ
  obtain ⟨G, hGs, hG0, hGp⟩ := x3_descent_G I.P I.AH hfar ΓW hs h0 hinv
  have hf := x3F_localDiffeo I.AH
  have hval : ContMDiff 𝓘₇ 𝓘₇ ∞ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) := contMDiff_subtypeVal
  have hGb := (TauCeti.isSmoothBundleForm_def 1 G).mpr (hGs.of_le (by simp)).contMDiff
  -- the descended form
  refine ⟨TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) G, hGs.mpullback hval, ?_, ?_, ?_⟩
  · -- invariance
    intro g q
    set T : E3 × I.AH.Y → E3 × I.AH.Y := Prod.map (coreN g.1) (I.AH.rot (rho g)) with hT
    obtain ⟨L, hn, hI, hJ, hx⟩ := x3_lift_of_core g
    have hLs : ContDiff ℝ ∞ (fun w : W => (coreN g.1 w.1, L w.2)) :=
      ((coreN_contDiff g.2).comp contDiff_fst).prodMk (L.contDiff.comp contDiff_snd)
    have hTs : ContMDiff 𝓘₇ 𝓘₇ ∞ T := contMDiff_coreMap I.AH (coreN g.1) (coreN_contDiff g.2) _ (I.AH.rot_smooth _)
    have hGT := x3_G_inv I.P I.AH ΓW G hGp hG0 T hTs (fun w : W => (coreN g.1 w.1, L w.2)) hLs
      (fun w => hn w.2)
      (fun w hw => by
        show (coreN g.1 w.1, I.AH.endMap (L w.2)) = (coreN g.1 w.1, I.AH.rot (rho g) (I.AH.endMap w.2))
        rw [I.AH.endMap_rot L (rho g) hn hI hJ hx w.2 hw])
      (fun q => I.AH.r_rot _ _)
      (x3_cutForm_endInv I.P ΓW _ (fun w => hn w.2) (hC g L hn hI hJ hx))
    have hsm : MDifferentiable 𝓘₇ 𝓘₇ (fun q' : CoreCover I.P I.AH ↦ g • q') :=
      ((core_contMDiffConstSMul I.P I.AH).contMDiff_const_smul g).mdifferentiable (by simp)
    have hvm : MDifferentiable 𝓘₇ 𝓘₇ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) := hval.mdifferentiable (by simp)
    have hTm : MDifferentiable 𝓘₇ 𝓘₇ T := hTs.mdifferentiable (by simp)
    have e1 : TauCeti.mpullback 𝓘₇ 𝓘₇ ((Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) ∘ (fun q' : CoreCover I.P I.AH ↦ g • q')) G =
        TauCeti.mpullback 𝓘₇ 𝓘₇ (fun q' : CoreCover I.P I.AH ↦ g • q')
          (TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) G) :=
      TauCeti.mpullback_comp hsm hvm G
    have e2 : ((Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) ∘ (fun q' : CoreCover I.P I.AH ↦ g • q')) =
        T ∘ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) := rfl
    have e3 : TauCeti.mpullback 𝓘₇ 𝓘₇ (T ∘ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y)) G =
        TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) (TauCeti.mpullback 𝓘₇ 𝓘₇ T G) :=
      TauCeti.mpullback_comp hvm hTm G
    show TauCeti.mpullback 𝓘₇ 𝓘₇ (fun q' : CoreCover I.P I.AH ↦ g • q')
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) G) q =
      TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) G q
    rw [← e1, e2, e3, hGT]
  · -- PullsTo Γ
    intro w h hR _
    let x : x3S I.AH := ⟨w, hR⟩
    have hc1 : x3Cut I.P w = 1 := by
      apply x3Cut_one
      have h' : I.P.gs * I.AH.r (I.AH.endMap w.2) < I.P.r1 := h
      rw [I.AH.r_endMap _ hR] at h'
      exact h'.le
    have e := congrArg (fun F => F x) hGp
    show ((TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) G ⟨endCore I.AH w, h⟩ : Alt 2)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore I.AH) w) = ΓW w
    rw [x3_valpull_apply]
    ext v
    have ev := congrArg (fun F => F v) e
    have key := TauCeti.mpullback_apply (I := 𝓘(ℝ, W)) (I' := 𝓘₇) (x3F I.AH) G x
      (v : Fin 2 → TangentSpace 𝓘(ℝ, W) x)
    have key2 : (fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (x3F I.AH) x (v j)) =
        fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore I.AH) w (v j) := funext fun j => x3_mfderiv_F I.AH x (v j)
    rw [key2] at key
    have ev' : G (endCore I.AH w) (fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore I.AH) w (v j)) =
        (x3Cut I.P w • ΓW w) v := key.symm.trans ev
    rw [hc1, one_smul] at ev'
    exact ev'
  · intro w h hR _
    let x : x3S I.AH := ⟨w, hR⟩
    have hmv : TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) (TauCeti.mextDeriv G) =
        TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) G) :=
      TauCeti.mpullback_mextDeriv (hval.of_le (by simp)) hGb
    have hfm : TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (x3F I.AH) (TauCeti.mextDeriv G) =
        TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (x3F I.AH) G) :=
      TauCeti.mpullback_mextDeriv (hf.contMDiff.of_le (by simp)) hGb
    have hopen : IsOpen {w : W | I.P.gs * sqNorm w.2 < I.P.r1} :=
      isOpen_lt (continuous_const.mul (AHEndAux.sqNorm_cont.comp continuous_snd)) continuous_const
    have hlt : I.P.gs * sqNorm w.2 < I.P.r1 := by
      have h' : I.P.gs * I.AH.r (I.AH.endMap w.2) < I.P.r1 := h
      rw [I.AH.r_endMap _ hR] at h'
      exact h'
    have hev : (fun w' : W => x3Cut I.P w' • ΓW w') =ᶠ[nhds w] ΓW := by
      filter_upwards [hopen.mem_nhds hlt] with w' hw'
      rw [x3Cut_one I.P w' (le_of_lt hw'), one_smul]
    have hd : TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, W) 𝓘₇ (x3F I.AH) G) x = extDeriv ΓW w := by
      rw [hGp]
      have this : TauCeti.mextDeriv (x3Alpha I.AH (fun w' : W => x3Cut I.P w' • ΓW w')) x =
          extDeriv (fun w' : W => x3Cut I.P w' • ΓW w') (x : W) :=
        TauCeti.mextDeriv_opens_eq_extDeriv (E := W) (F := ℝ) (k := 2) (U := x3S I.AH)
          (ω₀ := fun w' : W => x3Cut I.P w' • ΓW w') (fun y => rfl) x
      rw [this]
      exact extDeriv_congr_nhds_X1 _ _ w hev
    show ((TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) G) ⟨endCore I.AH w, h⟩ :
      Alt 3)).compContinuousLinearMap (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore I.AH) w) = extDeriv ΓW w
    rw [← hmv, x3_valpull_apply]
    rw [← hd, ← hfm]
    ext v
    have key := TauCeti.mpullback_apply (I := 𝓘(ℝ, W)) (I' := 𝓘₇) (x3F I.AH) (TauCeti.mextDeriv G) x
      (v : Fin 3 → TangentSpace 𝓘(ℝ, W) x)
    have key2 : (fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (x3F I.AH) x (v j)) =
        fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore I.AH) w (v j) := funext fun j => x3_mfderiv_F I.AH x (v j)
    rw [key2] at key
    exact key.symm


theorem x3_exists_descent (I : ConstructionInput) (hfar : 16 * I.P.gs * I.AH.R₁ < Scales.rc I.P)
    (hr1 : I.P.r1 = 2 * Scales.rc I.P) (ΓW : EndRough 2)
    (hs : ContDiffOn ℝ ∞ ΓW {w : W | I.P.gs * sqNorm w.2 < 3 * I.P.r1 / 2})
    (h0 : ∀ w : W, I.P.gs * sqNorm w.2 ≤ Scales.rc I.P / 8 → ΓW w = 0) (hQ : Q8Inv ΓW) (hC : CoreLiftInv ΓW) :
    ∃ Γ : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ 2,
      TauCeti.IsSmoothForm 𝓘₇ ∞ Γ ∧
      (∀ (g : coreGroup) (q : CoreCover I.P I.AH),
        atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (fun q' : CoreCover I.P I.AH ↦ g • q') Γ) q = atPoint Γ q) ∧
      PullsTo I.P I.AH Γ ΓW 0 ∧
      PullsTo I.P I.AH (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv Γ) q) (fun w ↦ extDeriv ΓW w) 0 :=
  x3_exists_descent' I hfar hr1 ΓW hs h0 ⟨fun w _ => hQ.1 w, fun w _ => hQ.2 w⟩
    (fun g L h1 h2 h3 h4 w _ => hC g L h1 h2 h3 h4 w)

end Approx
end EinsteinSmallDiameter
