import EinsteinSmallDiameter.Approx.BulkTorsionDiff
import EinsteinSmallDiameter.Approx.BulkTorsionDiff2
import EinsteinSmallDiameter.Approx.BulkTorsionLeib
import EinsteinSmallDiameter.Approx.VerifyAuxK3

/-!
# The exterior derivative of `φ_add` in the standard frame

`bt_dphiAdd`: at a point `p` of the bulk cover where the potentials `h_F` are smooth,
`d φ_add = (θ,e)^*( F∧J₀ − e⁰∧2m̃ReΩ₀ + Σ_F dc_F∧V_F − 2m̃Σ_F c_F e²³⁴⁵ )` (`F` = frame components of the curvature).
Proof: `φ_add` is rewritten as a sum of rough forms (`phiRough`), `mextDeriv_add`, the Leibniz rules of
`BulkTorsionLeib`, `dθ̂` and `dê^i` of `BulkTorsionDiff`, `d(c_F∘π)` of `BulkTorsionDiff2`, and the standard-frame
identities of `BulkTorsionAlg2` (`bt_thetaPart`, `bt_nV`).
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

section Ident
variable (I : ConstructionInput)

/-- the four function multiples `c_F kE_F` of `φ_add` -/
noncomputable def fcE (c : BulkCover I.D → ℝ) (a b d : Fin 6) : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3 :=
  fun q => c q • kE I.D a b d q

/-- `φ_add` as a sum of rough forms (to apply `mextDeriv_add`). -/
noncomputable def phiRough : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3 :=
  (-(kTh I.D 0 5) + -(kTh I.D 1 3) + kTh I.D 2 4) +
    fcE I (fun q => cvec I.P (bulkProj I.D q) 0) 0 1 2 + fcE I (fun q => cvec I.P (bulkProj I.D q) 1) 0 3 4 +
    fcE I (fun q => cvec I.P (bulkProj I.D q) 2) 2 3 5 + fcE I (fun q => cvec I.P (bulkProj I.D q) 3) 1 4 5

theorem bt_kTh_ev (i j : Fin 6) (q : BulkCover I.D) :
    kTh I.D i j q = ContinuousAlternatingMap.wedge (atPoint (thetaCover I.D).val q)
      (ContinuousAlternatingMap.wedge (eC (I := I) i q) (eC (I := I) j q) : Alt 2) := by
  have h1 := bt_wedge_ev (thetaCover I.D).val (TauCeti.RoughForm.wedge (coframeCover I.D i) (coframeCover I.D j)) q
  have h2 := bt_wedge_ev (coframeCover I.D i) (coframeCover I.D j) q
  unfold kTh
  exact h1.trans (by rw [h2]; rfl)

theorem bt_kE_ev (a b d : Fin 6) (q : BulkCover I.D) : kE I.D a b d q = e3 (I := I) a b d q := by
  have h1 := bt_wedge_ev (coframeCover I.D a)
    (TauCeti.RoughForm.wedge (coframeCover I.D b) (coframeCover I.D d)) q
  have h2 := bt_wedge_ev (coframeCover I.D b) (coframeCover I.D d) q
  unfold kE e3 w12 w11 eC
  rw [← h2]
  exact h1

theorem bt_w12_neg_right (x : Alt 1) (z : Alt 2) : w12 x (-z) = - w12 x z := by
  have h := bt_w12_add_right x z (-z)
  rw [add_neg_cancel, w12, ContinuousAlternatingMap.wedge_zero_right] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem bt_phiAdd_rough : phiAdd I = phiRough I := by
  funext q
  have hk : ∀ i j : Fin 6, kTh I.D i j q = w12 (atPoint (thetaCover I.D).val q) (w11 (eC (I := I) i q) (eC (I := I) j q)) :=
    fun i j => bt_kTh_ev I i j q
  have hE : ∀ a b d : Fin 6, kE I.D a b d q = e3 (I := I) a b d q := fun a b d => by
    have h1 := bt_wedge_ev (coframeCover I.D a)
      (TauCeti.RoughForm.wedge (coframeCover I.D b) (coframeCover I.D d)) q
    have h2 := bt_wedge_ev (coframeCover I.D b) (coframeCover I.D d) q
    unfold kE e3 w12 w11 eC
    rw [← h2]
    exact h1
  unfold phiAdd phiRough fcE
  simp only [Pi.add_apply, Pi.neg_apply, hk, hE]
  have hJ : ∀ A B C : Alt 2, w12 (atPoint (thetaCover I.D).val q) (-A - B + C) =
      -w12 (atPoint (thetaCover I.D).val q) A + -w12 (atPoint (thetaCover I.D).val q) B +
        w12 (atPoint (thetaCover I.D).val q) C := by
    intro A B C
    rw [sub_eq_add_neg, bt_w12_add_right, bt_w12_add_right, bt_w12_neg_right, bt_w12_neg_right]
  rw [hJ]
  rfl


/-- differentiability of the chart expression of a form at a point -/
def DifAt {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ} (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k)
    (x : M) : Prop :=
  DifferentiableWithinAt ℝ (TauCeti.RoughForm.inChartAt φ x)
    (Set.range (𝓘(ℝ, E7) : ModelWithCorners ℝ E7 E7)) (extChartAt 𝓘(ℝ, E7) x x)

theorem bt_difAt_smooth {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M] {k : ℕ}
    {φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k} (h : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ) (x : M) : DifAt φ x :=
  TauCeti.RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt φ (bt_mdiff_of_smooth h x)

theorem bt_difAt_add {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ}
    {φ η : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k} {x : M} (h1 : DifAt φ x) (h2 : DifAt η x) : DifAt (φ + η) x := by
  unfold DifAt at *
  rw [TauCeti.RoughForm.inChartAt_add]
  exact h1.add h2

theorem bt_difAt_neg {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ}
    {φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k} {x : M} (h1 : DifAt φ x) : DifAt (-φ) x := by
  unfold DifAt at *
  rw [TauCeti.RoughForm.inChartAt_neg]
  exact h1.neg

theorem bt_difAt_fsmul {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M] {k : ℕ}
    (f : M → ℝ) (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k) (x : M)
    (hf : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) f x) (hφ : DifAt φ x) :
    DifAt (fun y => f y • φ y : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k) x :=
  bt_dif_fsmul f φ x hf hφ

theorem bt_dphiRough (p : BulkCover I.D)
    (hmd : ∀ F : Fin 4, MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => cvec I.P (bulkProj I.D q) F) p) :
    (atPoint (TauCeti.mextDeriv (phiRough I)) p : Alt 4) =
      (-(atPoint (TauCeti.mextDeriv (kTh I.D 0 5)) p : Alt 4) + -(atPoint (TauCeti.mextDeriv (kTh I.D 1 3)) p : Alt 4) +
        (atPoint (TauCeti.mextDeriv (kTh I.D 2 4)) p : Alt 4)) +
      (atPoint (TauCeti.mextDeriv (fcE I (fun q => cvec I.P (bulkProj I.D q) 0) 0 1 2)) p : Alt 4) +
      (atPoint (TauCeti.mextDeriv (fcE I (fun q => cvec I.P (bulkProj I.D q) 1) 0 3 4)) p : Alt 4) +
      (atPoint (TauCeti.mextDeriv (fcE I (fun q => cvec I.P (bulkProj I.D q) 2) 2 3 5)) p : Alt 4) +
      (atPoint (TauCeti.mextDeriv (fcE I (fun q => cvec I.P (bulkProj I.D q) 3) 1 4 5)) p : Alt 4) := by
  have dk : ∀ i j, DifAt (kTh I.D i j) p := fun i j => bt_difAt_smooth (kTh_smooth I.D i j) p
  have dA : DifAt ((-(kTh I.D 0 5) + -(kTh I.D 1 3)) + kTh I.D 2 4) p :=
    bt_difAt_add (bt_difAt_add (bt_difAt_neg (dk 0 5)) (bt_difAt_neg (dk 1 3))) (dk 2 4)
  have df : ∀ (F : Fin 4) (a b d : Fin 6), DifAt (fcE I (fun q => cvec I.P (bulkProj I.D q) F) a b d) p :=
    fun F a b d => bt_difAt_fsmul _ _ p (hmd F) (bt_difAt_smooth (kE_smooth I.D a b d) p)
  have dX1 := bt_difAt_add dA (df 0 0 1 2)
  have dX2 := bt_difAt_add dX1 (df 1 0 3 4)
  have dX3 := bt_difAt_add dX2 (df 2 2 3 5)
  unfold phiRough
  show TauCeti.mextDeriv _ p = _
  rw [TauCeti.mextDeriv_add dX3 (df 3 1 4 5), TauCeti.mextDeriv_add dX2 (df 2 2 3 5),
    TauCeti.mextDeriv_add dX1 (df 1 0 3 4), TauCeti.mextDeriv_add dA (df 0 0 1 2),
    TauCeti.mextDeriv_add (bt_difAt_add (bt_difAt_neg (dk 0 5)) (bt_difAt_neg (dk 1 3))) (dk 2 4),
    TauCeti.mextDeriv_add (bt_difAt_neg (dk 0 5)) (bt_difAt_neg (dk 1 3))]
  have hn : ∀ (φ : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3), TauCeti.mextDeriv (-φ) p = -TauCeti.mextDeriv φ p :=
    fun φ => congrFun (TauCeti.mextDeriv_neg φ) p
  rw [hn, hn]
  rfl

theorem bt_pull_D3s (B : E7 →L[ℝ] E7) (X Y Z : Alt 2) (u v w : Alt 1) :
    pullAlt B (D3s X Y Z u v w) = D3s (pullAlt B X) (pullAlt B Y) (pullAlt B Z) (pullAlt B u) (pullAlt B v) (pullAlt B w) := by
  simp only [D3s, D2s, w22, w13, w11, w21, w12, bt_pullAlt_sub, bt_pullAlt_wedge]

theorem bt_d_kTh (p : BulkCover I.D) (i j : Fin 6) :
    (atPoint (TauCeti.mextDeriv (kTh I.D i j)) p : Alt 4) =
      pullAlt (cofr I p) (D3s (frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p)))
        (dstd (Scales.mt I.P) i) (dstd (Scales.mt I.P) j) (e1s 0) (e1s i.succ) (e1s j.succ)) := by
  have h := bt_leib3 (thetaCover I.D).val (coframeCover I.D i) (coframeCover I.D j)
    (thetaCover I.D).isSmoothForm (kcoframe_smooth I.D i) (kcoframe_smooth I.D j) p
  have h0 : (kTh I.D i j) = TauCeti.RoughForm.wedge (thetaCover I.D).val
      (TauCeti.RoughForm.wedge (coframeCover I.D i) (coframeCover I.D j)) := rfl
  rw [h0, h, bt_pull_D3s]
  have e1 : (atPoint (TauCeti.mextDeriv (thetaCover I.D).val) p : Alt 2) =
      pullAlt (cofr I p) (frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p))) := bt_dtheta I p
  have e2 : ∀ k : Fin 6, (atPoint (TauCeti.mextDeriv (coframeCover I.D k)) p : Alt 2) =
      pullAlt (cofr I p) (dstd (Scales.mt I.P) k) := fun k => bt_d_eC I p k
  have e3 : (atPoint (thetaCover I.D).val p : Alt 1) = pullAlt (cofr I p) (e1s 0) := (pullAlt_cofr_e1s I p 0).symm
  have e4 : ∀ k : Fin 6, (atPoint (coframeCover I.D k) p : Alt 1) = pullAlt (cofr I p) (e1s k.succ) :=
    fun k => (pullAlt_cofr_e1s I p k.succ).symm
  rw [e1, e2, e2, e3, e4, e4]

theorem bt_pullAlt_cofr_e3' (p : BulkCover I.D) (a b c : Fin 7) :
    pullAlt (cofr I p) (e3s a b c) = ContinuousAlternatingMap.wedge (covAlt I p a)
      (ContinuousAlternatingMap.wedge (covAlt I p b) (covAlt I p c) : Alt 2) := by
  ext v
  rw [pullAlt_apply, bt_e3s_ev, wedge12_apply]
  have h : ∀ w1 w2 : E7, (ContinuousAlternatingMap.wedge (covAlt I p b) (covAlt I p c) : Alt 2) ![w1, w2] =
      covAlt I p b ![w1] * covAlt I p c ![w2] - covAlt I p b ![w2] * covAlt I p c ![w1] := fun w1 w2 =>
    ContinuousAlternatingMap.wedge_apply_one_one _ _ _ _
  rw [h, h, h]
  simp only [coord_cofr]
  have hv : ∀ i : Fin 3, ((v i) : E7) = v i := fun i => rfl
  have e0 : ∀ (u : Alt 1) (i : Fin 3), u ![v i] = u ![v i] := fun _ _ => rfl
  ring

theorem bt_wedge01_pull (B : E7 →L[ℝ] E7) (X : Alt 1) (Y : Alt 3) :
    (ContinuousAlternatingMap.wedge (k := 0 + 1) (l := 3) (pullAlt B X) (pullAlt B Y) : Alt (0 + 1 + 3)) =
      pullAlt B (w13 X Y) := by
  unfold w13
  exact (ContinuousAlternatingMap.wedge_compContinuousLinearMap B X Y).symm

theorem bt_atPoint_kE (p : BulkCover I.D) (a b d : Fin 6) :
    (atPoint (kE I.D a b d) p : Alt 3) = pullAlt (cofr I p) (e3s a.succ b.succ d.succ) := by
  rw [bt_pullAlt_cofr_e3']
  exact bt_kE_ev I a b d p

theorem bt_d_fcE (p : BulkCover I.D) (F : Fin 4) (a b d : Fin 6)
    (hmd : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => cvec I.P (bulkProj I.D q) F) p)
    (hsm : ∀ F', ContDiffAt ℝ ∞ (hFi I.P F' ∘ toE6.symm) (toE6 (bulkProj I.D p))) :
    (atPoint (TauCeti.mextDeriv (fcE I (fun q => cvec I.P (bulkProj I.D q) F) a b d)) p : Alt 4) =
      pullAlt (cofr I p)
        (w13 (∑ F' ∈ Finset.univ.erase F, dhS (fun k => dH (hFi I.P F') (bulkProj I.D p)
            (frameVec I.P (bulkProj I.D p) k))) (e3s a.succ b.succ d.succ) +
          cvec I.P (bulkProj I.D p) F • D3s (dstd (Scales.mt I.P) a) (dstd (Scales.mt I.P) b)
            (dstd (Scales.mt I.P) d) (e1s a.succ) (e1s b.succ) (e1s d.succ)) := by
  have h := bt_leibF (fun q : BulkCover I.D => cvec I.P (bulkProj I.D q) F) (kE I.D a b d) p hmd
    (kE_smooth I.D a b d)
  have hd := bt_d_cF I p F hsm
  have hk := bt_atPoint_kE I p a b d
  have hdk : (atPoint (TauCeti.mextDeriv (kE I.D a b d)) p : Alt 4) =
      pullAlt (cofr I p) (D3s (dstd (Scales.mt I.P) a) (dstd (Scales.mt I.P) b) (dstd (Scales.mt I.P) d)
        (e1s a.succ) (e1s b.succ) (e1s d.succ)) := by
    have h3 := bt_leib3 (coframeCover I.D a) (coframeCover I.D b) (coframeCover I.D d) (kcoframe_smooth I.D a)
      (kcoframe_smooth I.D b) (kcoframe_smooth I.D d) p
    have h0 : kE I.D a b d = TauCeti.RoughForm.wedge (coframeCover I.D a)
        (TauCeti.RoughForm.wedge (coframeCover I.D b) (coframeCover I.D d)) := rfl
    have e2 : ∀ k : Fin 6, (atPoint (TauCeti.mextDeriv (coframeCover I.D k)) p : Alt 2) =
        pullAlt (cofr I p) (dstd (Scales.mt I.P) k) := fun k => bt_d_eC I p k
    have e4 : ∀ k : Fin 6, (atPoint (coframeCover I.D k) p : Alt 1) = pullAlt (cofr I p) (e1s k.succ) :=
      fun k => (pullAlt_cofr_e1s I p k.succ).symm
    rw [h0, h3, bt_pull_D3s, e2, e2, e2, e4, e4, e4]
  have hfun : fcE I (fun q => cvec I.P (bulkProj I.D q) F) a b d =
      (fun y => (fun q : BulkCover I.D => cvec I.P (bulkProj I.D q) F) y • kE I.D a b d y :
        TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3) := rfl
  rw [hfun, h, hd, hk, hdk, bt_pullAlt_add, bt_pullAlt_smul]
  rw [bt_wedge01_pull]

theorem bt_mdiff_cvec (p : BulkCover I.D) (F : Fin 4)
    (hsm : ∀ F', ContDiffAt ℝ ∞ (hFi I.P F' ∘ toE6.symm) (toE6 (bulkProj I.D p))) :
    MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => cvec I.P (bulkProj I.D q) F) p := by
  have hcflat : ContDiffAt ℝ ∞ ((fun y => cvec I.P y F) ∘ toE6.symm) (toE6 (bulkProj I.D p)) := by
    have : ((fun y => cvec I.P y F) ∘ toE6.symm) =
        fun z => 1 + ∑ F' ∈ Finset.univ.erase F, (hFi I.P F' ∘ toE6.symm) z := by
      funext z; simp [bt_cvec_eq]
    rw [this]
    exact contDiffAt_const.add (ContDiffAt.sum fun F' _ => hsm F')
  obtain ⟨hmd, -⟩ := bt_mdiff_flat _ _ hcflat
  have hπ : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D) p :=
    (bt_bulkProj_smooth I.D).mdifferentiableAt (by simp)
  exact hmd.comp p hπ

theorem bt_key_assembly (m : ℝ) (Fa : Alt 2) (u : Fin 4 → Fin 6 → ℝ) (cc : Fin 4 → ℝ) :
    ((-D3s Fa (dstd m 0) (dstd m 5) (e1s 0) (e1s (0 : Fin 6).succ) (e1s (5 : Fin 6).succ) +
        -D3s Fa (dstd m 1) (dstd m 3) (e1s 0) (e1s (1 : Fin 6).succ) (e1s (3 : Fin 6).succ) +
        D3s Fa (dstd m 2) (dstd m 4) (e1s 0) (e1s (2 : Fin 6).succ) (e1s (4 : Fin 6).succ)) +
      (w13 (∑ F' ∈ Finset.univ.erase (0 : Fin 4), dhS (u F')) (e3s (0 : Fin 6).succ (1 : Fin 6).succ (2 : Fin 6).succ) +
        cc 0 • D3s (dstd m 0) (dstd m 1) (dstd m 2) (e1s (0 : Fin 6).succ) (e1s (1 : Fin 6).succ) (e1s (2 : Fin 6).succ)) +
      (w13 (∑ F' ∈ Finset.univ.erase (1 : Fin 4), dhS (u F')) (e3s (0 : Fin 6).succ (3 : Fin 6).succ (4 : Fin 6).succ) +
        cc 1 • D3s (dstd m 0) (dstd m 3) (dstd m 4) (e1s (0 : Fin 6).succ) (e1s (3 : Fin 6).succ) (e1s (4 : Fin 6).succ)) +
      (w13 (∑ F' ∈ Finset.univ.erase (2 : Fin 4), dhS (u F')) (e3s (2 : Fin 6).succ (3 : Fin 6).succ (5 : Fin 6).succ) +
        cc 2 • D3s (dstd m 2) (dstd m 3) (dstd m 5) (e1s (2 : Fin 6).succ) (e1s (3 : Fin 6).succ) (e1s (5 : Fin 6).succ)) +
      (w13 (∑ F' ∈ Finset.univ.erase (3 : Fin 4), dhS (u F')) (e3s (1 : Fin 6).succ (4 : Fin 6).succ (5 : Fin 6).succ) +
        cc 3 • D3s (dstd m 1) (dstd m 4) (dstd m 5) (e1s (1 : Fin 6).succ) (e1s (4 : Fin 6).succ) (e1s (5 : Fin 6).succ))) =
    w22 Fa J0s - w13 (e1s 0) ((2 * m) • ReOs) + ∑ F : Fin 4, w13 (∑ F' ∈ Finset.univ.erase F, dhS (u F')) (Vs F) +
      ∑ F : Fin 4, (cc F * (-(2 * m))) • e4s 2 3 4 5 := by
  have hV0 : e3s (0 : Fin 6).succ (1 : Fin 6).succ (2 : Fin 6).succ = Vs 0 := rfl
  have hV1 : e3s (0 : Fin 6).succ (3 : Fin 6).succ (4 : Fin 6).succ = Vs 1 := rfl
  have hV2 : e3s (2 : Fin 6).succ (3 : Fin 6).succ (5 : Fin 6).succ = Vs 2 := rfl
  have hV3 : e3s (1 : Fin 6).succ (4 : Fin 6).succ (5 : Fin 6).succ = Vs 3 := rfl
  have n0 := bt_nV m 0 1 2 (Or.inl rfl)
  have n1 := bt_nV m 0 3 4 (Or.inr (Or.inl rfl))
  have n2 := bt_nV m 2 3 5 (Or.inr (Or.inr (Or.inl rfl)))
  have n3 := bt_nV m 1 4 5 (Or.inr (Or.inr (Or.inr rfl)))
  have hth := bt_thetaPart m Fa
  rw [hV0, hV1, hV2, hV3, n0, n1, n2, n3, ← sub_eq_add_neg, hth]
  simp only [Fin.sum_univ_four, mul_smul]
  module

/-- **The exterior derivative of `φ_add` at a point of the bulk cover**, as the pull-back of the standard-frame form
`w22 (F) J₀ − w13 e⁰ (2m̃ReΩ₀) + Σ_F (dc_F)∧V_F − 2m̃ Σ_F c_F e²³⁴⁵` (`F` = frame components of the bundle curvature). -/
theorem bt_dphiAdd (p : BulkCover I.D)
    (hsm : ∀ F', ContDiffAt ℝ ∞ (hFi I.P F' ∘ toE6.symm) (toE6 (bulkProj I.D p))) :
    (atPoint (TauCeti.mextDeriv (phiAdd I)) p : Alt 4) = pullAlt (cofr I p)
      (w22 (frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p))) J0s -
        w13 (e1s 0) ((2 * Scales.mt I.P) • ReOs) +
        ∑ F : Fin 4, w13 (∑ F' ∈ Finset.univ.erase F, dhS (fun k => dH (hFi I.P F') (bulkProj I.D p)
            (frameVec I.P (bulkProj I.D p) k))) (Vs F) +
        ∑ F : Fin 4, (cvec I.P (bulkProj I.D p) F * (-(2 * Scales.mt I.P))) • e4s 2 3 4 5) := by
  rw [bt_phiAdd_rough]
  show (TauCeti.mextDeriv (phiRough I) p : Alt 4) = _
  have hmd := fun F => bt_mdiff_cvec I p F hsm
  have h1 := bt_dphiRough I p hmd
  rw [show (TauCeti.mextDeriv (phiRough I) p : Alt 4) = (atPoint (TauCeti.mextDeriv (phiRough I)) p : Alt 4) from rfl, h1,
    bt_d_kTh I p 0 5, bt_d_kTh I p 1 3, bt_d_kTh I p 2 4,
    bt_d_fcE I p 0 0 1 2 (hmd 0) hsm, bt_d_fcE I p 1 0 3 4 (hmd 1) hsm,
    bt_d_fcE I p 2 2 3 5 (hmd 2) hsm, bt_d_fcE I p 3 1 4 5 (hmd 3) hsm]
  have hkey := bt_key_assembly (Scales.mt I.P) (frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p)))
    (fun F a => dH (hFi I.P F) (bulkProj I.D p) (frameVec I.P (bulkProj I.D p) a))
    (fun F => cvec I.P (bulkProj I.D p) F)
  beta_reduce at hkey
  rw [← hkey]
  simp only [bt_pullAlt_add, bt_pullAlt_neg, bt_pullAlt_smul]
  rfl

/-- **The standard-frame identity of the bulk torsion proposition at a point** (from `bt_std_algebra`): `dφ_add − τ₀Θ` is `tStd` in the standard frame. -/
theorem bt_std_final (I : ConstructionInput) (p : BulkCover I.D) :
    (w22 (frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p))) J0s -
        w13 (e1s 0) ((2 * Scales.mt I.P) • ReOs) +
        ∑ F : Fin 4, w13 (∑ F' ∈ Finset.univ.erase F, dhS (fun k => dH (hFi I.P F') (bulkProj I.D p)
            (frameVec I.P (bulkProj I.D p) k))) (Vs F) +
        ∑ F : Fin 4, (cvec I.P (bulkProj I.D p) F * (-(2 * Scales.mt I.P))) • e4s 2 3 4 5) -
      (-(2 * Scales.mt I.P)) • Theta (stdForm (cvec I.P (bulkProj I.D p))) = tStd I (bulkProj I.D p) := by
  have hstd := bt_std_algebra (Scales.mt I.P) (betaStd I (bulkProj I.D p))
    (fun F a => dH (hFi I.P F) (bulkProj I.D p) (frameVec I.P (bulkProj I.D p) a))
    (fun F => cvec I.P (bulkProj I.D p) F) (Theta (stdForm (cvec I.P (bulkProj I.D p))))
  rw [bt_frameExp_Fval]
  refine hstd.trans ?_
  unfold tStd aStd
  rfl


end Ident
end BulkTorsion
end Approx
end EinsteinSmallDiameter
