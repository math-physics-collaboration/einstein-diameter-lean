import EinsteinSmallDiameter.Construction.Prequantum
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Fibre coordinates of prequantum circle bundles (helper for `NearPlaneAux1`)

* `div_local` (division lemma): two smooth maps `a b : M → P` into the total space of a prequantum datum with
  `gs ≠ 0` and the same projection differ locally by a smooth fibre coordinate: `b = rot_τ a` with `τ` smooth
  (scalar implicit function theorem, `ContDiffAt.implicitFunction`, and compactness of a period for the continuity
  of a selector of the fibre coordinate).
* `dtau_zero`: if moreover `θ(b_* v) = θ(a_* v)` then `dτ = 0`.
-/

open scoped ContDiff Manifold Topology
open EinsteinSmallDiameter.Construction

namespace EinsteinSmallDiameter.Construction.NearPlaneAux1bDiv

section DivSec


variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {F : TauCeti.SmoothForm IB B ℝ 2} {gs : ℝ} {EP HP : Type} [NormedAddCommGroup EP]
    [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {M EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- the generator of the circle action at `q` is nonzero when `gs ≠ 0`. -/
theorem gen_ne_zero (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) (hgs : gs ≠ 0) (q : D.P) :
    mfderiv 𝓘(ℝ, ℝ) IP (fun t => D.rot t q) 0 (1 : ℝ) ≠ 0 := by
  intro h
  have := D.θ_generator q
  rw [h] at this
  have h0 : (D.θ.val q) ![(0 : TangentSpace IP (D.rot 0 q))] = 0 := by
    exact (D.θ.val q).map_coord_zero (0 : Fin 1) rfl
  exact hgs (this.symm.trans h0)


theorem div_contMDiffAt [CompleteSpace EM] [IM.Boundaryless]
    (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) (hgs : gs ≠ 0)
    {a b : M → D.P} {m₁ : M} {τ : M → ℝ}
    (ha : ContMDiffAt IM IP ∞ a m₁) (hb : ContMDiffAt IM IP ∞ b m₁)
    (hτ : ContinuousAt τ m₁) (hev : ∀ᶠ m in 𝓝 m₁, b m = D.rot (τ m) (a m)) :
    ContMDiffAt IM 𝓘(ℝ, ℝ) ∞ τ m₁ := by
  have hb1 : b m₁ = D.rot (τ m₁) (a m₁) := hev.self_of_nhds
  set q₁ := a m₁ with hq₁
  set t₁ := τ m₁ with ht₁
  set φ := extChartAt IP q₁ with hφ
  set ψ := extChartAt IM m₁ with hψ
  have hX := gen_ne_zero D hgs q₁
  have hinv := isInvertible_mfderiv_extChartAt (I := IP) (x := q₁) (y := q₁) (mem_extChartAt_source q₁)
  obtain ⟨e, he⟩ := hinv
  have hw : mfderiv IP 𝓘(ℝ, EP) φ q₁ (mfderiv 𝓘(ℝ, ℝ) IP (fun t => D.rot t q₁) 0 (1 : ℝ)) ≠ 0 := by
    intro h
    rw [← he] at h
    exact hX (e.injective (h.trans (map_zero e).symm))
  set w : EP := mfderiv IP 𝓘(ℝ, EP) φ q₁ (mfderiv 𝓘(ℝ, ℝ) IP (fun t => D.rot t q₁) 0 (1 : ℝ)) with hwdef
  have hw' : w ≠ 0 := hw
  obtain ⟨l, -, hl⟩ := exists_dual_vector ℝ w (by rwa [Ne, norm_eq_zero])
  let f : EM × ℝ → ℝ := fun v => l (φ (D.rot (-v.2) (b (ψ.symm v.1))) - φ (a (ψ.symm v.1)))
  have hψl : ψ.symm (ψ m₁) = m₁ := ψ.left_inv (mem_extChartAt_source m₁)
  have hrb : D.rot (-t₁) (b m₁) = q₁ := by
    rw [hb1, ← D.rot_add, neg_add_cancel, D.rot_zero]
  have hf0 : f (ψ m₁, t₁) = 0 := by
    show l (φ (D.rot (-t₁) (b (ψ.symm (ψ m₁)))) - φ (a (ψ.symm (ψ m₁)))) = 0
    rw [hψl, hrb, sub_self, map_zero]
  have hs : ContMDiffAt 𝓘(ℝ, EM) IM ∞ ψ.symm (ψ m₁) :=
    (contMDiffOn_extChartAt_symm m₁).contMDiffAt (extChartAt_target_mem_nhds m₁)
  have hfst : ContMDiffAt 𝓘(ℝ, EM × ℝ) 𝓘(ℝ, EM) ∞ (fun v : EM × ℝ => v.1) (ψ m₁, t₁) :=
    contDiff_fst.contMDiff.contMDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, EM × ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : EM × ℝ => -v.2) (ψ m₁, t₁) :=
    (contDiff_snd.neg).contMDiff.contMDiffAt
  have hsv : ContMDiffAt 𝓘(ℝ, EM × ℝ) IM ∞ (fun v : EM × ℝ => ψ.symm v.1) (ψ m₁, t₁) :=
    hs.comp (ψ m₁, t₁) hfst
  have hav : ContMDiffAt 𝓘(ℝ, EM × ℝ) IP ∞ (fun v : EM × ℝ => a (ψ.symm v.1)) (ψ m₁, t₁) :=
    ContMDiffAt.comp_of_eq (g := a) ha hsv hψl
  have hbv : ContMDiffAt 𝓘(ℝ, EM × ℝ) IP ∞ (fun v : EM × ℝ => b (ψ.symm v.1)) (ψ m₁, t₁) :=
    ContMDiffAt.comp_of_eq (g := b) hb hsv hψl
  have hrv : ContMDiffAt 𝓘(ℝ, EM × ℝ) IP ∞
      (fun v : EM × ℝ => D.rot (-v.2) (b (ψ.symm v.1))) (ψ m₁, t₁) :=
    D.rot_smooth_joint.contMDiffAt.comp (ψ m₁, t₁) (hsnd.prodMk hbv)
  have hφ1 : ContMDiffAt IP 𝓘(ℝ, EP) ∞ φ q₁ := contMDiffAt_extChartAt
  have hG1 : ContMDiffAt 𝓘(ℝ, EM × ℝ) 𝓘(ℝ, EP) ∞
      (fun v : EM × ℝ => φ (D.rot (-v.2) (b (ψ.symm v.1)))) (ψ m₁, t₁) :=
    ContMDiffAt.comp_of_eq (g := φ) hφ1 hrv (by simp only [hψl]; exact hrb)
  have hG2 : ContMDiffAt 𝓘(ℝ, EM × ℝ) 𝓘(ℝ, EP) ∞
      (fun v : EM × ℝ => φ (a (ψ.symm v.1))) (ψ m₁, t₁) :=
    ContMDiffAt.comp_of_eq (g := φ) hφ1 hav (by simp only [hψl]; rfl)
  have hf : ContDiffAt ℝ ∞ f (ψ m₁, t₁) :=
    l.contDiff.contDiffAt.comp (ψ m₁, t₁) (hG1.contDiffAt.sub hG2.contDiffAt)
  have hif : (fderiv ℝ f (ψ m₁, t₁) ∘L .inr ℝ EM ℝ).IsInvertible := by
    have hκ : ContMDiff 𝓘(ℝ, ℝ) IP ∞ (fun s : ℝ => D.rot s q₁) := fun s =>
      D.rot_smooth_joint.contMDiffAt.comp s (contMDiffAt_id.prodMk contMDiffAt_const)
    have hh : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EP) ∞ (fun s : ℝ => φ (D.rot s q₁)) 0 :=
      ContMDiffAt.comp_of_eq (g := φ) hφ1 (hκ 0) (D.rot_zero q₁)
    have hhd : HasFDerivAt (fun s : ℝ => φ (D.rot s q₁))
        (fderiv ℝ (fun s : ℝ => φ (D.rot s q₁)) 0) 0 :=
      (hh.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hmd : fderiv ℝ (fun s : ℝ => φ (D.rot s q₁)) 0 1 = w := by
      have h1 := mfderiv_comp_of_eq (I := 𝓘(ℝ, ℝ)) (I' := IP) (I'' := 𝓘(ℝ, EP)) (x := (0 : ℝ))
        (g := φ) (f := fun s : ℝ => D.rot s q₁) (y := q₁)
        (hφ1.mdifferentiableAt (by simp)) ((hκ 0).mdifferentiableAt (by simp)) (D.rot_zero q₁)
      have h2 := congrArg (fun L => L (1 : ℝ)) h1
      have h3 := congrArg (fun L => L (1 : ℝ))
        (mfderiv_eq_fderiv (𝕜 := ℝ) (f := fun s : ℝ => φ (D.rot s q₁)) (x := (0 : ℝ)))
      have h5 : ∀ y : D.P, y = q₁ → ∀ v : EP,
          mfderiv IP 𝓘(ℝ, EP) φ y v = mfderiv IP 𝓘(ℝ, EP) φ q₁ v := by
        rintro y rfl v; rfl
      exact h3.symm.trans (h2.trans (h5 _ (D.rot_zero q₁) _))
    have hhd1 : HasDerivAt (fun s : ℝ => φ (D.rot s q₁)) w 0 := by
      have := hhd.hasDerivAt
      rwa [hmd] at this
    have hk : HasDerivAt (fun τ' : ℝ => t₁ - τ') (-1) t₁ := (hasDerivAt_id t₁).const_sub t₁
    have hk0 : t₁ - t₁ = 0 := sub_self t₁
    have hcomp : HasDerivAt (fun τ' : ℝ => φ (D.rot (t₁ - τ') q₁)) ((-1 : ℝ) • w) t₁ :=
      HasDerivAt.scomp_of_eq (g₁ := fun s : ℝ => φ (D.rot s q₁)) t₁ hhd1 hk hk0.symm
    have hg : HasDerivAt (fun τ' : ℝ => f (ψ m₁, τ')) (-(l w)) t₁ := by
      have h3 : HasDerivAt (fun τ' : ℝ => l (φ (D.rot (t₁ - τ') q₁)) - l (φ q₁)) (l ((-1 : ℝ) • w)) t₁ :=
        (l.hasFDerivAt.comp_hasDerivAt t₁ hcomp).sub_const _
      have h4 : (fun τ' : ℝ => f (ψ m₁, τ')) = fun τ' : ℝ => l (φ (D.rot (t₁ - τ') q₁)) - l (φ q₁) := by
        funext τ'
        show l (φ (D.rot (-τ') (b (ψ.symm (ψ m₁)))) - φ (a (ψ.symm (ψ m₁)))) = _
        rw [hψl, hb1, ← D.rot_add, ← map_sub, neg_add_eq_sub]
      rw [h4]
      simpa using h3
    have hfd : HasFDerivAt (fun τ' : ℝ => f (ψ m₁, τ')) (fderiv ℝ f (ψ m₁, t₁) ∘L .inr ℝ EM ℝ) t₁ :=
      HasFDerivAt.comp t₁ ((hf.differentiableAt (by simp)).hasFDerivAt)
        (hasFDerivAt_prodMk_right (ψ m₁) t₁)
    have hL1 : (fderiv ℝ f (ψ m₁, t₁) ∘L .inr ℝ EM ℝ) 1 = -(l w) := hfd.hasDerivAt.unique hg
    have hlw : l w ≠ 0 := by rw [hl]; exact norm_ne_zero_iff.mpr hw'
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := (-(l w))⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · apply ContinuousLinearMap.ext_ring
      simp [hL1, hlw]
    · apply ContinuousLinearMap.ext_ring
      simp [hL1, hlw]
  have hpn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hτt : ContDiffAt ℝ ∞ (hf.implicitFunction hpn hif) (ψ m₁) :=
    hf.contDiffAt_implicitFunction hpn hif
  have hiff := hf.eventually_apply_eq_iff_implicitFunction hpn hif
  have hψc : ContMDiffAt IM 𝓘(ℝ, EM) ∞ ψ m₁ := contMDiffAt_extChartAt
  have hcont : Filter.Tendsto (fun m => (ψ m, τ m)) (𝓝 m₁) (𝓝 (ψ m₁, t₁)) :=
    hψc.continuousAt.prodMk_nhds hτ
  have h1 := hcont.eventually hiff
  have hsrc : ∀ᶠ m in 𝓝 m₁, m ∈ ψ.source := extChartAt_source_mem_nhds m₁
  have h2 : ∀ᶠ m in 𝓝 m₁, hf.implicitFunction hpn hif (ψ m) = τ m := by
    filter_upwards [h1, hev, hsrc] with m hm hm2 hm3
    refine hm.mp ?_
    have hl : ψ.symm (ψ m) = m := ψ.left_inv hm3
    show f (ψ m, τ m) = f (ψ m₁, t₁)
    rw [hf0]
    show l (φ (D.rot (-τ m) (b (ψ.symm (ψ m)))) - φ (a (ψ.symm (ψ m)))) = 0
    rw [hl, hm2, ← D.rot_add, neg_add_cancel, D.rot_zero, sub_self, map_zero]
  exact (hτt.comp_contMDiffAt hψc).congr_of_eventuallyEq (h2.mono fun m hm => hm.symm)


theorem rot_int' (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) (n : ℤ) (p : D.P) :
    D.rot (2 * Real.pi * n) p = p := by
  induction n using Int.induction_on with
  | zero => simp [D.rot_zero]
  | succ k ih =>
    have : 2 * Real.pi * (((k:ℤ) + 1 : ℤ) : ℝ) = 2 * Real.pi * ((k:ℤ):ℝ) + 2 * Real.pi := by
      push_cast; ring
    rw [this, D.rot_add, D.rot_two_pi, ih]
  | pred k ih =>
    have : 2 * Real.pi * ((-(k:ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi = 2 * Real.pi * ((-(k:ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    have h2 := D.rot_add (2 * Real.pi * ((-(k:ℤ) - 1 : ℤ) : ℝ)) (2 * Real.pi) p
    rw [this, D.rot_two_pi, ih] at h2
    exact h2.symm

/-- If `rot x q = rot t q` then `x - t ∈ 2πℤ`. -/
theorem rot_eq_iff (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) {x t : ℝ} {q : D.P}
    (h : D.rot x q = D.rot t q) : ∃ n : ℤ, x = t + 2 * Real.pi * n := by
  have h1 : D.rot x q = D.rot (x - t) (D.rot t q) := by rw [← D.rot_add]; congr 1; ring
  obtain ⟨n, hn⟩ := D.rot_free (x - t) (D.rot t q) (h1.symm.trans h)
  exact ⟨n, by linarith⟩

theorem exists_selector {M : Type} [TopologicalSpace M]
    (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) {S : Set M} (hS : IsOpen S)
    {a b : M → D.P} (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (hab : ∀ m ∈ S, D.proj (a m) = D.proj (b m)) {m₀ : M} (hm₀ : m₀ ∈ S) :
    ∃ V : Set M, IsOpen V ∧ m₀ ∈ V ∧ V ⊆ S ∧ ∃ τ : M → ℝ,
      (∀ m ∈ V, b m = D.rot (τ m) (a m)) ∧ ∀ m ∈ V, ContinuousAt τ m := by
  classical
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hT : ∀ m ∈ S, ∃ t, b m = D.rot t (a m) := fun m hm => D.fibre_orbit _ _ (hab m hm)
  let T : M → ℝ := fun m => if h : m ∈ S then Classical.choose (hT m h) else 0
  have hTs : ∀ m ∈ S, b m = D.rot (T m) (a m) := fun m hm => by
    simp only [T, dif_pos hm]; exact Classical.choose_spec (hT m hm)
  set c₀ := T m₀ with hc₀
  let τ : M → ℝ := fun m => toIcoMod hp (c₀ - Real.pi) (T m)
  have hτI : ∀ m, τ m ∈ Set.Ico (c₀ - Real.pi) (c₀ - Real.pi + 2 * Real.pi) := fun m =>
    toIcoMod_mem_Ico hp _ _
  have hτs : ∀ m ∈ S, b m = D.rot (τ m) (a m) := by
    intro m hm
    have h1 := self_sub_toIcoMod_eq_mul hp (c₀ - Real.pi) (T m)
    have h2 : T m = τ m + 2 * Real.pi * (toIcoDiv hp (c₀ - Real.pi) (T m) : ℝ) := by
      show T m = toIcoMod hp (c₀ - Real.pi) (T m) + _
      linarith [mul_comm (2 * Real.pi) (toIcoDiv hp (c₀ - Real.pi) (T m) : ℝ)]
    rw [hTs m hm, h2, add_comm, D.rot_add, rot_int']
  have hτ0 : τ m₀ = c₀ := by
    show toIcoMod hp (c₀ - Real.pi) c₀ = c₀
    rw [toIcoMod_eq_self]; constructor <;> linarith [Real.pi_pos]
  -- continuity of `τ` at points where `τ` is in the open interval
  have hcont : ∀ m₁ ∈ S, τ m₁ ∈ Set.Ioo (c₀ - Real.pi) (c₀ + Real.pi) → ContinuousAt τ m₁ := by
    intro m₁ hm₁ hτ₁
    have hS1 : S ∈ 𝓝 m₁ := hS.mem_nhds hm₁
    have hK : IsCompact (Set.Icc (c₀ - Real.pi) (c₀ + Real.pi)) := isCompact_Icc
    refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
    · filter_upwards with m
      have := hτI m
      constructor <;> linarith [this.1, this.2]
    · intro x hx hcl
      have hxa : D.rot x (a m₁) = b m₁ := by
        by_contra hne
        obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hdis⟩ := t2_separation hne
        have hG : ContinuousAt (fun p : ℝ × M => D.rot p.1 (a p.2)) (x, m₁) :=
          D.rot_smooth_joint.continuous.continuousAt.comp
            (continuousAt_fst.prodMk (((ha.continuousAt hS1)).comp continuousAt_snd))
        have hn1 : ∀ᶠ p : ℝ × M in 𝓝 (x, m₁), D.rot p.1 (a p.2) ∈ U₁ := hG.eventually (hU₁.mem_nhds h1)
        rw [nhds_prod_eq, Filter.eventually_prod_iff] at hn1
        obtain ⟨P1, hP1, P2, hP2, hPP⟩ := hn1
        have hn2 : ∀ᶠ m in 𝓝 m₁, b m ∈ U₂ := (hb.continuousAt hS1).eventually (hU₂.mem_nhds h2)
        have hfreq := (mapClusterPt_iff_frequently.mp hcl) {t | P1 t} hP1
        obtain ⟨m, hmP, hmτ⟩ := (hfreq.and_eventually (hP2.and (hn2.and hS1))).exists
        obtain ⟨hmP2, hmb, hmS⟩ := hmτ
        have hin1 : D.rot (τ m) (a m) ∈ U₁ := hPP hmP hmP2
        rw [← hτs m hmS] at hin1
        exact Set.disjoint_left.mp hdis hin1 hmb
      obtain ⟨n, hn⟩ := rot_eq_iff D (hxa.trans (hτs m₁ hm₁))
      have hx1 := hx.1
      have hx2 := hx.2
      have h3 : (n : ℝ) < 1 := by
        by_contra hh; push_neg at hh; nlinarith [hτ₁.1, Real.pi_pos]
      have h4 : (-1 : ℝ) < n := by
        by_contra hh; push_neg at hh; nlinarith [hτ₁.2, Real.pi_pos]
      have h5 : n = 0 := by
        have : n < 1 := by exact_mod_cast h3
        have : -1 < n := by exact_mod_cast h4
        omega
      rw [hn, h5]; simp
  have hV : IsOpen {m | m ∈ S ∧ τ m ∈ Set.Ioo (c₀ - Real.pi / 2) (c₀ + Real.pi / 2)} := by
    rw [isOpen_iff_mem_nhds]
    intro m hm
    have hc : ContinuousAt τ m := hcont m hm.1 ⟨by linarith [hm.2.1, Real.pi_pos], by linarith [hm.2.2, Real.pi_pos]⟩
    filter_upwards [hS.mem_nhds hm.1, hc.eventually (isOpen_Ioo.mem_nhds hm.2)] with m' h1 h2
    exact ⟨h1, h2⟩
  refine ⟨_, hV, ⟨hm₀, by rw [hτ0]; constructor <;> linarith [Real.pi_pos]⟩, fun m hm => hm.1, τ,
    fun m hm => hτs m hm.1, fun m hm => hcont m hm.1 ⟨by linarith [hm.2.1, Real.pi_pos], by linarith [hm.2.2, Real.pi_pos]⟩⟩


/-- **Division lemma.** Two smooth maps `a, b : M → P` with the same projection differ, near every point, by a
smooth fibre coordinate: `b = rot_τ a` with `τ` smooth. -/
theorem div_local [CompleteSpace EM] [IM.Boundaryless]
    (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) (hgs : gs ≠ 0) {S : Set M} (hS : IsOpen S)
    {a b : M → D.P} (ha : ContMDiffOn IM IP ∞ a S) (hb : ContMDiffOn IM IP ∞ b S)
    (hab : ∀ m ∈ S, D.proj (a m) = D.proj (b m)) {m₀ : M} (hm₀ : m₀ ∈ S) :
    ∃ V : Set M, IsOpen V ∧ m₀ ∈ V ∧ V ⊆ S ∧ ∃ τ : M → ℝ,
      (∀ m ∈ V, b m = D.rot (τ m) (a m)) ∧ ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ τ V := by
  obtain ⟨V, hVo, hm₀V, hVS, τ, hτ, hc⟩ := exists_selector D hS ha.continuousOn hb.continuousOn hab hm₀
  refine ⟨V, hVo, hm₀V, hVS, τ, hτ, fun m hm => ?_⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  exact div_contMDiffAt D hgs (ha.contMDiffAt (hS.mem_nhds (hVS hm)))
    (hb.contMDiffAt (hS.mem_nhds (hVS hm))) (hc m hm)
    (by filter_upwards [hVo.mem_nhds hm] with m' hm' using hτ m' hm')


end DivSec

section DtauSec


variable {M EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {F : TauCeti.SmoothForm IB B ℝ 2} {gs : ℝ} {EP HP : Type} [NormedAddCommGroup EP]
    [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}

theorem mpb_one' {M M' : Type} {E E' H H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (f : M → M') (hf : ContMDiff I I' ∞ f) (φ : TauCeti.SmoothForm I' M' ℝ 1) (x : M)
    (v : TangentSpace I x) :
    (TauCeti.SmoothForm.mpullback f hf φ).val x ![v] = φ.val (f x) ![mfderiv I I' f x v] := by
  rw [TauCeti.SmoothForm.mpullback_apply]
  congr 1
  funext i
  fin_cases i
  rfl

/-- `θ` is invariant under the differential of each rotation. -/
theorem θ_rot_apply (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) (t : ℝ) (q : D.P) (w : TangentSpace IP q) :
    D.θ.val (D.rot t q) ![mfderiv IP IP (D.rot t) q w] = D.θ.val q ![w] := by
  have h := congrArg (fun φ : TauCeti.SmoothForm IP D.P ℝ 1 => φ.val q ![w]) (D.θ_rot t)
  simp only [mpb_one'] at h
  exact h

/-- `θ(∂_s rot_s q) = gs` at every point of the orbit. -/
theorem θ_curve (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) (q : D.P) (t : ℝ) :
    D.θ.val (D.rot t q) ![mfderiv 𝓘(ℝ, ℝ) IP (fun s => D.rot s q) t (1 : ℝ)] = gs := by
  have hκ : ContMDiff 𝓘(ℝ, ℝ) IP ∞ (fun s : ℝ => D.rot s q) := fun s =>
    D.rot_smooth_joint.contMDiffAt.comp s (contMDiffAt_id.prodMk contMDiffAt_const)
  have hshift : (fun s : ℝ => D.rot s (D.rot t q)) = (fun u : ℝ => D.rot u q) ∘ (fun s : ℝ => s + t) := by
    funext s; exact (D.rot_add s t q).symm
  have hg := D.θ_generator (D.rot t q)
  rw [hshift] at hg
  have hshs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => s + t) := contMDiff_id.add contMDiff_const
  have hsh : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + t) 0 :=
    (hshs 0).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := IP) (x := (0 : ℝ))
    (g := fun u : ℝ => D.rot u q) (f := fun s : ℝ => s + t) (y := t)
    ((hκ t).mdifferentiableAt (by simp)) hsh (by simp)
  have h2 : @Eq ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + t) 0 (1 : ℝ)) 1 := by
    have : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + t) 0 (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id (0 : ℝ)).add_const t)
    rw [this.mfderiv]; rfl
  have h3 := congrArg (fun L => L (1 : ℝ)) hc
  have h5 : ∀ y y' : ℝ, y = y' → ∀ v : ℝ, @Eq EP (mfderiv 𝓘(ℝ, ℝ) IP (fun u : ℝ => D.rot u q) y v)
      (mfderiv 𝓘(ℝ, ℝ) IP (fun u : ℝ => D.rot u q) y' v) := by
    rintro y y' rfl v; rfl
  have key : @Eq EP (mfderiv 𝓘(ℝ, ℝ) IP ((fun u : ℝ => D.rot u q) ∘ fun s : ℝ => s + t) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) IP (fun u : ℝ => D.rot u q) t (1 : ℝ)) := by
    refine h3.trans ?_
    have h6 : @Eq ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + t) 0 (1 : ℝ)) 1 := h2
    refine Eq.trans (congrArg (fun v : ℝ => mfderiv 𝓘(ℝ, ℝ) IP (fun u : ℝ => D.rot u q) (0 + t) v) h6) ?_
    exact h5 _ _ (zero_add t) 1
  exact (congrArg (fun v : EP => D.θ.val (D.rot t q) ![v]) key.symm).trans hg


theorem θ_lin (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) (x : D.P) (c : ℝ)
    (y z : TangentSpace IP x) :
    D.θ.val x ![c • y + z] = c * D.θ.val x ![y] + D.θ.val x ![z] := by
  have h1 : ∀ u : TangentSpace IP x, (![u] : Fin 1 → TangentSpace IP x) = Function.update ![0] 0 u := by
    intro u; funext i; fin_cases i; simp
  have h2 := (D.θ.val x).toContinuousMultilinearMap.map_update_add ![0] 0 (c • y) z
  have h3 := (D.θ.val x).toContinuousMultilinearMap.map_update_smul ![0] 0 c y
  rw [h1 (c • y + z), h1 y, h1 z]
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap] at h2 h3
  rw [h2, h3]; rfl


theorem θ_congr (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) {x x' : D.P} (h : x = x') (w : EP) :
    D.θ.val x ![w] = D.θ.val x' ![w] := by subst h; rfl

theorem dtau_zero (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) (hgs : gs ≠ 0)
    {a b : M → D.P} {τ : M → ℝ} {p : M}
    (ha : ContMDiffAt IM IP ∞ a p) (hτ : ContMDiffAt IM 𝓘(ℝ, ℝ) ∞ τ p)
    (hev : b =ᶠ[𝓝 p] fun m => D.rot (τ m) (a m))
    (hθ : ∀ v : TangentSpace IM p, D.θ.val (b p) ![mfderiv IM IP b p v] =
      D.θ.val (a p) ![mfderiv IM IP a p v]) :
    mfderiv IM 𝓘(ℝ, ℝ) τ p = 0 := by
  ext v
  have hb0 : b p = D.rot (τ p) (a p) := hev.self_of_nhds
  let G : ℝ × D.P → D.P := fun z => D.rot z.1 z.2
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod IP) IP ∞ G := D.rot_smooth_joint
  have hpair : ContMDiffAt IM (𝓘(ℝ, ℝ).prod IP) ∞ (fun m => (τ m, a m)) p := hτ.prodMk ha
  have hmd : mfderiv IM IP b p = mfderiv IM IP (G ∘ fun m => (τ m, a m)) p := hev.mfderiv_eq
  have hcomp := mfderiv_comp_of_eq (I := IM) (I' := 𝓘(ℝ, ℝ).prod IP) (I'' := IP) (x := p)
    (g := G) (f := fun m => (τ m, a m)) (y := (τ p, a p))
    ((hG _).mdifferentiableAt (by simp)) (hpair.mdifferentiableAt (by simp)) rfl
  have hprod := (hτ.mdifferentiableAt (by simp)).mfderiv_prod (ha.mdifferentiableAt (by simp))
  have hGd : MDifferentiableAt (𝓘(ℝ, ℝ).prod IP) IP G (τ p, a p) :=
    (hG _).mdifferentiableAt (by simp)
  have hsum := mfderiv_prod_eq_add_apply (v := ((mfderiv IM 𝓘(ℝ, ℝ) τ p v, mfderiv IM IP a p v) :
    TangentSpace (𝓘(ℝ, ℝ).prod IP) (τ p, a p))) hGd
  have hv : @Eq EP (mfderiv IM IP b p v)
      (mfderiv (𝓘(ℝ, ℝ).prod IP) IP G (τ p, a p)
        (mfderiv IM 𝓘(ℝ, ℝ) τ p v, mfderiv IM IP a p v)) := by
    rw [hmd, hcomp, hprod]; rfl
  set c : ℝ := mfderiv IM 𝓘(ℝ, ℝ) τ p v with hc
  set w : TangentSpace IP (a p) := mfderiv IM IP a p v with hw
  have hκ : ContMDiff 𝓘(ℝ, ℝ) IP ∞ (fun s : ℝ => D.rot s (a p)) := fun s =>
    D.rot_smooth_joint.contMDiffAt.comp s (contMDiffAt_id.prodMk contMDiffAt_const)
  have hlin : @Eq EP (mfderiv 𝓘(ℝ, ℝ) IP (fun s : ℝ => D.rot s (a p)) (τ p) c)
      (c • (mfderiv 𝓘(ℝ, ℝ) IP (fun s : ℝ => D.rot s (a p)) (τ p) (1 : ℝ) : EP)) := by
    have := (mfderiv 𝓘(ℝ, ℝ) IP (fun s : ℝ => D.rot s (a p)) (τ p)).map_smul c (1 : ℝ)
    have e : (c • (1 : ℝ) : ℝ) = c := by simp
    exact (congrArg (fun r : ℝ => (mfderiv 𝓘(ℝ, ℝ) IP (fun s : ℝ => D.rot s (a p)) (τ p) r : EP))
      e.symm).trans this
  have hbv : @Eq EP (mfderiv IM IP b p v)
      (c • (mfderiv 𝓘(ℝ, ℝ) IP (fun s : ℝ => D.rot s (a p)) (τ p) (1 : ℝ) : EP) +
        (mfderiv IP IP (D.rot (τ p)) (a p) w : EP)) := by
    rw [hv, hsum, hlin]
  have h1 := hθ v
  have h2 := θ_congr D hb0 (mfderiv IM IP b p v)
  have h2' := congrArg (fun u : EP => D.θ.val (D.rot (τ p) (a p)) ![u]) hbv
  have h3 := θ_lin D (D.rot (τ p) (a p)) c
    (mfderiv 𝓘(ℝ, ℝ) IP (fun s : ℝ => D.rot s (a p)) (τ p) (1 : ℝ))
    (mfderiv IP IP (D.rot (τ p)) (a p) w)
  have h4 := θ_curve D (a p) (τ p)
  have h5 := θ_rot_apply D (τ p) (a p) w
  have hcg : c * gs = 0 := by
    have key : c * gs + D.θ.val (a p) ![w] = D.θ.val (a p) ![w] := by
      have e1 := congrArg₂ (fun r s : ℝ => c * r + s) h4 h5
      exact e1.symm.trans (h3.symm.trans (h2'.symm.trans (h2.symm.trans h1)))
    linarith [key]
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hcg with h | h
    · exact h
    · exact absurd h hgs
  exact hc0


/-- The `θ`-pairing of a rotated map: `θ((rot_τ ∘ a)_* v) = dτ(v) g_s + θ(a_* v)`. -/
theorem θ_rotcomp (D : EqPrequantumDatum IB B F Unit 1 1 gs IP)
    {a : M → D.P} {τ : M → ℝ} {p : M}
    (ha : ContMDiffAt IM IP ∞ a p) (hτ : ContMDiffAt IM 𝓘(ℝ, ℝ) ∞ τ p) (v : TangentSpace IM p) :
    D.θ.val (D.rot (τ p) (a p)) ![mfderiv IM IP (fun m => D.rot (τ m) (a m)) p v] =
      (show ℝ from mfderiv IM 𝓘(ℝ, ℝ) τ p v) * gs + D.θ.val (a p) ![mfderiv IM IP a p v] := by
  let G : ℝ × D.P → D.P := fun z => D.rot z.1 z.2
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod IP) IP ∞ G := D.rot_smooth_joint
  have hpair : ContMDiffAt IM (𝓘(ℝ, ℝ).prod IP) ∞ (fun m => (τ m, a m)) p := hτ.prodMk ha
  have hcomp := mfderiv_comp_of_eq (I := IM) (I' := 𝓘(ℝ, ℝ).prod IP) (I'' := IP) (x := p)
    (g := G) (f := fun m => (τ m, a m)) (y := (τ p, a p))
    ((hG _).mdifferentiableAt (by simp)) (hpair.mdifferentiableAt (by simp)) rfl
  have hprod := (hτ.mdifferentiableAt (by simp)).mfderiv_prod (ha.mdifferentiableAt (by simp))
  have hGd : MDifferentiableAt (𝓘(ℝ, ℝ).prod IP) IP G (τ p, a p) :=
    (hG _).mdifferentiableAt (by simp)
  have hsum := mfderiv_prod_eq_add_apply (v := ((mfderiv IM 𝓘(ℝ, ℝ) τ p v, mfderiv IM IP a p v) :
    TangentSpace (𝓘(ℝ, ℝ).prod IP) (τ p, a p))) hGd
  have hv : @Eq EP (mfderiv IM IP (fun m => D.rot (τ m) (a m)) p v)
      (mfderiv (𝓘(ℝ, ℝ).prod IP) IP G (τ p, a p)
        (mfderiv IM 𝓘(ℝ, ℝ) τ p v, mfderiv IM IP a p v)) := by
    show mfderiv IM IP (G ∘ fun m => (τ m, a m)) p v = _
    rw [hcomp, hprod]; rfl
  set c : ℝ := mfderiv IM 𝓘(ℝ, ℝ) τ p v with hc
  set w : TangentSpace IP (a p) := mfderiv IM IP a p v with hw
  have hκ : ContMDiff 𝓘(ℝ, ℝ) IP ∞ (fun s : ℝ => D.rot s (a p)) := fun s =>
    D.rot_smooth_joint.contMDiffAt.comp s (contMDiffAt_id.prodMk contMDiffAt_const)
  have hlin : @Eq EP (mfderiv 𝓘(ℝ, ℝ) IP (fun s : ℝ => D.rot s (a p)) (τ p) c)
      (c • (mfderiv 𝓘(ℝ, ℝ) IP (fun s : ℝ => D.rot s (a p)) (τ p) (1 : ℝ) : EP)) := by
    have := (mfderiv 𝓘(ℝ, ℝ) IP (fun s : ℝ => D.rot s (a p)) (τ p)).map_smul c (1 : ℝ)
    have e : (c • (1 : ℝ) : ℝ) = c := by simp
    exact (congrArg (fun r : ℝ => (mfderiv 𝓘(ℝ, ℝ) IP (fun s : ℝ => D.rot s (a p)) (τ p) r : EP))
      e.symm).trans this
  have hbv : @Eq EP (mfderiv IM IP (fun m => D.rot (τ m) (a m)) p v)
      (c • (mfderiv 𝓘(ℝ, ℝ) IP (fun s : ℝ => D.rot s (a p)) (τ p) (1 : ℝ) : EP) +
        (mfderiv IP IP (D.rot (τ p)) (a p) w : EP)) := by
    rw [hv, hsum, hlin]
  have h2' := congrArg (fun u : EP => D.θ.val (D.rot (τ p) (a p)) ![u]) hbv
  have h3 := θ_lin D (D.rot (τ p) (a p)) c
    (mfderiv 𝓘(ℝ, ℝ) IP (fun s : ℝ => D.rot s (a p)) (τ p) (1 : ℝ))
    (mfderiv IP IP (D.rot (τ p)) (a p) w)
  have h4 := θ_curve D (a p) (τ p)
  have h5 := θ_rot_apply D (τ p) (a p) w
  have e1 := congrArg₂ (fun r s : ℝ => c * r + s) h4 h5
  exact h2'.trans (h3.trans e1)

end DtauSec

end EinsteinSmallDiameter.Construction.NearPlaneAux1bDiv
