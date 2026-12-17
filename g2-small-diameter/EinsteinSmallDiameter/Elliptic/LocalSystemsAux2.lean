import EinsteinSmallDiameter.Elliptic.LocalSystemsAux
open scoped BesselPotentialSpace SchwartzMap ContDiff Distributions Manifold LineDeriv RealInnerProductSpace
namespace EinsteinSmallDiameter.Elliptic
open TauCeti MeasureTheory Filter Topology Metric

section Pack
variable {n N : ℕ}

theorem pcc_sum_apply' {E F : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℂ E]
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module ℂ F]
    [ContinuousConstSMul ℂ F] {ι : Type*} (s : Finset ι) (T : ι → (E →Lₚₜ[ℂ] F)) (f : E) :
    (∑ x ∈ s, T x) f = ∑ x ∈ s, T x f :=
  map_sum (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F f) T s

/-- Packing scalar tempered distributions into a `ℂᴺ`-valued one. -/
noncomputable def packD (S : Fin N → 𝓢'(CoordinateSpace n, ℂ)) :
    𝓢'(CoordinateSpace n, EuclideanSpace ℂ (Fin N)) :=
  ∑ j, PointwiseConvergenceCLM.postcomp _
    (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ (Fin N))) (S j)

theorem postcomp_coordC_packD (S : Fin N → 𝓢'(CoordinateSpace n, ℂ)) (i : Fin N) :
    PointwiseConvergenceCLM.postcomp _ (coordC i) (packD S) = S i := by
  ext f
  simp only [packD, map_sum]
  rw [pcc_sum_apply', Finset.sum_eq_single i]
  · simp [coordC, PointwiseConvergenceCLM.postcomp_apply_apply]
  · intro j _ hj
    simp [coordC, PointwiseConvergenceCLM.postcomp_apply_apply, hj.symm]
  · simp

theorem memSobolev_iff_coordC {s : ℝ} (f : 𝓢'(CoordinateSpace n, EuclideanSpace ℂ (Fin N))) :
    TemperedDistribution.MemSobolev s 2 f ↔
      ∀ j, TemperedDistribution.MemSobolev s 2 (PointwiseConvergenceCLM.postcomp _ (coordC j) f) :=
  TemperedDistribution.memSobolev_iff_forall_postcomp_coord _

theorem memSobolev_packD_iff {s : ℝ} (S : Fin N → 𝓢'(CoordinateSpace n, ℂ)) :
    TemperedDistribution.MemSobolev s 2 (packD S) ↔
      ∀ j, TemperedDistribution.MemSobolev s 2 (S j) := by
  rw [memSobolev_iff_coordC]
  refine forall_congr' fun i => ?_
  rw [postcomp_coordC_packD]

end Pack

section Core
variable {n N : ℕ} {τ : Type*} {Ω : TopologicalSpace.Opens (CoordinateSpace n)}

/-- Index set of the entries `(i, j, a)` of a system. -/
def sysIdx (s : Finset τ) : Finset (Fin N × Fin N × τ) :=
  Finset.univ ×ˢ Finset.univ ×ˢ s

theorem mem_sysIdx {s : Finset τ} {p : Fin N × Fin N × τ} : p ∈ sysIdx s ↔ p.2.2 ∈ s := by
  simp [sysIdx]

/-- Cutting off one term of a differential operator: if `χ = 1` on the support of `ψ`, the term
with coefficient `c * (g ψ)` applied to `χ T` is `ψ (c g ∂^v T)`. -/
theorem term_cutoffTempered {g : CoordinateSpace n → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℂ)
    (T : 𝓓'(Ω, ℂ)) {χ ψ : 𝓓(Ω, ℂ)} (h : ∀ x ∈ tsupport ψ, χ x = 1) {k : ℕ}
    (v : Fin k → CoordinateSpace n) :
    TemperedDistribution.smulLeftCLM ℂ (fun x ↦ c * TestFunction.smulLeftCLM hg ψ x)
        (∂^{v} (T.cutoffTempered χ)) =
      (c • Distribution.smulLeftCLM hg (∂^{v} T)).cutoffTempered ψ := by
  set ψi := TestFunction.smulLeftCLM hg ψ
  have hψi : tsupport ψi ⊆ tsupport ψ :=
    (TestFunction.tsupport_smulLeftCLM_subset hg ψ).trans Set.inter_subset_right
  rw [show (fun x ↦ c * ψi x) = c • (ψi : CoordinateSpace n → ℂ) from
      funext fun x ↦ (smul_eq_mul _ _).symm,
    TemperedDistribution.smulLeftCLM_smul (ψi.hasCompactSupport.hasTemperateGrowth ψi.contDiff),
    ContinuousLinearMap.smul_apply,
    Distribution.smulLeftCLM_iteratedLineDerivOp_cutoffTempered T fun x hx ↦ h x (hψi hx)]
  simp [ψi, Distribution.cutoffTempered_smulLeftCLM]


/-- Cut-off coefficient `c * (g ψ)` of the entry `(i, j, a)`. -/
noncomputable def cutCoeff (c : Fin N → Fin N → τ → ℂ)
    {g : Fin N → Fin N → τ → CoordinateSpace n → ℝ} (hg : ∀ i j a, ContDiff ℝ ∞ (g i j a))
    (ψ : 𝓓(Ω, ℂ)) (p : Fin N × Fin N × τ) : CoordinateSpace n → ℂ :=
  fun x => c p.1 p.2.1 p.2.2 * TestFunction.smulLeftCLM (hg p.1 p.2.1 p.2.2) ψ x

theorem coord_cutOp (s : Finset τ) {k : τ → ℕ} (m : ∀ a, Fin (k a) → CoordinateSpace n)
    (β : Fin N × Fin N × τ → CoordinateSpace n → ℂ)
    (U : 𝓢'(CoordinateSpace n, EuclideanSpace ℂ (Fin N))) (j : Fin N) :
    PointwiseConvergenceCLM.postcomp _ (coordC j)
        (∑ p ∈ sysIdx s, PointwiseConvergenceCLM.postcomp _ (matUnit p.2.1 p.1)
          (TemperedDistribution.smulLeftCLM _ (β p) (∂^{m p.2.2} U))) =
      ∑ i, ∑ a ∈ s, TemperedDistribution.smulLeftCLM ℂ (β (i, j, a))
        (∂^{m a} (PointwiseConvergenceCLM.postcomp _ (coordC i) U)) := by
  rw [map_sum]
  simp only [postcomp_coordC_matUnit, sysIdx, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ hj' => Finset.sum_eq_zero fun a _ => by simp [Ne.symm hj'])
    (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [if_pos rfl, postcomp_smulLeftCLM, postcomp_iteratedLineDerivOp]

end Core

section F
variable {n N : ℕ} {τ : Type*}

/-- Matrix of principal symbols of the system with coefficients `γ (i, j, a)`. -/
noncomputable def sysMat (s : Finset τ) {k : τ → ℕ} (m : ∀ a, Fin (k a) → CoordinateSpace n) (M : ℕ)
    (γ : Fin N × Fin N × τ → CoordinateSpace n → ℂ) (y ξ : CoordinateSpace n) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => constCoeffPrincipalSymbol s (fun a => γ (i, j, a) y) m M ξ

theorem eventually_forall_det_sysMat_ne_zero (s : Finset τ) {k : τ → ℕ}
    (m : ∀ a, Fin (k a) → CoordinateSpace n) (M : ℕ)
    {γ : Fin N × Fin N × τ → CoordinateSpace n → ℂ} (hγ : ∀ p, Continuous (γ p))
    {x : CoordinateSpace n} (h : ∀ ξ, ξ ≠ 0 → (sysMat s m M γ x ξ).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ ξ, ξ ≠ 0 → (sysMat s m M γ y ξ).det ≠ 0 := by
  have hcont : Continuous fun p : CoordinateSpace n × CoordinateSpace n =>
      (sysMat s m M γ p.1 p.2).det := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [sysMat, Matrix.of_apply, constCoeffPrincipalSymbol_def]
    refine continuous_finsetSum _ fun a _ => ?_
    exact ((hγ _).comp continuous_fst).mul (continuous_finsetProd _ fun l _ =>
      Complex.continuous_ofReal.comp (continuous_const.inner continuous_snd))
  have hS := (isCompact_sphere (0 : CoordinateSpace n) 1).eventually_forall_of_forall_eventually
    (P := fun y ξ => (sysMat s m M γ y ξ).det ≠ 0) fun ξ hξ =>
      hcont.continuousAt.eventually_ne
        (h ξ (ne_zero_of_mem_unit_sphere ⟨ξ, hξ⟩))
  filter_upwards [hS] with y hy ξ hξ
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hu : ‖ξ‖⁻¹ • ξ ∈ Metric.sphere (0 : CoordinateSpace n) 1 := by simp [norm_smul, hn]
  have hξ' : ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hsm : sysMat s m M γ y ξ = ((‖ξ‖ : ℂ) ^ M) • sysMat s m M γ y (‖ξ‖⁻¹ • ξ) := by
    ext i j
    conv_lhs => rw [hξ']
    simp [sysMat, constCoeffPrincipalSymbol_smul]
  rw [hsm, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hn))) (hy _ hu)

end F

section Freeze
variable {n N : ℕ} {τ : Type*}

/-- The classical symbol of the matrix-unit system with coefficients `β`. -/
noncomputable def sysSymbol (s : Finset τ) {k : τ → ℕ} (m : ∀ a, Fin (k a) → CoordinateSpace n)
    (M : ℕ) (hk : ∀ a ∈ s, k a ≤ M) (β : Fin N × Fin N × τ → CoordinateSpace n → ℂ)
    (hβ : ∀ p, ContDiff ℝ ∞ (β p)) :
    ClassicalSymbol n (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin N)) M :=
  ClassicalSymbol.ofDifferentialSymbol (k := fun p : Fin N × Fin N × τ => k p.2.2) M (sysIdx s)
    (fun p => m p.2.2) (sysCoeff β) (fun p _ => by exact (hβ p).smul contDiff_const)
    (fun p hp => hk _ (mem_sysIdx.1 hp))

theorem exists_isEllipticAbove_sys (s : Finset τ) {k : τ → ℕ}
    (m : ∀ a, Fin (k a) → CoordinateSpace n) {M : ℕ} (hk : ∀ a ∈ s, k a ≤ M)
    {γ : Fin N × Fin N × τ → CoordinateSpace n → ℂ} (hγ : ∀ p, ContDiff ℝ ∞ (γ p))
    {x : CoordinateSpace n} {r ε : ℝ} (hr : 0 < r) (hrε : r < ε)
    (hσ : ∀ y ∈ ball x ε, ∀ ξ, ξ ≠ 0 → (sysMat s m M γ y ξ).det ≠ 0) :
    ∃ (β : Fin N × Fin N × τ → CoordinateSpace n → ℂ) (hβ : ∀ p, ContDiff ℝ ∞ (β p)) (R : ℝ),
      (sysSymbol s m M hk β hβ).toSymbol.IsEllipticAbove R ∧
        ∀ y ∈ closedBall x r, ∀ p, β p y = γ p y := by
  obtain ⟨ρ, hρ, hρε, hρid, hρout⟩ := exists_contDiff_cutoff_self x hr hrε
  set β : Fin N × Fin N × τ → CoordinateSpace n → ℂ := fun p y => γ p (ρ y)
  have hβ (p : Fin N × Fin N × τ) : ContDiff ℝ ∞ (β p) := (hγ p).comp hρ
  have ha : (sysSymbol s m M hk β hβ).IsElliptic := by
    refine (ClassicalSymbol.isElliptic_ofDifferentialSymbol_iff _ _ _ _ _ _).2 fun y ξ hξ => ?_
    exact isInvertible_differentialSymbol_sys s m M β y ξ
      (by simpa [sysMat, constCoeffPrincipalSymbol_def, β] using hσ (ρ y) (hρε y) ξ hξ)
  have hρx (y : CoordinateSpace n) (hy : y ∉ closedBall x ε) : ρ y = ρ x := by
    rw [hρout y fun h ↦ hy (ball_subset_closedBall h),
      hρid x (mem_closedBall_self hr.le)]
  obtain ⟨R, hR⟩ := ha.exists_isEllipticAbove (isCompact_closedBall x ε) fun y hy ↦
    ⟨x, mem_closedBall_self (hr.trans hrε).le, fun ξ ↦ by
      simp only [sysSymbol]
      erw [ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol]
      simp only [differentialSymbol_def, sysCoeff, β, hρx y hy]⟩
  exact ⟨β, hβ, R, hR, fun y hy p => by simp [β, hρid y hy]⟩

end Freeze

section Core2
variable {n N : ℕ} {τ : Type*} {Ω : TopologicalSpace.Opens (CoordinateSpace n)}

theorem coeff_sys (s : Finset τ) {k : τ → ℕ} (m : ∀ a, Fin (k a) → CoordinateSpace n) {M : ℕ}
    (hk : ∀ a ∈ s, k a ≤ M) (β : Fin N × Fin N × τ → CoordinateSpace n → ℂ)
    (hβ : ∀ p, ContDiff ℝ ∞ (β p)) (y ξ : CoordinateSpace n) :
    (sysSymbol s m M hk β hβ).toSymbol.coefficient (y, ξ) =
      ∑ p ∈ sysIdx (N := N) s, (∏ l, (Complex.I * (⟪ξ, m p.2.2 l⟫ : ℂ))) •
        (β p y • matUnit p.2.1 p.1) := by
  unfold sysSymbol
  rw [ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol]
  rfl

theorem core_sys (s : Finset τ) {k : τ → ℕ} (m : ∀ a, Fin (k a) → CoordinateSpace n) {M : ℕ}
    (hk : ∀ a ∈ s, k a ≤ M) {c : Fin N → Fin N → τ → ℂ}
    {g : Fin N → Fin N → τ → CoordinateSpace n → ℝ} (hg : ∀ i j a, ContDiff ℝ ∞ (g i j a))
    (T : Fin N → 𝓓'(Ω, ℂ)) {χ ψ φ : 𝓓(Ω, ℂ)}
    (hχψ : ∀ y ∈ tsupport ψ, χ y = 1) (hχφ : ∀ y ∈ tsupport φ, χ y = 1)
    {β0 : Fin N × Fin N × τ → CoordinateSpace n → ℂ} (hβ0 : ∀ p, ContDiff ℝ ∞ (β0 p)) {R : ℝ}
    (hR : (sysSymbol s m M hk β0 hβ0).toSymbol.IsEllipticAbove R)
    (hbψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1 ∧
      ∀ p : Fin N × Fin N × τ, β0 p y = c p.1 p.2.1 p.2.2 * g p.1 p.2.1 p.2.2 y)
    {σ : ℝ}
    (hP : ∀ j, TemperedDistribution.MemSobolev σ 2
      ((∑ i, ∑ a ∈ s, c i j a • Distribution.smulLeftCLM (hg i j a) (∂^{m a} (T i))).cutoffTempered ψ)) :
    ∀ i, TemperedDistribution.MemSobolev (σ + M) 2 ((T i).cutoffTempered φ) := by
  classical
  choose r hr using fun i => (T i).exists_memSobolev_cutoffTempered χ
  set r0 : ℝ := -∑ i, |r i|
  have hr0 : ∀ i, TemperedDistribution.MemSobolev r0 2 ((T i).cutoffTempered χ) := fun i =>
    (hr i).of_le ((neg_le_neg (Finset.single_le_sum (fun j _ => abs_nonneg (r j))
      (Finset.mem_univ i))).trans (neg_abs_le _))
  set U := packD (fun i => (T i).cutoffTempered χ) with hUdef
  have hU : TemperedDistribution.MemSobolev r0 2 U := (memSobolev_packD_iff _).2 hr0
  set u := hU.toBesselPotentialSpace
  have hu : u.toDistr = U := hU.toBesselPotentialSpace_toDistr
  set βψ := cutCoeff c hg ψ with hβψ
  have hβ : ∀ p, ContDiff ℝ ∞ (βψ p) := fun p =>
    contDiff_const.mul (TestFunction.smulLeftCLM _ ψ).contDiff
  have hβc : ∀ p, HasCompactSupport (βψ p) := fun p =>
    (TestFunction.smulLeftCLM _ ψ).hasCompactSupport.mul_left
  have hβt : ∀ p, (βψ p).HasTemperateGrowth := fun p => (hβc p).hasTemperateGrowth (hβ p)
  have hk' : ∀ p ∈ sysIdx (N := N) s, k p.2.2 ≤ M := fun p hp => hk _ (mem_sysIdx.1 hp)
  set a := sysSymbol s m M hk βψ hβ with ha
  have hc : a.toSymbol.HasCompactSpatialSupport :=
    ClassicalSymbol.hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol
      (k := fun p : Fin N × Fin N × τ => k p.2.2) M (sysIdx s) (fun p => m p.2.2)
      (fun p x => βψ p x • matUnit p.2.1 p.1) (fun p _ => (hβ p).smul contDiff_const) hk'
      (fun p _ => (hβc p).smul_right)
  have hOp : (a.toSymbol.quantizeSobolev hc r0 u).toDistr =
      ∑ p ∈ sysIdx (N := N) s, PointwiseConvergenceCLM.postcomp _ (matUnit p.2.1 p.1)
        (TemperedDistribution.smulLeftCLM _ (βψ p) (∂^{m p.2.2} U)) := by
    rw [← hu]
    exact toDistr_quantizeSobolev_ofDifferentialSymbol_mat
      (k := fun p : Fin N × Fin N × τ => k p.2.2) M (sysIdx s) (fun p => m p.2.2)
      (fun p => matUnit p.2.1 p.1) (h := βψ) (fun p _ => hβt p) hk' hc r0 u
  have hcoord : ∀ j, PointwiseConvergenceCLM.postcomp _ (coordC j)
      (a.toSymbol.quantizeSobolev hc r0 u).toDistr =
      (∑ i, ∑ a ∈ s, c i j a • Distribution.smulLeftCLM (hg i j a) (∂^{m a} (T i))).cutoffTempered ψ := by
    intro j
    rw [hOp, coord_cutOp s m βψ U j, Distribution.cutoffTempered_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Distribution.cutoffTempered_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hUdef, postcomp_coordC_packD]
    exact term_cutoffTempered (hg i j a) (c i j a) (T i) hχψ (m a)
  have hOpS : TemperedDistribution.MemSobolev σ 2 (a.toSymbol.quantizeSobolev hc r0 u).toDistr :=
    (memSobolev_iff_coordC _).2 fun j => by rw [hcoord j]; exact hP j
  set φS : 𝓢(CoordinateSpace n, ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hφS : (φS : CoordinateSpace n → ℂ) = φ :=
    funext (φ.hasCompactSupport.toSchwartzMap_toFun φ.contDiff)
  have hap : ∀ᶠ y in 𝓝ˢ (tsupport φS), ∀ ξ, a.toSymbol.coefficient (y, ξ) =
      (sysSymbol s m M hk β0 hβ0).toSymbol.coefficient (y, ξ) := by
    rw [hφS]
    filter_upwards [hbψ] with y hy ξ
    obtain ⟨hψy, hby⟩ := hy
    rw [coeff_sys, coeff_sys]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : βψ p y = β0 p y := by
      simp [hβψ, cutCoeff, TestFunction.smulLeftCLM_apply, hψy, hby p]
    rw [this]
  have hreg := hR.memSobolev_smulLeftCLM (a := a.toSymbol) hc (φ := φS) hap (χ := fun _ => 1)
    (Function.HasTemperateGrowth.const 1) (Filter.Eventually.of_forall fun _ => rfl)
    (u := u) (s := σ + M) (t := r0) (by simpa using hOpS)
  rw [BesselPotentialSpace.toDistr_smulLeftCLM, hφS, hu] at hreg
  intro i
  have h2 := (memSobolev_iff_coordC _).1 hreg i
  rwa [postcomp_smulLeftCLM, hUdef, postcomp_coordC_packD,
    Distribution.smulLeftCLM_cutoffTempered (T i) hχφ] at h2

end Core2

end EinsteinSmallDiameter.Elliptic
