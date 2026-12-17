import EinsteinSmallDiameter.Approx.CurvatureClosedAux5

/-!
# Proof of the sub-lemma `lapT_total` (S3) of `CurvatureClosedAux.lean`

Local finiteness lemmas (`exists_finset_split`), additivity of `lapT` (`lapT_add`, `lapT_add_sum`), the Laplacian of the
unit Green function in the base coordinates (`lapT_green`, `ΔG₁ = −2π` from `exists_green_unit`), the pointwise identity
`h̄^r + Σ_b χ_bℓ_b = 2ε G₁(x)` near a point off the axes (`total_eq`), and the charge balance `πε/L₂² = 10m̃²`.
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CD
open Construction Nil Assembly.Potentials Curv.CS Filter

lemma chiB_eq_zero_far (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (z w : E6)
    (hfar : 3 / 8 ≤ ‖baseUnit P (toE6.symm z) - latPt mn‖)
    (hw : ‖baseUnit P (toE6.symm w) - baseUnit P (toE6.symm z)‖ < 1 / 8) :
    chiB P mn (toE6.symm w) = 0 := by
  rw [chiB_eq P h23]
  apply cutoff_of_ge
  have := norm_sub_norm_le (baseUnit P (toE6.symm z) - latPt mn) (baseUnit P (toE6.symm z) - baseUnit P (toE6.symm w))
  have e : baseUnit P (toE6.symm z) - latPt mn - (baseUnit P (toE6.symm z) - baseUnit P (toE6.symm w)) =
    baseUnit P (toE6.symm w) - latPt mn := by abel
  rw [e] at this
  have a := norm_sub_rev (latPt mn) (baseUnit P (toE6.symm z))
  have b := norm_sub_rev (baseUnit P (toE6.symm z)) (baseUnit P (toE6.symm w))
  linarith

/-- Local finiteness: near `z` only the terms with `mn ∈ s` can be non-zero. -/
lemma exists_finset_split (P : Params) (h23 : P.L2 = P.L3) (z : E6) :
    ∃ s : Finset (ℤ × ℤ), ∀ᶠ w in 𝓝 z, ∀ mn, mn ∉ s →
      chiB P mn (toE6.symm w) = 0 ∧ GTerm P mn (toE6.symm w) = 0 := by
  obtain ⟨s, hs⟩ := (finite_near (baseUnit P (toE6.symm z)) (3 / 8)).exists_finset_coe
  refine ⟨s, ?_⟩
  have hop : IsOpen {w' : E6 | ‖baseUnit P (toE6.symm w') - baseUnit P (toE6.symm z)‖ < 1 / 8} :=
    isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const
  filter_upwards [hop.mem_nhds (by simp)] with w hw mn hmn
  have hfar : 3 / 8 ≤ ‖baseUnit P (toE6.symm z) - latPt mn‖ := by
    by_contra hlt
    push_neg at hlt
    apply hmn
    have : mn ∈ {mn : ℤ × ℤ | ‖baseUnit P (toE6.symm z) - latPt mn‖ < 3 / 8} := hlt
    rw [← hs] at this; exact_mod_cast this
  exact ⟨chiB_eq_zero_far P h23 mn z w hfar hw, GTerm_eq_zero_far P h23 mn z w hfar hw⟩

lemma lapT_eq_zero_of_eventually (P : Params) (f : H → ℝ) (y : H)
    (hf : ∀ᶠ w in 𝓝 (toE6 y), f (toE6.symm w) = 0) : lapT P f y = 0 := by
  have h0 : ∀ j : Fin 6, (fun w => dirD f j w) =ᶠ[𝓝 (toE6 y)] fun _ => (0 : ℝ) := by
    intro j
    filter_upwards [hf.eventually_nhds] with w hw
    have : (f ∘ toE6.symm) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := hw
    simp [dirD, this.fderiv_eq]
  unfold lapT
  rw [(h0 3).fderiv_eq, (h0 4).fderiv_eq]
  simp


lemma lapT_congr (P : Params) {f g : H → ℝ} (y : H)
    (h : (f ∘ toE6.symm) =ᶠ[𝓝 (toE6 y)] (g ∘ toE6.symm)) : lapT P f y = lapT P g y := by
  have h0 : ∀ j : Fin 6, (fun w => dirD f j w) =ᶠ[𝓝 (toE6 y)] fun w => dirD g j w := by
    intro j
    filter_upwards [h.eventually_nhds] with w hw
    have hw' : (f ∘ toE6.symm) =ᶠ[𝓝 w] (g ∘ toE6.symm) := hw
    simp only [dirD]
    rw [hw'.fderiv_eq]
  unfold lapT
  rw [(h0 3).fderiv_eq, (h0 4).fderiv_eq]

lemma differentiableAt_dirD {f : H → ℝ} {z : E6} (hf : ContDiffAt ℝ ∞ (f ∘ toE6.symm) z) (j : Fin 6) :
    DifferentiableAt ℝ (fun w => dirD f j w) z := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (f ∘ toE6.symm)) z := hf.fderiv_right (m := 1) (by simp)
  exact (h1.clm_apply contDiffAt_const).differentiableAt (by simp)

lemma lapT_add (P : Params) {f g : H → ℝ} (y : H) (hf : ContDiffAt ℝ ∞ (f ∘ toE6.symm) (toE6 y))
    (hg : ContDiffAt ℝ ∞ (g ∘ toE6.symm) (toE6 y)) :
    lapT P (fun y => f y + g y) y = lapT P f y + lapT P g y := by
  have h0 : ∀ j : Fin 6, (fun w => dirD (fun y => f y + g y) j w) =ᶠ[𝓝 (toE6 y)]
      fun w => dirD f j w + dirD g j w := by
    intro j
    filter_upwards [(hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),
      (hg.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with w hfw hgw
    have := fderiv_add (hfw.differentiableAt (by simp)) (hgw.differentiableAt (by simp))
    simp only [dirD]
    have e : ((fun y => f y + g y) ∘ toE6.symm) = (f ∘ toE6.symm) + (g ∘ toE6.symm) := rfl
    rw [e, this]; rfl
  unfold lapT
  rw [(h0 3).fderiv_eq, (h0 4).fderiv_eq]
  have d3 := differentiableAt_dirD hf 3
  have d4 := differentiableAt_dirD hf 4
  have e3 := differentiableAt_dirD hg 3
  have e4 := differentiableAt_dirD hg 4
  have a3 : fderiv ℝ (fun w => dirD f 3 w + dirD g 3 w) (toE6 y) =
      fderiv ℝ (fun w => dirD f 3 w) (toE6 y) + fderiv ℝ (fun w => dirD g 3 w) (toE6 y) := fderiv_add d3 e3
  have a4 : fderiv ℝ (fun w => dirD f 4 w + dirD g 4 w) (toE6 y) =
      fderiv ℝ (fun w => dirD f 4 w) (toE6 y) + fderiv ℝ (fun w => dirD g 4 w) (toE6 y) := fderiv_add d4 e4
  rw [a3, a4]
  simp only [ContinuousLinearMap.add_apply]
  ring


/-- The linear map `w ↦ (w⁴, w⁵)/2` from `E6` to `E2`. -/
noncomputable def Alin : E6 →L[ℝ] E2 :=
  (1 / 2 : ℝ) • ((EuclideanSpace.proj (3 : Fin 6) : E6 →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (4 : Fin 6) : E6 →L[ℝ] ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

lemma baseUnit_symm (P : Params) (h23 : P.L2 = P.L3) (w : E6) : baseUnit P (toE6.symm w) = Alin w := by
  have h2 := P.L2_pos
  ext i
  fin_cases i
  · simp [baseUnit, Alin]; field_simp
  · simp [baseUnit, Alin, ← h23]; field_simp

lemma Alin_e3 : Alin (EuclideanSpace.single (3 : Fin 6) (1 : ℝ)) = (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  simp [Alin]

lemma Alin_e4 : Alin (EuclideanSpace.single (4 : Fin 6) (1 : ℝ)) = (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  simp [Alin]

lemma green1_laplacian {x : E2} (hx : x ∉ rectLattice 1 1) : Laplacian.laplacian green1 x = -2 * Real.pi := by
  obtain ⟨g, C, h1, h2, h3, h4, -⟩ := Classical.choose_spec exists_green_unit
  exact h4 x hx

lemma compl_rect_mem_nhds {x0 : E2} (hx0 : ∀ mn : ℤ × ℤ, x0 ≠ latPt mn) : (rectLattice 1 1)ᶜ ∈ 𝓝 x0 := by
  obtain ⟨s, hs⟩ := (finite_near x0 1).exists_finset_coe
  have hT : IsClosed ((fun mn : ℤ × ℤ => latPt mn) '' (s : Set (ℤ × ℤ))) := (s.finite_toSet.image _).isClosed
  have hx : x0 ∈ ((fun mn : ℤ × ℤ => latPt mn) '' (s : Set (ℤ × ℤ)))ᶜ := by
    rintro ⟨mn, -, h⟩; exact hx0 mn h.symm
  filter_upwards [hT.isOpen_compl.mem_nhds hx, Metric.ball_mem_nhds x0 one_pos] with x' h1 h2 hl
  obtain ⟨mn, rfl⟩ := (mem_rect_iff x').mp hl
  apply h1
  refine ⟨mn, ?_, rfl⟩
  have : mn ∈ {mn : ℤ × ℤ | ‖x0 - latPt mn‖ < 1} := by
    rw [Metric.mem_ball, dist_eq_norm] at h2
    show ‖x0 - latPt mn‖ < 1
    rw [norm_sub_rev]; exact h2
  rw [← hs] at this; exact_mod_cast this


lemma laplacian_green1_eq {x : E2} (hx : x ∉ rectLattice 1 1) :
    fderiv ℝ (fderiv ℝ green1) x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    fderiv ℝ (fderiv ℝ green1) x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      -2 * Real.pi := by
  have h := green1_laplacian hx
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis green1 (EuclideanSpace.basisFun (Fin 2) ℝ)] at h
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply] at h
  simpa using h

lemma lapT_green (P : Params) (h23 : P.L2 = P.L3) (y : H) (hax : ∀ mn : ℤ × ℤ, baseUnit P y ≠ latPt mn) :
    lapT P (fun y => 2 * Scales.ε P * green1 (baseUnit P y)) y = -(Real.pi * Scales.ε P / P.L2 ^ 2) := by
  have h2 := P.L2_pos
  have hx0 : Alin (toE6 y) = baseUnit P y := by rw [← baseUnit_symm P h23]; simp
  have hnhd := compl_rect_mem_nhds (x0 := Alin (toE6 y)) (by rw [hx0]; exact hax)
  have hgreen : ∀ x', (rectLattice 1 1)ᶜ ∈ 𝓝 x' → ContDiffAt ℝ ∞ green1 x' := by
    intro x' hx'
    obtain ⟨g, C, -, -, h3, -⟩ := Classical.choose_spec exists_green_unit
    exact h3.contDiffAt hx'
  have hV : ∀ᶠ w in 𝓝 (toE6 y), (rectLattice 1 1)ᶜ ∈ 𝓝 (Alin w) := by
    have hopen : IsOpen (Alin ⁻¹' interior (rectLattice 1 1)ᶜ) := isOpen_interior.preimage Alin.continuous
    filter_upwards [hopen.mem_nhds (mem_interior_iff_mem_nhds.2 hnhd)] with w hw
    exact mem_of_superset (isOpen_interior.mem_nhds hw) interior_subset
  have hfun : (fun y => 2 * Scales.ε P * green1 (baseUnit P y)) ∘ toE6.symm =
      fun w => 2 * Scales.ε P * green1 (Alin w) := funext fun w => by simp [Function.comp, baseUnit_symm P h23]
  have hdir : ∀ j : Fin 6, ∀ᶠ w in 𝓝 (toE6 y),
      dirD (fun y => 2 * Scales.ε P * green1 (baseUnit P y)) j w =
        2 * Scales.ε P * fderiv ℝ green1 (Alin w) (Alin (EuclideanSpace.single j (1 : ℝ))) := by
    intro j
    filter_upwards [hV] with w hw
    have hd := ((hgreen _ hw).differentiableAt (by simp)).hasFDerivAt.comp w Alin.hasFDerivAt
    have : fderiv ℝ (fun w => 2 * Scales.ε P * green1 (Alin w)) w =
        (2 * Scales.ε P) • (fderiv ℝ green1 (Alin w)).comp Alin := (hd.const_mul (2 * Scales.ε P)).fderiv
    simp only [dirD, hfun]
    rw [this]
    simp
  have hsm := hgreen _ hnhd
  have hdd : HasFDerivAt (fderiv ℝ green1) (fderiv ℝ (fderiv ℝ green1) (Alin (toE6 y))) (Alin (toE6 y)) :=
    ((hsm.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ j : Fin 6, fderiv ℝ (fun w => dirD (fun y => 2 * Scales.ε P * green1 (baseUnit P y)) j w) (toE6 y)
      (EuclideanSpace.single j (1 : ℝ)) =
      2 * Scales.ε P * fderiv ℝ (fderiv ℝ green1) (Alin (toE6 y)) (Alin (EuclideanSpace.single j (1 : ℝ)))
        (Alin (EuclideanSpace.single j (1 : ℝ))) := by
    intro j
    have hj : (fun w => dirD (fun y => 2 * Scales.ε P * green1 (baseUnit P y)) j w) =ᶠ[𝓝 (toE6 y)]
        fun w => 2 * Scales.ε P * fderiv ℝ green1 (Alin w) (Alin (EuclideanSpace.single j (1 : ℝ))) := hdir j
    rw [hj.fderiv_eq]
    have := ((hdd.comp (toE6 y) Alin.hasFDerivAt).clm_apply
      (hasFDerivAt_const (Alin (EuclideanSpace.single j (1 : ℝ))) (toE6 y))).const_mul (2 * Scales.ε P)
    change (fderiv ℝ (fun y => 2 * Scales.ε P * ((fderiv ℝ green1 ∘ ⇑Alin) y)
      (Alin (EuclideanSpace.single j (1 : ℝ)))) (toE6 y)) (EuclideanSpace.single j (1 : ℝ)) = _
    rw [this.fderiv]
    simp
  unfold lapT
  rw [key 3, key 4, Alin_e3, Alin_e4]
  have hnr : Alin (toE6 y) ∉ rectLattice 1 1 := by
    intro hl; obtain ⟨mn, hmn⟩ := (mem_rect_iff _).mp hl; exact hax mn (hx0 ▸ hmn)
  have hL := laplacian_green1_eq hnr
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← h23]
  field_simp
  linear_combination (Scales.ε P) * hL


lemma lapT_add_sum {ι : Type*} (P : Params) (f0 : H → ℝ) (g : ι → H → ℝ) (s : Finset ι) (y : H)
    (hf0 : ContDiffAt ℝ ∞ (f0 ∘ toE6.symm) (toE6 y))
    (hg : ∀ i ∈ s, ContDiffAt ℝ ∞ (g i ∘ toE6.symm) (toE6 y)) :
    lapT P (fun y => f0 y + ∑ i ∈ s, g i y) y = lapT P f0 y + ∑ i ∈ s, lapT P (g i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ContDiffAt ℝ ∞ (g i ∘ toE6.symm) (toE6 y) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have e : (fun y => f0 y + ∑ i ∈ insert a s, g i y) = fun y => (f0 y + ∑ i ∈ s, g i y) + g a y := by
      funext y; rw [Finset.sum_insert ha]; ring
    have hF : ContDiffAt ℝ ∞ ((fun y => f0 y + ∑ i ∈ s, g i y) ∘ toE6.symm) (toE6 y) := by
      have := hf0.add (ContDiffAt.sum (fun i hi => hs i hi))
      convert this using 1
      funext w; simp [Finset.sum_apply]
    rw [e, lapT_add P y hF (hg a (Finset.mem_insert_self _ _)), ih hs, Finset.sum_insert ha]
    ring

lemma total_eq (P : Params) (h23 : P.L2 = P.L3) (s : Finset (ℤ × ℤ)) (w : E6)
    (hs : ∀ mn, mn ∉ s → chiB P mn (toE6.symm w) = 0)
    (hne : ∀ mn ∈ s, baseUnit P (toE6.symm w) ≠ latPt mn) :
    hbarReg P (toE6.symm w) + ∑ mn ∈ s, chiB P mn (toE6.symm w) * ellB P mn (toE6.symm w) =
      2 * Scales.ε P * green1 (baseUnit P (toE6.symm w)) := by
  set x := baseUnit P (toE6.symm w) with hx
  have hnr : x ∉ rectLattice 1 1 := by
    intro hl
    obtain ⟨mn, hmn⟩ := (mem_rect_iff _).mp hl
    by_cases hm : mn ∈ s
    · exact hne mn hm hmn
    · have h0 := hs mn hm
      rw [chiB_eq P h23, ← hx, hmn, sub_self, norm_zero, mul_zero, cutoff_of_le (by norm_num)] at h0
      exact one_ne_zero h0
  have hcut : ∀ mn, mn ∉ s → cutoff (8 * ‖x - latPt mn‖) = 0 := fun mn hm => by
    have := hs mn hm; rwa [chiB_eq P h23] at this
  have h1 : ∑' mn : ℤ × ℤ, cutoff (8 * ‖x - latPt mn‖) = ∑ mn ∈ s, cutoff (8 * ‖x - latPt mn‖) :=
    tsum_eq_sum (fun mn hm => hcut mn hm)
  have h2 : ∑' mn : ℤ × ℤ, cutoff (8 * ‖x - latPt mn‖) * Real.log ‖x - latPt mn‖ =
      ∑ mn ∈ s, cutoff (8 * ‖x - latPt mn‖) * Real.log ‖x - latPt mn‖ :=
    tsum_eq_sum (fun mn hm => by rw [hcut mn hm, zero_mul])
  have hh : hbarReg P (toE6.symm w) = 2 * Scales.ε P * (green1 x - ∑ mn ∈ s, cutoff (8 * ‖x - latPt mn‖) *
      Real.log ‖x - latPt mn‖ - Real.log (P.L2 / (2 * P.LT)) * ∑ mn ∈ s, cutoff (8 * ‖x - latPt mn‖)) := by
    unfold hbarReg greenR1
    rw [← hx, if_neg hnr, h1, h2]
  have hterm : ∀ mn ∈ s, chiB P mn (toE6.symm w) * ellB P mn (toE6.symm w) =
      2 * Scales.ε P * (cutoff (8 * ‖x - latPt mn‖) * Real.log ‖x - latPt mn‖ +
        Real.log (P.L2 / (2 * P.LT)) * cutoff (8 * ‖x - latPt mn‖)) := by
    intro mn hmn
    have hpos : 0 < ‖x - latPt mn‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne mn hmn))
    have hL2 := P.L2_pos
    have hLT := P.LT_pos
    unfold ellB
    rw [rhoB_eq P h23, chiB_eq P h23, ← hx]
    have : 2 * P.L2 * ‖x - latPt mn‖ / (4 * P.LT) = ‖x - latPt mn‖ * (P.L2 / (2 * P.LT)) := by
      field_simp; ring
    rw [this, Real.log_mul hpos.ne' (by positivity)]
    ring
  rw [hh, Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **(S3)** Green: `Δ_⊥h̄^r + Σ_bΔ_⊥(χ_bℓ_b) = −πε/L₂² = −10m̃²` away from the axes. -/
theorem lapT_total (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (y : H) (hax : ∀ mn : ℤ × ℤ, baseUnit P y ≠ latPt mn) :
    lapT P (hbarReg P) y + ∑' mn : ℤ × ℤ, lapT P (fun y => chiB P mn y * ellB P mn y) y =
      -(10 * Scales.mt P ^ 2) := by
  obtain ⟨s, hs⟩ := exists_finset_split P h23 (toE6 y)
  have hax' : ∀ mn : ℤ × ℤ, baseUnit P (toE6.symm (toE6 y)) ≠ latPt mn := by simpa using hax
  have htsum : ∑' mn : ℤ × ℤ, lapT P (fun y => chiB P mn y * ellB P mn y) y =
      ∑ mn ∈ s, lapT P (fun y => chiB P mn y * ellB P mn y) y := by
    apply tsum_eq_sum
    intro mn hmn
    apply lapT_eq_zero_of_eventually
    filter_upwards [hs] with w hw
    simp [(hw mn hmn).1]
  have hN : ∀ᶠ w in 𝓝 (toE6 y), ∀ mn ∈ s, baseUnit P (toE6.symm w) ≠ latPt mn := by
    rw [Finset.eventually_all]
    intro mn _
    exact (contDiff_baseUnit P).continuous.continuousAt.eventually_ne (hax' mn)
  have hf0 : ContDiffAt ℝ ∞ (hbarReg P ∘ toE6.symm) (toE6 y) := (hbarReg_contDiff P).contDiffAt
  have hg : ∀ mn ∈ s, ContDiffAt ℝ ∞ ((fun y => chiB P mn y * ellB P mn y) ∘ toE6.symm) (toE6 y) :=
    fun mn _ => (contDiffAt_chiB P h23 mn _).mul (contDiffAt_ellB P h23 mn (hax' mn))
  rw [htsum, ← lapT_add_sum P (hbarReg P) (fun mn y => chiB P mn y * ellB P mn y) s y hf0 hg]
  rw [lapT_congr P y (g := fun y => 2 * Scales.ε P * green1 (baseUnit P y)) (by
    filter_upwards [hs, hN] with w hw hw'
    exact total_eq P h23 s w (fun mn hm => (hw mn hm).1) hw'), lapT_green P h23 y hax]
  have h2 := P.L2_pos
  have hT := P.LT_pos
  have hpi := Real.pi_pos
  have : Real.pi * Scales.ε P / P.L2 ^ 2 = 10 * Scales.mt P ^ 2 := by
    unfold Scales.ε
    rw [hgs]
    unfold Scales.mt
    rw [← h23]
    field_simp
    ring
  rw [this]

end CD
end Curv
end Approx
end EinsteinSmallDiameter
