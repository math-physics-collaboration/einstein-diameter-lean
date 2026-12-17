import EinsteinSmallDiameter.Approx.DiamPartsAux6
import EinsteinSmallDiameter.Assembly.FormMetric
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux
import EinsteinSmallDiameter.Approx.AtlasPartsAux3
import EinsteinSmallDiameter.Approx.DiamBulkAux3

/-!
# Helpers for `app_coframe_of_parts` (`ShellBoundsDiam.lean`)

* `st_lift`: local smooth lift `ℓ` of `ν_F` through the quotient map `BulkCover → Bulk`, with `ℓ q = p`;
* `st_pull_inner`, `st_chain`, `st_inner_congr`: `g_app(d coreMap w) = g_{coreMap^*φ}(w)`, `d coreMap = d bulkMap ∘ dℓ`,
  surjectivity of `dℓ`;
* `st_core`: the two-sided comparison `g_app ≍ coframeSq` at a bulk point with `r_min < 2r_c = r₁` from the two
  specifications (`AppProdSpec`, `ProdCoframeSpec` at a fixed `N`), constant `2C`;
* `st_algebra`, `st_edge`: the edge `r_min ≥ 2r_c` (`φ_app = φ_add`, `|c_F − 1| ≤ δ`), two-sided, constant `2`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set Metric

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The bulk coframe quadratic form `θ̃(v)² + Σᵢ eⁱ(v)²` at `p`. -/
noncomputable def coframeSq {I : ConstructionInput} (p : BulkCover I.D) (v : E7) : ℝ :=
  (atPoint (thetaCover I.D).val p ![v]) ^ 2 + ∑ i : Fin 6, (eC i p ![v]) ^ 2

namespace ShellBoundsDiamAux2

/-- local smooth lift of `ν_F` through the quotient map. -/
theorem st_lift (I : ConstructionInput) (F : Fam) (q : CoreCover I.P I.AH) (p : BulkCover I.D)
    (hq : I.P.R < I.P.gs * I.AH.r q.1.2) (hν : I.N.ν F q = Quotient.mk _ p) :
    ∃ (U : Set (CoreCover I.P I.AH)) (ℓ : CoreCover I.P I.AH → BulkCover I.D),
      IsOpen U ∧ q ∈ U ∧ ContMDiffOn 𝓘₇ 𝓘₇ ∞ ℓ U ∧ ℓ q = p ∧
      (∀ q' ∈ U, I.P.R < I.P.gs * I.AH.r q'.1.2 ∧ I.N.ν F q' = Quotient.mk _ (ℓ q')) := by
  have hπ := TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘₇) (n := ∞)
      (G := Pihat) (M := BulkCover I.D) p
  have hνs := I.N.ν_localDiffeo F
  have hνm : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (I.N.ν F) {q | I.P.R < I.P.gs * I.AH.r q.1.2} := hνs.contMDiffOn
  have hopen : IsOpen {q : CoreCover I.P I.AH | I.P.R < I.P.gs * I.AH.r q.1.2} :=
    ConstructionInput.isOpen_overlapCover I.P I.AH
  have hsrc : IsOpen hπ.localInverse.source := hπ.localInverse_open_source
  have hmem : (Quotient.mk _ p : Bulk I.D) ∈ hπ.localInverse.source := hπ.localInverse_mem_source
  refine ⟨{q' | I.P.R < I.P.gs * I.AH.r q'.1.2} ∩ (I.N.ν F) ⁻¹' hπ.localInverse.source,
    hπ.localInverse ∘ I.N.ν F, ?_, ⟨hq, ?_⟩, ?_, ?_, ?_⟩
  · exact hνm.continuousOn.isOpen_inter_preimage hopen hsrc
  · show I.N.ν F q ∈ hπ.localInverse.source
    rw [hν]; exact hmem
  · exact hπ.contMDiffOn_localInverse.comp (hνm.mono Set.inter_subset_left) Set.inter_subset_right
  · show hπ.localInverse (I.N.ν F q) = p
    rw [hν]
    exact hπ.localInverse_left_inv hπ.localInverse_mem_target
  · intro q' hq'
    refine ⟨hq'.1, ?_⟩
    have := hπ.localInverse_right_inv hq'.2
    exact this.symm

/-- the pull-back identity `g_{coreMap^*φ}(w,w) = g_φ(d coreMap w, d coreMap w)`. -/
theorem st_pull_inner {I : ConstructionInput} {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K)
    (F : Fam) (q : CoreCover I.P I.AH) (w : E7) :
    Assembly.formInner (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) S.φ) q) w w =
      Assembly.formInner (atPoint S.φ (coreMap I F q)) (mfderiv 𝓘₇ 𝓘₇ (coreMap I F) q w)
        (mfderiv 𝓘₇ 𝓘₇ (coreMap I F) q w) := by
  have hdl := (coreMap_localDiffeo I F) q
  let B : E7 ≃L[ℝ] E7 := hdl.mfderivToContinuousLinearEquiv (by simp)
  have hB : ∀ u, B u = mfderiv 𝓘₇ 𝓘₇ (coreMap I F) q u := fun u => rfl
  have hpb : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) S.φ) q =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint S.φ (coreMap I F q)) := by
    ext v
    have := TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₇) (coreMap I F) S.φ q v
    refine this.trans ?_
    rfl
  have hp : IsPositive (atPoint S.φ (coreMap I F q)) := S.positive _
  rw [hpb, Assembly.formInner_pullAlt hp B w w, hB]

/-- the chain rule through a local lift, and surjectivity of `dℓ`. -/
theorem st_chain (I : ConstructionInput) (F : Fam) (q : CoreCover I.P I.AH)
    (U : Set (CoreCover I.P I.AH)) (ℓ : CoreCover I.P I.AH → BulkCover I.D)
    (hU : IsOpen U) (hqU : q ∈ U) (hℓ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ ℓ U)
    (hν : ∀ q' ∈ U, I.P.R < I.P.gs * I.AH.r q'.1.2 ∧ I.N.ν F q' = Quotient.mk _ (ℓ q'))
    (p : BulkCover I.D) (hlq : ℓ q = p) (v : E7) :
    ∃ w : E7, mfderiv 𝓘₇ 𝓘₇ ℓ q w = v ∧
      mfderiv 𝓘₇ 𝓘₇ (coreMap I F) q w = mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v := by
  subst hlq
  have heq : coreMap I F =ᶠ[nhds q] bulkMap I ∘ ℓ := by
    filter_upwards [hU.mem_nhds hqU] with q' hq'
    exact coreMap_bulkMap I F q' (ℓ q') (hν q' hq').1 (hν q' hq').2
  have hℓd : MDifferentiableAt 𝓘₇ 𝓘₇ ℓ q :=
    ((hℓ.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))
  have hbd : MDifferentiableAt 𝓘₇ 𝓘₇ (bulkMap I) (ℓ q) :=
    ((bulkMap_smooth I) _).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘₇ 𝓘₇ (coreMap I F) q =
      (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) (ℓ q)).comp (mfderiv 𝓘₇ 𝓘₇ ℓ q) := by
    rw [heq.mfderiv_eq]
    exact mfderiv_comp q hbd hℓd
  have hdc := (coreMap_localDiffeo I F) q
  let Cq : E7 ≃L[ℝ] E7 := hdc.mfderivToContinuousLinearEquiv (by simp)
  have hCq : ∀ u, Cq u = mfderiv 𝓘₇ 𝓘₇ (coreMap I F) q u := fun u => rfl
  have hdb := (bulkMap_localDiffeo I) (ℓ q)
  let Bq : E7 ≃L[ℝ] E7 := hdb.mfderivToContinuousLinearEquiv (by simp)
  have hBq : ∀ u, Bq u = mfderiv 𝓘₇ 𝓘₇ (bulkMap I) (ℓ q) u := fun u => rfl
  refine ⟨Cq.symm (Bq v), ?_, ?_⟩
  · have e : Bq (mfderiv 𝓘₇ 𝓘₇ ℓ q (Cq.symm (Bq v))) = Cq (Cq.symm (Bq v)) := by
      rw [hBq, hCq, hcomp]; rfl
    have h1 : Bq (mfderiv 𝓘₇ 𝓘₇ ℓ q (Cq.symm (Bq v))) = Bq v := by
      rw [e, Cq.apply_symm_apply]
    exact Bq.injective h1
  · rw [← hCq, Cq.apply_symm_apply, hBq]

theorem st_inner_congr {I : ConstructionInput} {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K)
    {x y : I.sevenManifold.M} (h : x = y) {a b : E7} (hab : a = b) :
    Assembly.formInner (atPoint S.φ x) a a = Assembly.formInner (atPoint S.φ y) b b := by
  subst h; subst hab; rfl

theorem st_core (I : ConstructionInput) (K : ℝ → ℝ) (S : ApproxSolution I (l4Inputs I) K) (C : ℝ)
    (hC : 1 ≤ C)
    (hap : ∀ (F : Fam) (q : CoreCover I.P I.AH), I.P.gs * I.AH.r q.1.2 ≤ 2 * Scales.rc I.P → ∀ w : E7,
      (1 / 2) * Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w ≤
        Assembly.formInner (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) S.φ) q) w w ∧
      Assembly.formInner (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) S.φ) q) w w ≤
        2 * Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w)
    (hpc : ∀ (F : Fam) (q : CoreCover I.P I.AH)
      (U : Set (CoreCover I.P I.AH)) (ℓ : CoreCover I.P I.AH → BulkCover I.D),
      IsOpen U → q ∈ U → ContMDiffOn 𝓘₇ 𝓘₇ ∞ ℓ U →
      (∀ q' ∈ U, I.N.ν F q' = Quotient.mk _ (ℓ q')) →
      min (2 * I.P.R) (I.P.LT / 16) ≤ I.P.gs * I.AH.r q.1.2 →
      I.P.gs * I.AH.r q.1.2 ≤ 2 * Scales.rc I.P → ∀ w : E7,
        C⁻¹ * coframeSq (ℓ q) (mfderiv 𝓘₇ 𝓘₇ ℓ q w) ≤
          Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w ∧
        Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w ≤
          C * coframeSq (ℓ q) (mfderiv 𝓘₇ 𝓘₇ ℓ q w))
    (hr1 : I.P.r1 = 2 * Scales.rc I.P) (p : BulkCover I.D)
    (h1 : min (2 * I.P.R) (I.P.LT / 16) ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p))
    (h2 : rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) < 2 * Scales.rc I.P) (v : E7) :
    (2 * C)⁻¹ * coframeSq p v ≤ Assembly.formInner (atPoint S.φ (bulkMap I p))
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v) ∧
      Assembly.formInner (atPoint S.φ (bulkMap I p))
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v) ≤ 2 * C * coframeSq p v := by
  have hbr : rBulk I.D (Quotient.mk _ p) = rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) := rfl
  obtain ⟨F, q, hq, hν⟩ := I.N.ν_surj (Quotient.mk _ p) (by rw [hbr, hr1]; exact h2)
  have hrad : I.P.gs * I.AH.r q.1.2 = rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) := by
    rw [← hbr, ← hν]; exact (I.N.ν_radius F q hq).symm
  obtain ⟨U, ℓ, hU, hqU, hℓ, hlq, hUν⟩ := st_lift I F q p hq hν
  obtain ⟨w, hw1, hw2⟩ := st_chain I F q U ℓ hU hqU hℓ hUν p hlq v
  have hcm : coreMap I F q = bulkMap I p := by
    rw [← hlq]; exact coreMap_bulkMap I F q (ℓ q) hq (hUν q hqU).2
  have hband : I.P.gs * I.AH.r q.1.2 ≤ 2 * Scales.rc I.P := by rw [hrad]; exact h2.le
  obtain ⟨hl, hu⟩ := hpc F q U ℓ hU hqU hℓ (fun q' hq' => (hUν q' hq').2) (hrad ▸ h1) hband w
  obtain ⟨ha1, ha2⟩ := hap F q hband w
  have hkey : Assembly.formInner (atPoint S.φ (bulkMap I p)) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v)
      (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v) =
      Assembly.formInner (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) S.φ) q) w w := by
    exact (st_inner_congr S hcm hw2).symm.trans (st_pull_inner S F q w).symm
  rw [hkey]
  have hcf : coframeSq (ℓ q) (mfderiv 𝓘₇ 𝓘₇ ℓ q w) = coframeSq p v := by
    subst hlq; rw [hw1]
  rw [hcf] at hl hu
  have hCpos : 0 < C := by linarith
  have hcf0 : 0 ≤ coframeSq p v := by unfold coframeSq; positivity
  constructor
  · calc (2 * C)⁻¹ * coframeSq p v = (1 / 2) * (C⁻¹ * coframeSq p v) := by
          rw [mul_inv]; ring
      _ ≤ (1 / 2) * Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w := by linarith
      _ ≤ _ := ha1
  · calc _ ≤ 2 * Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w := ha2
      _ ≤ 2 * (C * coframeSq p v) := by linarith
      _ = 2 * C * coframeSq p v := by ring

/-- two-sided version of `dbf_algebra`. -/
theorem st_algebra (δ : ℝ) (hδ : ∀ w η : Existence.Alt 3, IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ v : E7, (1 / 2) * Assembly.formInner w v v ≤ Assembly.formInner (w + η) v v ∧
        Assembly.formInner (w + η) v v ≤ 2 * Assembly.formInner w v v)
    (c : Fin 4 → ℝ) (hc : ∑ F, |c F - 1| * ‖Vs F‖ ≤ δ) :
    IsPositive (stdForm c) ∧ ∀ v : E7, (1 / 2) * ‖v‖ ^ 2 ≤ Assembly.formInner (stdForm c) v v ∧
      Assembly.formInner (stdForm c) v v ≤ 2 * ‖v‖ ^ 2 := by
  set η : Existence.Alt 3 := ∑ F, (c F - 1) • Vs F with hη
  have hnorm : formNorm stdPhi η ≤ δ := by
    have h1 := formNorm_eq (k := 3) (ContinuousLinearEquiv.refl ℝ E7) η
    have h2 : pullAlt (((ContinuousLinearEquiv.refl ℝ E7 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) stdPhi = stdPhi :=
      pullAlt_id stdPhi
    rw [h2] at h1
    rw [h1]
    have h3 : pullAlt ((((ContinuousLinearEquiv.refl ℝ E7).symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7) η = η :=
      pullAlt_id η
    rw [h3]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun F _ ↦ ?_) hc
    rw [norm_smul, Real.norm_eq_abs]
  obtain ⟨hp, hle⟩ := hδ stdPhi η Assembly.isPositive_stdPhi hnorm
  have hsf : stdForm c = stdPhi + η := rfl
  rw [hsf]
  refine ⟨hp, fun v ↦ ?_⟩
  have := Assembly.formInner_frame (ContinuousLinearEquiv.refl ℝ E7) v v
  have h2 : pullAlt (((ContinuousLinearEquiv.refl ℝ E7 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) stdPhi = stdPhi :=
    pullAlt_id stdPhi
  rw [h2] at this
  have h4 : Assembly.formInner stdPhi v v = ‖v‖ ^ 2 := by rw [this]; simp
  have := hle v
  rw [h4] at this
  exact this

/-- two-sided speed bound on `{r_min ≥ 2 r_c}` for `c` close to `1`. -/
theorem st_edge {I : ConstructionInput} {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K) (δ : ℝ)
    (hδ : ∀ w η : Existence.Alt 3, IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ v : E7, (1 / 2) * Assembly.formInner w v v ≤ Assembly.formInner (w + η) v v ∧
        Assembly.formInner (w + η) v v ≤ 2 * Assembly.formInner w v v)
    (p : BulkCover I.D) (hp : 2 * Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p))
    (hc : ∑ F, |cvec I.P (bulkProj I.D p) F - 1| * ‖Vs F‖ ≤ δ) (v : E7) :
    (1 / 2) * coframeSq p v ≤ Assembly.formInner (atPoint S.φ (bulkMap I p)) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v)
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v) ∧
    Assembly.formInner (atPoint S.φ (bulkMap I p)) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v)
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v) ≤ 2 * coframeSq p v := by
  obtain ⟨hpos, hle⟩ := st_algebra δ hδ _ hc
  have hdl := (bulkMap_localDiffeo I) p
  let B : E7 ≃L[ℝ] E7 := hdl.mfderivToContinuousLinearEquiv (by simp)
  have hB : ∀ u, B u = mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p u := fun u => rfl
  have hpb : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) p =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint S.φ (bulkMap I p)) := by
    ext w
    have := TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₇) (bulkMap I) S.φ p w
    refine this.trans ?_
    rfl
  have hbe : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) p = atPoint (phiAdd I) p := S.bulk_eq p hp
  obtain ⟨C, hC⟩ := bt_cofr_iso I p
  have hφ : atPoint (phiAdd I) p = pullAlt (C : E7 →L[ℝ] E7) (stdForm (cvec I.P (bulkProj I.D p))) := by
    rw [bt_phiAdd_std, hC]
  have hpos0 : IsPositive (atPoint S.φ (bulkMap I p)) := S.positive _
  have e1 : Assembly.formInner (atPoint S.φ (bulkMap I p)) (B v) (B v) =
      Assembly.formInner (pullAlt (B : E7 →L[ℝ] E7) (atPoint S.φ (bulkMap I p))) v v :=
    (Assembly.formInner_pullAlt hpos0 B v v).symm
  rw [← hB v, e1, ← hpb, hbe, hφ, Assembly.formInner_pullAlt hpos C v v]
  have hco : ∀ a, E7.coord a (C v) = covAlt I p a ![v] := fun a => by
    have : (C v) = cofr I p v := by rw [← hC]; rfl
    rw [this]; exact coord_cofr I p a v
  have hnorm : ‖C v‖ ^ 2 = coframeSq p v := by
    rw [E7.norm_sq_eq, Fin.sum_univ_succ]
    simp only [hco, covAlt, Fin.cases_zero, Fin.cases_succ, coframeSq]
    simp only [sq]
  rw [← hnorm]
  exact hle (C v)

theorem st_xlog_tendsto (C : ℝ) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun k ↦ C * ε k * Real.log (1 / ε k)) atTop (nhds 0) := by
  have h1 : Tendsto (fun k ↦ -C * (ε k * Real.log (ε k))) atTop (nhds (-C * (0 * Real.log 0))) :=
    (((Real.continuous_mul_log.tendsto 0).comp hε).const_mul (-C))
  simp only [zero_mul, mul_zero] at h1
  refine h1.congr (fun k ↦ ?_)
  rw [one_div, Real.log_inv]
  ring

end ShellBoundsDiamAux2
end Approx
end EinsteinSmallDiameter
