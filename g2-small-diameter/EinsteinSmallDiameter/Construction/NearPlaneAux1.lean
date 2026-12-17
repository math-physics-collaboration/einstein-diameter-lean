import EinsteinSmallDiameter.Construction.Prequantum
import TauCeti.Geometry.Manifold.Topology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import EinsteinSmallDiameter.Construction.NearPlaneAux1b
import EinsteinSmallDiameter.Construction.NearPlaneAux1bDiv
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive

/-!
# Uniqueness of prequantum bundles: decomposition

`prequantum_unique'` (the statement of `NearPlane.prequantum_unique`) is proved from three lemmas:
* `pu_exists_local` (local existence of connection-preserving bundle maps, Poincaré lemma on a chart ball),
* `pu_unique_local` (two such maps over a preconnected open set differ by a constant rotation),
* `pu_glue` (a purely topological statement: a family of local solutions which is a torsor under the discrete
  group `ℝ/2πℤ` over a simply connected, locally path-connected base has a global section; the covering
  space of germs and `IsCoveringMap.existsUnique_continuousMap_lifts`, no manifold structure involved).
-/

open scoped ContDiff Manifold
open Topology
open EinsteinSmallDiameter.Construction.NearPlaneAux1bDiv

namespace EinsteinSmallDiameter.Construction.NearPlaneAux

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {F : TauCeti.SmoothForm IB B ℝ 2} {gs : ℝ} {EP HP : Type} [NormedAddCommGroup EP]
    [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}

/-- Pullback of a smooth `1`-form evaluated on one vector. -/
theorem mpb_one {M M' : Type} {E E' H H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-- **A connection-preserving bundle map over `U`** from `D₁` to `D₂`: smooth on `proj⁻¹ U`, fibre preserving,
circle equivariant, with `Ψ^*θ₂ = θ₁` there. -/
def PuLocalIso (D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP) (U : Set B)
    (Ψ : D₁.P → D₂.P) : Prop :=
  IsOpen U ∧
  ContMDiffOn IP IP ∞ Ψ (D₁.proj ⁻¹' U) ∧
  (∀ p ∈ D₁.proj ⁻¹' U, D₂.proj (Ψ p) = D₁.proj p) ∧
  (∀ t, ∀ p ∈ D₁.proj ⁻¹' U, Ψ (D₁.rot t p) = D₂.rot t (Ψ p)) ∧
  (∀ p ∈ D₁.proj ⁻¹' U, ∀ v : TangentSpace IP p,
    D₂.θ.val (Ψ p) ![mfderiv IP IP Ψ p v] = D₁.θ.val p ![v])

theorem pu_restrict {D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP} {U V : Set B} {Ψ : D₁.P → D₂.P}
    (hVU : V ⊆ U) (hV : IsOpen V) (h : PuLocalIso D₁ D₂ U Ψ) : PuLocalIso D₁ D₂ V Ψ := by
  obtain ⟨-, h1, h2, h3, h4⟩ := h
  have hs : D₁.proj ⁻¹' V ⊆ D₁.proj ⁻¹' U := Set.preimage_mono hVU
  exact ⟨hV, h1.mono hs, fun p hp => h2 p (hs hp), fun t p hp => h3 t p (hs hp),
    fun p hp => h4 p (hs hp)⟩

/-- Rotating the target by a constant keeps a local isomorphism a local isomorphism
(`rot_c` is smooth, commutes with `rot_t`, and preserves `θ₂`: `θ_rot`). -/
theorem pu_rot {D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP} {U : Set B} {Ψ : D₁.P → D₂.P}
    (h : PuLocalIso D₁ D₂ U Ψ) (c : ℝ) :
    PuLocalIso D₁ D₂ U (fun p => D₂.rot c (Ψ p)) := by
  obtain ⟨hU, h1, h2, h3, h4⟩ := h
  have hopen : IsOpen (D₁.proj ⁻¹' U) := hU.preimage D₁.proj_smooth.continuous
  refine ⟨hU, (D₂.rot_smooth c).comp_contMDiffOn h1, fun p hp => ?_, fun t p hp => ?_, fun p hp v => ?_⟩
  · rw [D₂.proj_rot, h2 p hp]
  · simp only
    rw [h3 t p hp, ← D₂.rot_add, ← D₂.rot_add, add_comm]
  · have hΨ : MDifferentiableAt IP IP Ψ p :=
      ((h1.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp))
    have hr : MDifferentiableAt IP IP (D₂.rot c) (Ψ p) :=
      ((D₂.rot_smooth c) (Ψ p)).mdifferentiableAt (by simp)
    have hcomp : mfderiv IP IP (fun p => D₂.rot c (Ψ p)) p v =
        mfderiv IP IP (D₂.rot c) (Ψ p) (mfderiv IP IP Ψ p v) := by
      have := mfderiv_comp (I := IP) (I' := IP) (I'' := IP) p hr hΨ
      exact congrArg (fun L => L v) this
    rw [hcomp]
    have hrot := congrArg (fun φ : TauCeti.SmoothForm IP D₂.P ℝ 1 => φ.val (Ψ p) ![mfderiv IP IP Ψ p v])
      (D₂.θ_rot c)
    simp only [mpb_one] at hrot
    rw [hrot]
    exact h4 p hp v

/-- **Local existence from a primitive.** If `s₁, s₂` are local sections of `D₁, D₂` over the open set `N` and `g` is a
smooth function on `N` with `g_s dg = s₁^*θ₁ - s₂^*θ₂`, then `Ψ(rot_t (s₁ x)) = rot_{t + g x} (s₂ x)` is a connection
preserving bundle map over `N` (well defined by `rot_free`; smooth by the division lemma `div_local`; the connection
identity from `θ_rotcomp`). -/
theorem pu_exists_of_primitive [CompleteSpace EP] [IP.Boundaryless] (hgs : gs ≠ 0)
    (D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP) {N : Set B} (hN : IsOpen N)
    {s₁ : B → D₁.P} {s₂ : B → D₂.P} {g : B → ℝ}
    (hs₁ : ContMDiffOn IB IP ∞ s₁ N) (hs₂ : ContMDiffOn IB IP ∞ s₂ N)
    (hp₁ : ∀ x ∈ N, D₁.proj (s₁ x) = x) (hp₂ : ∀ x ∈ N, D₂.proj (s₂ x) = x)
    (hg : ContMDiffOn IB 𝓘(ℝ, ℝ) ∞ g N)
    (hdg : ∀ x ∈ N, ∀ w : TangentSpace IB x,
      (show ℝ from mfderiv IB 𝓘(ℝ, ℝ) g x w) * gs =
        D₁.θ.val (s₁ x) ![mfderiv IB IP s₁ x w] - D₂.θ.val (s₂ x) ![mfderiv IB IP s₂ x w]) :
    ∃ Ψ : D₁.P → D₂.P, PuLocalIso D₁ D₂ N Ψ := by
  classical
  let σ : B → D₂.P := fun x => D₂.rot (g x) (s₂ x)
  have hT : ∀ p : D₁.P, D₁.proj p ∈ N → ∃ t, p = D₁.rot t (s₁ (D₁.proj p)) := fun p hp =>
    D₁.fibre_orbit (s₁ _) p (by rw [hp₁ _ hp])
  let Ψ : D₁.P → D₂.P := fun p =>
    if h : D₁.proj p ∈ N then D₂.rot (Classical.choose (hT p h)) (σ (D₁.proj p))
    else Classical.choose (D₂.proj_surjective (D₁.proj p))
  have hspec : ∀ p : D₁.P, D₁.proj p ∈ N → ∀ t, p = D₁.rot t (s₁ (D₁.proj p)) →
      Ψ p = D₂.rot t (σ (D₁.proj p)) := by
    intro p hp t ht
    simp only [Ψ, dif_pos hp]
    have h1 := Classical.choose_spec (hT p hp)
    obtain ⟨n, hn⟩ := rot_eq_iff D₁ (x := t) (t := Classical.choose (hT p hp)) (q := s₁ (D₁.proj p))
      (ht.symm.trans h1)
    rw [hn, D₂.rot_add, rot_int' D₂]
  have hσproj : ∀ x ∈ N, D₂.proj (σ x) = x := fun x hx => by
    simp only [σ, D₂.proj_rot]; exact hp₂ x hx
  have hprojΨ : ∀ p : D₁.P, D₁.proj p ∈ N → D₂.proj (Ψ p) = D₁.proj p := by
    intro p hp
    obtain ⟨t, ht⟩ := hT p hp
    rw [hspec p hp t ht, D₂.proj_rot, hσproj _ hp]
  have hequiv : ∀ (r : ℝ) (p : D₁.P), D₁.proj p ∈ N → Ψ (D₁.rot r p) = D₂.rot r (Ψ p) := by
    intro r p hp
    obtain ⟨t, ht⟩ := hT p hp
    have hpr : D₁.proj (D₁.rot r p) = D₁.proj p := D₁.proj_rot r p
    have hpr' : D₁.proj (D₁.rot r p) ∈ N := by rw [hpr]; exact hp
    have h1 : D₁.rot r p = D₁.rot (r + t) (s₁ (D₁.proj (D₁.rot r p))) := by
      rw [hpr, D₁.rot_add, ← ht]
    rw [hspec _ hpr' _ h1, hspec p hp t ht, hpr]
    exact D₂.rot_add r t _
  have hS : IsOpen (D₁.proj ⁻¹' N) := hN.preimage D₁.proj_smooth.continuous
  have ha₁ : ContMDiffOn IP IP ∞ (fun p => s₁ (D₁.proj p)) (D₁.proj ⁻¹' N) :=
    hs₁.comp D₁.proj_smooth.contMDiffOn (fun p hp => hp)
  have hσ : ContMDiffOn IB IP ∞ σ N := D₂.rot_smooth_joint.comp_contMDiffOn (hg.prodMk hs₂)
  have hσp : ContMDiffOn IP IP ∞ (fun p => σ (D₁.proj p)) (D₁.proj ⁻¹' N) :=
    hσ.comp D₁.proj_smooth.contMDiffOn (fun p hp => hp)
  have hloc : ∀ p ∈ D₁.proj ⁻¹' N, ∃ V : Set D₁.P, IsOpen V ∧ p ∈ V ∧ V ⊆ D₁.proj ⁻¹' N ∧
      ∃ τ : D₁.P → ℝ, (∀ q ∈ V, q = D₁.rot (τ q) (s₁ (D₁.proj q))) ∧
        ContMDiffOn IP 𝓘(ℝ, ℝ) ∞ τ V := by
    intro p hp
    exact div_local D₁ hgs hS ha₁ contMDiffOn_id (fun q hq => (hp₁ _ hq).symm ▸ rfl) hp
  have hΨV : ∀ (V : Set D₁.P) (τ : D₁.P → ℝ), V ⊆ D₁.proj ⁻¹' N → (∀ q ∈ V, q = D₁.rot (τ q) (s₁ (D₁.proj q))) →
      ∀ q ∈ V, Ψ q = D₂.rot (τ q) (σ (D₁.proj q)) := fun V τ hV hτ q hq =>
    hspec q (hV hq) _ (hτ q hq)
  refine ⟨Ψ, hN, ?_, fun p hp => hprojΨ p hp, fun r p hp => hequiv r p hp, ?_⟩
  · refine contMDiffOn_of_locally_contMDiffOn fun p hp => ?_
    obtain ⟨V, hVo, hpV, hVS, τ, hτ, hτs⟩ := hloc p hp
    refine ⟨V, hVo, hpV, ?_⟩
    have h1 : ContMDiffOn IP IP ∞ (fun q => D₂.rot (τ q) (σ (D₁.proj q))) V :=
      D₂.rot_smooth_joint.comp_contMDiffOn (hτs.prodMk (hσp.mono hVS))
    exact (h1.congr (hΨV V τ hVS hτ)).mono Set.inter_subset_right
  · intro p hp v
    obtain ⟨V, hVo, hpV, hVS, τ, hτ, hτs⟩ := hloc p hp
    have hτp : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞ τ p := (hτs p hpV).contMDiffAt (hVo.mem_nhds hpV)
    have hx : D₁.proj p ∈ N := hp
    have hΨeq : Ψ =ᶠ[𝓝 p] fun q => D₂.rot (τ q) (σ (D₁.proj q)) := by
      filter_upwards [hVo.mem_nhds hpV] with q hq using hΨV V τ hVS hτ q hq
    have hΨp : Ψ p = D₂.rot (τ p) (σ (D₁.proj p)) := hΨV V τ hVS hτ p hpV
    have hpp : p = D₁.rot (τ p) (s₁ (D₁.proj p)) := hτ p hpV
    have hpd : MDifferentiableAt IP IB D₁.proj p := D₁.proj_smooth.contMDiffAt.mdifferentiableAt (by simp)
    set w : TangentSpace IB (D₁.proj p) := mfderiv IP IB D₁.proj p v with hw
    have hs₁at : ContMDiffAt IB IP ∞ s₁ (D₁.proj p) := hs₁.contMDiffAt (hN.mem_nhds hx)
    have hs₂at : ContMDiffAt IB IP ∞ s₂ (D₁.proj p) := hs₂.contMDiffAt (hN.mem_nhds hx)
    have hgat : ContMDiffAt IB 𝓘(ℝ, ℝ) ∞ g (D₁.proj p) := hg.contMDiffAt (hN.mem_nhds hx)
    have hσat : ContMDiffAt IB IP ∞ σ (D₁.proj p) := hσ.contMDiffAt (hN.mem_nhds hx)
    -- chain rules
    have hch₁ : @Eq EP (mfderiv IP IP (fun q => s₁ (D₁.proj q)) p v)
        (mfderiv IB IP s₁ (D₁.proj p) w) := by
      have := mfderiv_comp (I := IP) (I' := IB) (I'' := IP) p (hs₁at.mdifferentiableAt (by simp)) hpd
      exact congrArg (fun L => L v) this
    have hch₂ : @Eq EP (mfderiv IP IP (fun q => σ (D₁.proj q)) p v)
        (mfderiv IB IP σ (D₁.proj p) w) := by
      have := mfderiv_comp (I := IP) (I' := IB) (I'' := IP) p (hσat.mdifferentiableAt (by simp)) hpd
      exact congrArg (fun L => L v) this
    -- the `D₂` side
    have hA := θ_rotcomp D₂ (a := fun q => σ (D₁.proj q)) (τ := τ) (p := p)
      (hσp.contMDiffAt (hS.mem_nhds hp)) hτp v
    have hB := θ_rotcomp D₂ (a := s₂) (τ := g) (p := D₁.proj p) hs₂at hgat w
    have hΨmd : mfderiv IP IP Ψ p = mfderiv IP IP (fun m => D₂.rot (τ m) (σ (D₁.proj m))) p :=
      hΨeq.mfderiv_eq
    -- the `D₁` side
    have hC := θ_rotcomp D₁ (a := fun q => s₁ (D₁.proj q)) (τ := τ) (p := p)
      (ha₁.contMDiffAt (hS.mem_nhds hp)) hτp v
    have hidev : (fun m => D₁.rot (τ m) (s₁ (D₁.proj m))) =ᶠ[𝓝 p] id := by
      filter_upwards [hVo.mem_nhds hpV] with q hq using (hτ q hq).symm
    have hidmd : mfderiv IP IP (fun m => D₁.rot (τ m) (s₁ (D₁.proj m))) p = mfderiv IP IP id p :=
      hidev.mfderiv_eq
    have hdg' := hdg (D₁.proj p) hx w
    have key2 : @Eq ℝ (D₂.θ.val (σ (D₁.proj p)) ![mfderiv IB IP σ (D₁.proj p) w])
        (D₁.θ.val (s₁ (D₁.proj p)) ![mfderiv IB IP s₁ (D₁.proj p) w]) := by
      have hB' : @Eq ℝ (D₂.θ.val (σ (D₁.proj p)) ![mfderiv IB IP σ (D₁.proj p) w])
          ((show ℝ from mfderiv IB 𝓘(ℝ, ℝ) g (D₁.proj p) w) * gs +
            D₂.θ.val (s₂ (D₁.proj p)) ![mfderiv IB IP s₂ (D₁.proj p) w]) := hB
      rw [hB']
      linarith [hdg']
    have e1 := θ_congr D₂ hΨp (mfderiv IP IP Ψ p v)
    have e2 := congrArg (fun u : EP => D₂.θ.val (D₂.rot (τ p) (σ (D₁.proj p))) ![u])
      (congrArg (fun L => L v) hΨmd)
    have e4 := congrArg (fun u : EP => D₂.θ.val (σ (D₁.proj p)) ![u]) hch₂
    have e4' := congrArg (fun r : ℝ => (show ℝ from mfderiv IP 𝓘(ℝ, ℝ) τ p v) * gs + r) e4
    have f1 := θ_congr D₁ hpp v
    have f2v : @Eq EP (mfderiv IP IP (fun m => D₁.rot (τ m) (s₁ (D₁.proj m))) p v) v := by
      rw [hidmd, mfderiv_id]; rfl
    have f2 := congrArg (fun u : EP => D₁.θ.val (D₁.rot (τ p) (s₁ (D₁.proj p))) ![u]) f2v
    have f4 := congrArg (fun u : EP => D₁.θ.val (s₁ (D₁.proj p)) ![u]) hch₁
    have f4' := congrArg (fun r : ℝ => (show ℝ from mfderiv IP 𝓘(ℝ, ℝ) τ p v) * gs + r) f4
    have L1 : @Eq ℝ (D₂.θ.val (Ψ p) ![mfderiv IP IP Ψ p v])
        ((show ℝ from mfderiv IP 𝓘(ℝ, ℝ) τ p v) * gs +
          D₁.θ.val (s₁ (D₁.proj p)) ![mfderiv IB IP s₁ (D₁.proj p) w]) :=
      e1.trans (e2.trans (hA.trans (e4'.trans (congrArg (fun r : ℝ =>
        (show ℝ from mfderiv IP 𝓘(ℝ, ℝ) τ p v) * gs + r) key2))))
    have L2 : @Eq ℝ (D₁.θ.val p ![v])
        ((show ℝ from mfderiv IP 𝓘(ℝ, ℝ) τ p v) * gs +
          D₁.θ.val (s₁ (D₁.proj p)) ![mfderiv IB IP s₁ (D₁.proj p) w]) :=
      f1.trans (f2.symm.trans (hC.trans f4'))
    exact L1.trans L2.symm

/-- A chart-domain open subset is Hausdorff. -/
theorem pu_t2_of_chart_source (b : B) (W : TopologicalSpace.Opens B)
    (hW : (W : Set B) ⊆ (extChartAt IB b).source) : T2Space W := by
  refine T2Space.of_injective_continuous (f := fun w : W => extChartAt IB b w.1) ?_ ?_
  · intro w w' h
    exact Subtype.ext ((extChartAt IB b).injOn (hW w.2) (hW w'.2) h)
  · exact (continuousOn_extChartAt (I := IB) b).comp_continuous continuous_subtype_val
      (fun w => hW w.2)

/-- The difference of the pulled back connection forms `s₁^*θ₁ - s₂^*θ₂` on an open set `W` over which both sections
exist is closed (`d s_i^*θ_i = s_i^* proj_i^* F = F|_W`). -/
theorem pu_closed_diff [FiniteDimensional ℝ EB]
    (D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP) (W : TopologicalSpace.Opens B)
    {s₁ : B → D₁.P} {s₂ : B → D₂.P}
    (hs₁ : ContMDiff IB IP ∞ (s₁ ∘ (Subtype.val : W → B)))
    (hs₂ : ContMDiff IB IP ∞ (s₂ ∘ (Subtype.val : W → B)))
    (hp₁ : ∀ x : W, D₁.proj (s₁ x) = x) (hp₂ : ∀ x : W, D₂.proj (s₂ x) = x) :
    TauCeti.mextDerivₗ IB 1 (TauCeti.SmoothForm.mpullback _ hs₁ D₁.θ - TauCeti.SmoothForm.mpullback _ hs₂ D₂.θ) = 0 := by
  have h1 : ∀ (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) (s : B → D.P)
      (hs : ContMDiff IB IP ∞ (s ∘ (Subtype.val : W → B))) (hp : ∀ x : W, D.proj (s x) = x),
      TauCeti.mextDerivₗ IB 1 (TauCeti.SmoothForm.mpullback _ hs D.θ) =
        TauCeti.SmoothForm.mpullback (Subtype.val : W → B) contMDiff_subtypeVal F := by
    intro D s hs hp
    rw [TauCeti.SmoothForm.mextDerivₗ_mpullback, D.dθ, TauCeti.SmoothForm.mpullback_mpullback]
    exact TauCeti.SmoothForm.mpullback_congr _ _ (funext fun x => hp x) F
  rw [map_sub, h1 D₁ s₁ hs₁ hp₁, h1 D₂ s₂ hs₂ hp₂, sub_self]

/-- **A local primitive of `s₁^*θ₁ - s₂^*θ₂`** (the Poincaré lemma). Every point `b` of `B` has an open
preconnected neighbourhood `N` with smooth sections `s₁, s₂` of `D₁, D₂` over `N` and a smooth function `g` on `N` with
`g_s dg = s₁^*θ₁ - s₂^*θ₂` (as 1-forms on `N`).

Proof plan: `d(s_i^*θ_i) = s_i^* dθ_i = s_i^* proj^* F = F` on the domain of `s_i`, so the difference is a closed 1-form
near `b`; cut it off by a bump function (so that it is a global smooth form, the sections only being smooth on the
domain) and apply `TauCeti.exists_mextDeriv_eq_nhds` (needs `[FiniteDimensional ℝ EB]` and `[T2Space]`: apply it on a
chart ball, `B` itself not being known Hausdorff); then divide the primitive by `g_s`, and take `N` a small chart ball
(convex image, hence preconnected). -/
theorem pu_poincare [FiniteDimensional ℝ EB] (hgs : gs ≠ 0)
    (D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP) (b : B) :
    ∃ N : Set B, IsOpen N ∧ b ∈ N ∧ IsPreconnected N ∧ ∃ (s₁ : B → D₁.P) (s₂ : B → D₂.P) (g : B → ℝ),
      ContMDiffOn IB IP ∞ s₁ N ∧ ContMDiffOn IB IP ∞ s₂ N ∧
      (∀ x ∈ N, D₁.proj (s₁ x) = x) ∧ (∀ x ∈ N, D₂.proj (s₂ x) = x) ∧
      ContMDiffOn IB 𝓘(ℝ, ℝ) ∞ g N ∧
      ∀ x ∈ N, ∀ w : TangentSpace IB x,
        (show ℝ from mfderiv IB 𝓘(ℝ, ℝ) g x w) * gs =
          D₁.θ.val (s₁ x) ![mfderiv IB IP s₁ x w] - D₂.θ.val (s₂ x) ![mfderiv IB IP s₂ x w] := by
  classical
  haveI hlp : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  obtain ⟨N₁, hN₁, s₁, hs₁, hp₁⟩ := D₁.local_section b
  obtain ⟨N₂, hN₂, s₂, hs₂, hp₂⟩ := D₂.local_section b
  let Wset : Set B := interior N₁ ∩ interior N₂ ∩ (extChartAt IB b).source
  have hWo : IsOpen Wset :=
    (isOpen_interior.inter isOpen_interior).inter (isOpen_extChartAt_source b)
  have hbW : b ∈ Wset := ⟨⟨mem_interior_iff_mem_nhds.mpr hN₁, mem_interior_iff_mem_nhds.mpr hN₂⟩,
    mem_extChartAt_source b⟩
  let W : TopologicalSpace.Opens B := ⟨Wset, hWo⟩
  haveI : T2Space W := pu_t2_of_chart_source b W (fun x hx => hx.2)
  have hW1 : ∀ x : W, x.1 ∈ N₁ := fun x => interior_subset x.2.1.1
  have hW2 : ∀ x : W, x.1 ∈ N₂ := fun x => interior_subset x.2.1.2
  have hs₁W : ContMDiff IB IP ∞ (s₁ ∘ (Subtype.val : W → B)) :=
    hs₁.comp_contMDiff contMDiff_subtypeVal hW1
  have hs₂W : ContMDiff IB IP ∞ (s₂ ∘ (Subtype.val : W → B)) :=
    hs₂.comp_contMDiff contMDiff_subtypeVal hW2
  have hp₁W : ∀ x : W, D₁.proj (s₁ x) = x := fun x => hp₁ x.1 (hW1 x)
  have hp₂W : ∀ x : W, D₂.proj (s₂ x) = x := fun x => hp₂ x.1 (hW2 x)
  have hclosed := pu_closed_diff D₁ D₂ W hs₁W hs₂W hp₁W hp₂W
  set α : TauCeti.SmoothForm IB W ℝ 1 :=
    TauCeti.SmoothForm.mpullback _ hs₁W D₁.θ - TauCeti.SmoothForm.mpullback _ hs₂W D₂.θ with hα
  set α' : TauCeti.SmoothForm IB W ℝ 1 := gs⁻¹ • α with hα'
  have hα'closed : TauCeti.mextDeriv α'.val = 0 := by
    have : TauCeti.mextDerivₗ IB 1 α' = 0 := by rw [hα', map_smul, hclosed, smul_zero]
    exact congrArg Subtype.val this
  obtain ⟨gt, hgt, U, hxU, hprim⟩ := TauCeti.exists_contMDiff_isPrimitiveOn (r := ⊤) (by simp)
    α'.isSmoothForm hα'closed (⟨b, hbW⟩ : W)
  have hV₁o : IsOpen (Subtype.val '' U) := hWo.isOpenMap_subtypeVal U hprim.isOpen
  have hbV₁ : b ∈ Subtype.val '' U := ⟨⟨b, hbW⟩, hxU, rfl⟩
  obtain ⟨N, ⟨hNo, hbN, hNpc⟩, hNsub⟩ :=
    (isOpen_isPathConnected_basis b).mem_iff.mp (hV₁o.mem_nhds hbV₁)
  have hNV : ∀ x ∈ N, x ∈ Subtype.val '' U := fun x hx => hNsub hx
  have hNW : ∀ x ∈ N, x ∈ (W : Set B) := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hNV x hx; exact y.2
  let g : B → ℝ := fun x => if h : x ∈ (W : Set B) then gt ⟨x, h⟩ else 0
  have hgW : (fun y : W => g y) = gt := funext fun y => dif_pos y.2
  refine ⟨N, hNo, hbN, hNpc.isConnected.isPreconnected, s₁, s₂, g,
    hs₁.mono (fun x hx => hW1 ⟨x, hNW x hx⟩), hs₂.mono (fun x hx => hW2 ⟨x, hNW x hx⟩),
    fun x hx => hp₁ x (hW1 ⟨x, hNW x hx⟩), fun x hx => hp₂ x (hW2 ⟨x, hNW x hx⟩), ?_, ?_⟩
  · intro x hx
    have hxW := hNW x hx
    have : ContMDiffAt IB 𝓘(ℝ, ℝ) ∞ g x := by
      rw [← contMDiffAt_subtype_iff (U := W) (x := ⟨x, hxW⟩)]
      rw [hgW]; exact (hgt _).of_le le_rfl
    exact this.contMDiffWithinAt
  · intro x hx w
    have hxW := hNW x hx
    let y : W := ⟨x, hxW⟩
    have hyU : y ∈ U := by
      obtain ⟨y', hy', hyx⟩ := hNV x hx
      have : y' = y := Subtype.ext hyx
      rwa [← this]
    have h1 := hprim.mextDeriv_eq y hyU
    have h2 := DFunLike.congr_fun h1 ![w]
    have h2' : @Eq ℝ (mfderiv IB 𝓘(ℝ, ℝ) gt y w) (α'.val y ![w]) :=
      (TauCeti.mextDeriv_ofFunction_apply gt y w).symm.trans h2
    have hA : @Eq ℝ (α.val y ![w])
        (D₁.θ.val (s₁ x) ![mfderiv IB IP s₁ x w] - D₂.θ.val (s₂ x) ![mfderiv IB IP s₂ x w]) := by
      have e1 := TauCeti.SmoothForm.mpullback_comp_subtypeVal_apply hs₁W D₁.θ y ![w]
      have e2 := TauCeti.SmoothForm.mpullback_comp_subtypeVal_apply hs₂W D₂.θ y ![w]
      show ((TauCeti.SmoothForm.mpullback _ hs₁W D₁.θ).val y - (TauCeti.SmoothForm.mpullback _ hs₂W D₂.θ).val y) ![w] = _
      rw [ContinuousAlternatingMap.sub_apply, e1, e2]
      have hv : ∀ (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) (s : B → D.P),
          (fun i : Fin 1 => mfderiv IB IP s (↑y : B) ((![w] : Fin 1 → TangentSpace IB x) i)) =
            ![mfderiv IB IP s x w] := by
        intro D s; funext i; fin_cases i; rfl
      exact congrArg₂ (fun a b : ℝ => a - b) (congrArg (D₁.θ.val (s₁ x)) (hv D₁ s₁))
        (congrArg (D₂.θ.val (s₂ x)) (hv D₂ s₂))
    have hg' : @Eq ℝ (mfderiv IB 𝓘(ℝ, ℝ) g x w) (mfderiv IB 𝓘(ℝ, ℝ) gt y w) := by
      have := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, ℝ)) (J := IB) (f := g) (x := y) w
      rw [show (g ∘ (Subtype.val : W → B)) = gt from hgW] at this
      exact this.symm
    have hα' : @Eq ℝ (α'.val y ![w]) (gs⁻¹ * α.val y ![w]) := by
      show (gs⁻¹ • α.val y) ![w] = _
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    refine (congrArg (fun r : ℝ => r * gs) hg').trans ?_
    refine (congrArg (fun r : ℝ => r * gs) h2').trans ?_
    refine (congrArg (fun r : ℝ => r * gs) hα').trans ?_
    refine (congrArg (fun r : ℝ => gs⁻¹ * r * gs) hA).trans ?_
    field_simp

/-- **Remark.** The two local lemmas below, and hence `prequantum_unique`, are FALSE for `gs = 0`
(then `θ = proj^* β` for a 1-form `β` on `B` with `dβ = F`, and e.g. `B = ℝ²`, `F = 0`, `θ₁ = 0`, `θ₂ = proj^* dx`
admit no `Ψ` with `Ψ^*θ₂ = θ₁`; also `Ψ' = rot_{c(proj p)} Ψ` is a solution for every function `c`). They get the
hypothesis `gs ≠ 0`, and `[CompleteSpace EP] [IP.Boundaryless]` (an implicit function theorem is needed for the smoothness
of the fibre coordinate) and `[FiniteDimensional ℝ EB]` (Poincaré lemma); all automatic for `IP = 𝓘(ℝ, E7)`, `IB = 𝓘(ℝ, E6)`.

**Lemma: local existence.** Every point of `B` has an open preconnected neighbourhood `U` over which
there is a connection-preserving bundle map `D₁ → D₂`.

Proof plan: a chart ball `U ∋ b` (a convex set in the model, preconnected) with local sections `s₁, s₂` of `D₁, D₂`
(`local_section`, shrink `U`); `α_i = s_i^*θ_i` satisfy `dα₁ = dα₂ = F|_U`, so `α₂ − α₁ = df` on `U` by the
Poincaré lemma (`TauCeti` `Poincare.lean`); put `Ψ(rot_t (s₁ x)) = rot_{t + f(x)/g_s} (s₂ x)` (`θ_i = g_s dt + α_i`
in the trivialisation `(x, t) ↦ rot_t (s_i x)`; fibre_orbit, rot_free for well-definedness; smoothness from the
local trivialisation being a diffeomorphism onto `proj⁻¹ U`, i.e. `IsLocalDiffeomorph` of `(x,t) ↦ rot_t (s x)`). -/
theorem pu_exists_local [CompleteSpace EP] [IP.Boundaryless] [FiniteDimensional ℝ EB] (hgs : gs ≠ 0)
    (D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP) (b : B) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ IsPreconnected U ∧ ∃ Ψ : D₁.P → D₂.P, PuLocalIso D₁ D₂ U Ψ := by
  obtain ⟨N, hN, hbN, hpc, s₁, s₂, g, hs₁, hs₂, hp₁, hp₂, hg, hdg⟩ := pu_poincare hgs D₁ D₂ b
  exact ⟨N, hN, hbN, hpc, pu_exists_of_primitive hgs D₁ D₂ hN hs₁ hs₂ hp₁ hp₂ hg hdg⟩

/-- Local step of `pu_unique_local`: near a point of `U`, `Ψ' = rot_c Ψ` on the fibres for one constant `c`
(division lemma `div_local` gives a smooth fibre coordinate, `dtau_zero` shows it is locally constant). -/
theorem pu_unique_step [CompleteSpace EP] [IP.Boundaryless] (hgs : gs ≠ 0)
    (D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP) {U : Set B} {Ψ Ψ' : D₁.P → D₂.P}
    (h : PuLocalIso D₁ D₂ U Ψ) (h' : PuLocalIso D₁ D₂ U Ψ') {x₀ : B} (hx₀ : x₀ ∈ U) :
    ∃ N : Set B, IsOpen N ∧ x₀ ∈ N ∧ N ⊆ U ∧ ∃ c : ℝ, ∀ x ∈ N, ∀ p : D₁.P, D₁.proj p = x →
      Ψ' p = D₂.rot c (Ψ p) := by
  obtain ⟨hU, h1, h2, h3, h4⟩ := h
  obtain ⟨-, h1', h2', h3', h4'⟩ := h'
  have hS : IsOpen (D₁.proj ⁻¹' U) := hU.preimage D₁.proj_smooth.continuous
  obtain ⟨N₀, hN₀, s, hs, hps⟩ := D₁.local_section x₀
  have hp₀ : s x₀ ∈ D₁.proj ⁻¹' U := by
    show D₁.proj (s x₀) ∈ U
    rw [hps x₀ (mem_of_mem_nhds hN₀)]; exact hx₀
  obtain ⟨V, hVo, hp₀V, hVS, τ, hτ, hτs⟩ := div_local D₂ hgs hS h1 h1'
    (fun p hp => by rw [h2 p hp, h2' p hp]) hp₀
  have hzero : ∀ p ∈ V, mfderiv IP 𝓘(ℝ, ℝ) τ p = 0 := by
    intro p hp
    refine dtau_zero D₂ hgs (b := Ψ') (h1.contMDiffAt (hS.mem_nhds (hVS hp)))
      ((hτs p hp).contMDiffAt (hVo.mem_nhds hp)) ?_ ?_
    · filter_upwards [hVo.mem_nhds hp] with m hm using hτ m hm
    · intro v
      rw [h4' p (hVS hp) v, h4 p (hVS hp) v]
  have hconst : τ =ᶠ[𝓝 (s x₀)] fun _ => τ (s x₀) :=
    (hτs.mdifferentiableOn (by simp)).eventuallyEq_const_of_mfderiv_eq_zero hVo hzero hp₀V
  have hs_cont : ContinuousAt s x₀ := hs.continuousOn.continuousAt hN₀
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ N₀ ∧ x ∈ U ∧ s x ∈ V ∧ τ (s x) = τ (s x₀) := by
    filter_upwards [hN₀, hU.mem_nhds hx₀, hs_cont.eventually (hVo.mem_nhds hp₀V),
      hs_cont.eventually hconst] with x h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨N, hNsub, hNo, hxN⟩ := eventually_nhds_iff.mp hev
  refine ⟨N, hNo, hxN, fun x hx => (hNsub x hx).2.1, τ (s x₀), fun x hx p hpx => ?_⟩
  obtain ⟨hxN₀, hxU, hxV, hxτ⟩ := hNsub x hx
  have hsU : s x ∈ D₁.proj ⁻¹' U := by
    show D₁.proj (s x) ∈ U
    rw [hps x hxN₀]; exact hxU
  obtain ⟨t, rfl⟩ := D₁.fibre_orbit (s x) p (by rw [hps x hxN₀, hpx])
  have e1 := h3' t (s x) hsU
  have e2 := h3 t (s x) hsU
  have e3 : Ψ' (s x) = D₂.rot (τ (s x₀)) (Ψ (s x)) := by rw [← hxτ]; exact hτ _ hxV
  rw [e1, e2, e3, ← D₂.rot_add, ← D₂.rot_add, add_comm]

/-- **Lemma: uniqueness over a preconnected open set.** Two connection-preserving bundle maps over a
preconnected open `U` differ by one constant rotation.

Proof plan: `Ψ' p = rot_{c(p)} (Ψ p)` (`fibre_orbit`); `c` is determined mod `2π` (`rot_free`), constant along
fibres (equivariance), locally smooth (local sections), and `dc = 0` by comparing `θ₂(Ψ' v) = θ₁(v) = θ₂(Ψ v)`
(`θ_generator`, `θ_rot`); so `c mod 2π` is locally constant on `U`, hence constant (`IsPreconnected`);
unwind the quotient. -/
theorem pu_unique_local [CompleteSpace EP] [IP.Boundaryless] (hgs : gs ≠ 0)
    (D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP) {U : Set B}
    (hc : IsPreconnected U) {Ψ Ψ' : D₁.P → D₂.P} (h : PuLocalIso D₁ D₂ U Ψ)
    (h' : PuLocalIso D₁ D₂ U Ψ') : ∃ c : ℝ, ∀ p ∈ D₁.proj ⁻¹' U, Ψ' p = D₂.rot c (Ψ p) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨xs, hxs⟩
  · exact ⟨0, fun p hp => absurd hp (by simp)⟩
  let K : B → Set ℝ := fun x => {c | ∀ p, D₁.proj p = x → Ψ' p = D₂.rot c (Ψ p)}
  have cos1 : ∀ x, ∀ c c', c ∈ K x → c' ∈ K x → ∃ n : ℤ, c' = c + 2 * Real.pi * n := by
    intro x c c' hcK hc'K
    obtain ⟨p, hp⟩ := D₁.proj_surjective x
    exact rot_eq_iff D₂ ((hc'K p hp).symm.trans (hcK p hp))
  have cos2 : ∀ x c (n : ℤ), c ∈ K x → c + 2 * Real.pi * n ∈ K x := by
    intro x c n hcK p hp
    rw [hcK p hp, D₂.rot_add, rot_int' D₂]
  have hL : ∀ x ∈ U, ∃ N : Set B, IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧ ∃ c, ∀ x' ∈ N, c ∈ K x' :=
    fun x hx => pu_unique_step hgs D₁ D₂ h h' hx
  obtain ⟨N₀, hN₀o, hxsN₀, hN₀U, c₀, hc₀⟩ := hL xs hxs
  let u : Set B := {x | ∃ N : Set B, IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧ ∀ x' ∈ N, c₀ ∈ K x'}
  let v : Set B := {x | ∃ N : Set B, IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧ ∀ x' ∈ N, c₀ ∉ K x'}
  have hu : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨N, hNo, hxN, hNU, hN⟩
    filter_upwards [hNo.mem_nhds hxN] with x' hx'
    exact ⟨N, hNo, hx', hNU, hN⟩
  have hv : IsOpen v := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨N, hNo, hxN, hNU, hN⟩
    filter_upwards [hNo.mem_nhds hxN] with x' hx'
    exact ⟨N, hNo, hx', hNU, hN⟩
  have hdis : Disjoint u v := by
    rw [Set.disjoint_left]
    rintro x ⟨N, hNo, hxN, hNU, hN⟩ ⟨N', hNo', hxN', hNU', hN'⟩
    exact hN' x hxN' (hN x hxN)
  have hsub : U ⊆ u ∪ v := by
    intro x hx
    obtain ⟨N, hNo, hxN, hNU, c, hcN⟩ := hL x hx
    by_cases hx0 : c₀ ∈ K x
    · left
      refine ⟨N, hNo, hxN, hNU, fun x' hx' => ?_⟩
      obtain ⟨n, hn⟩ := cos1 x c c₀ (hcN x hxN) hx0
      rw [hn]; exact cos2 x' c n (hcN x' hx')
    · right
      refine ⟨N, hNo, hxN, hNU, fun x' hx' hx'0 => hx0 ?_⟩
      obtain ⟨n, hn⟩ := cos1 x' c c₀ (hcN x' hx') hx'0
      rw [hn]; exact cos2 x c n (hcN x hxN)
  have hsu : (U ∩ u).Nonempty := ⟨xs, hxs, N₀, hN₀o, hxsN₀, hN₀U, hc₀⟩
  have hUu : U ⊆ u := hc.subset_left_of_subset_union hu hv hdis hsub hsu
  refine ⟨c₀, fun p hp => ?_⟩
  obtain ⟨N, -, hxN, -, hN⟩ := hUu hp
  exact hN _ hxN p rfl

/-- **Lemma (purely topological): gluing local solutions over a simply connected base.**
`X → B ← Y` are maps of sets (`pr₁`, `pr₂`), `ℝ` acts on `Y` over `B` with `rot (2π)` trivial and free modulo `2πℤ`,
and `Sol U Ψ` ("`Ψ : X → Y` is a solution over the open set `U`") has: restriction (`hmono`), stability under
constant rotation (`hrot`), local existence (`hloc`), uniqueness up to a rotation over preconnected open sets
(`huniq`), and `Ψ` is fibre preserving over `U` (`hproj`); `pr₁` is onto. Then a solution exists globally in the
sense that some `Ψ` is, near every point, equal to a local solution.

Proof plan: `E = {(b, germ at b of a solution)}` with the étalé topology; `E → B` is a covering map with discrete
fibre `ℝ/2πℤ` (over a preconnected `U` carrying a solution `Ψ_U`, the germs at `b ∈ U` are the `rot_c ∘ Ψ_U`,
`c ∈ ℝ/2πℤ`, by `huniq`, `hrot`, `rot_free`; `hproj`, `pr₁` onto make `c ↦ germ` injective); apply
`IsCoveringMap.existsUnique_continuousMap_lifts` to `id : B → B` (Mathlib `Topology/Homotopy/Lifting.lean`). -/
theorem pu_glue {B X Y : Type} [TopologicalSpace B] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (pr₁ : X → B) (pr₂ : Y → B) (rot : ℝ → Y → Y)
    (rot_zero : ∀ y, rot 0 y = y) (rot_add : ∀ s t y, rot (s + t) y = rot s (rot t y))
    (rot_two_pi : ∀ y, rot (2 * Real.pi) y = y) (rot_free : ∀ t y, rot t y = y → ∃ n : ℤ, t = 2 * Real.pi * n)
    (pr₂_rot : ∀ t y, pr₂ (rot t y) = pr₂ y) (hpr₁ : Function.Surjective pr₁)
    (Sol : Set B → (X → Y) → Prop)
    (hmono : ∀ U V Ψ, V ⊆ U → IsOpen V → Sol U Ψ → Sol V Ψ)
    (hrot : ∀ U Ψ c, Sol U Ψ → Sol U (fun x => rot c (Ψ x)))
    (hproj : ∀ U Ψ x, Sol U Ψ → pr₁ x ∈ U → pr₂ (Ψ x) = pr₁ x)
    (hloc : ∀ b, ∃ U, IsOpen U ∧ b ∈ U ∧ IsPreconnected U ∧ ∃ Ψ, Sol U Ψ)
    (huniq : ∀ U Ψ Ψ', IsOpen U → IsPreconnected U → Sol U Ψ → Sol U Ψ' →
      ∃ c, ∀ x, pr₁ x ∈ U → Ψ' x = rot c (Ψ x)) :
    ∃ Ψ : X → Y, ∀ b, ∃ U, IsOpen U ∧ b ∈ U ∧ ∃ Ψb, Sol U Ψb ∧ ∀ x, pr₁ x ∈ U → Ψ x = Ψb x :=
  NearPlaneAux1b.glue_main ⟨rot_zero, rot_add, rot_two_pi, rot_free, pr₂_rot, hpr₁, hmono, hrot, hproj,
    hloc, huniq⟩

/-- Local solutions glue to a global one (smoothness and the connection identity are local, `mfderiv` only
depends on the germ). -/
theorem pu_local_to_global {D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP} {Ψ : D₁.P → D₂.P}
    (h : ∀ b, ∃ U, IsOpen U ∧ b ∈ U ∧ ∃ Ψb, PuLocalIso D₁ D₂ U Ψb ∧
      ∀ x, D₁.proj x ∈ U → Ψ x = Ψb x) : PuLocalIso D₁ D₂ Set.univ Ψ := by
  have loc : ∀ p : D₁.P, ∃ U, IsOpen U ∧ D₁.proj p ∈ U ∧ ∃ Ψb, PuLocalIso D₁ D₂ U Ψb ∧
      ∀ x, D₁.proj x ∈ U → Ψ x = Ψb x := fun p => h (D₁.proj p)
  have ev : ∀ p : D₁.P, ∀ U Ψb, IsOpen U → D₁.proj p ∈ U → (∀ x, D₁.proj x ∈ U → Ψ x = Ψb x) →
      Ψ =ᶠ[nhds p] Ψb := by
    intro p U Ψb hU hpU hΨ
    filter_upwards [(hU.preimage D₁.proj_smooth.continuous).mem_nhds hpU] with x hx using hΨ x hx
  refine ⟨isOpen_univ, ?_, fun p _ => ?_, fun t p _ => ?_, fun p _ v => ?_⟩
  · refine contMDiffOn_of_locally_contMDiffOn fun p _ => ?_
    obtain ⟨U, hU, hpU, Ψb, hb, hΨ⟩ := loc p
    refine ⟨D₁.proj ⁻¹' U, hU.preimage D₁.proj_smooth.continuous, hpU, ?_⟩
    exact (hb.2.1.mono Set.inter_subset_right).congr fun x hx => hΨ x hx.2
  · obtain ⟨U, hU, hpU, Ψb, hb, hΨ⟩ := loc p
    rw [hΨ p hpU]; exact hb.2.2.1 p hpU
  · obtain ⟨U, hU, hpU, Ψb, hb, hΨ⟩ := loc p
    have hq : D₁.proj (D₁.rot t p) ∈ U := by rw [D₁.proj_rot]; exact hpU
    rw [hΨ _ hq, hΨ p hpU]; exact hb.2.2.2.1 t p hpU
  · obtain ⟨U, hU, hpU, Ψb, hb, hΨ⟩ := loc p
    rw [(ev p U Ψb hU hpU hΨ).mfderiv_eq, hΨ p hpU]
    exact hb.2.2.2.2 p hpU v

/-- A fibre-preserving circle-equivariant map between prequantum bundles over the same base is bijective. -/
theorem pu_bijective {D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP} {Ψ : D₁.P → D₂.P}
    (hp : ∀ p, D₂.proj (Ψ p) = D₁.proj p) (hr : ∀ t p, Ψ (D₁.rot t p) = D₂.rot t (Ψ p)) :
    Function.Bijective Ψ := by
  have rot_int : ∀ (D : EqPrequantumDatum IB B F Unit 1 1 gs IP) (n : ℤ) (p : D.P),
      D.rot (2 * Real.pi * n) p = p := by
    intro D n p
    induction n using Int.induction_on with
    | zero => simp [D.rot_zero]
    | succ k ih =>
      have : 2 * Real.pi * (((k:ℤ) + 1 : ℤ) : ℝ) = 2 * Real.pi * ((k:ℤ):ℝ) + 2 * Real.pi := by push_cast; ring
      rw [this, D.rot_add, D.rot_two_pi, ih]
    | pred k ih =>
      have : 2 * Real.pi * ((-(k:ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi = 2 * Real.pi * ((-(k:ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      have h2 := D.rot_add (2 * Real.pi * ((-(k:ℤ) - 1 : ℤ) : ℝ)) (2 * Real.pi) p
      rw [this, D.rot_two_pi, ih] at h2
      exact h2.symm
  constructor
  · intro p q h
    have hpq : D₁.proj p = D₁.proj q := by rw [← hp p, ← hp q, h]
    obtain ⟨t, rfl⟩ := D₁.fibre_orbit p q hpq
    rw [hr] at h
    obtain ⟨n, hn⟩ := D₂.rot_free t (Ψ p) h.symm
    rw [hn, rot_int D₁ n p]
  · intro y
    obtain ⟨p, hpy⟩ := D₁.proj_surjective (D₂.proj y)
    obtain ⟨t, ht⟩ := D₂.fibre_orbit (Ψ p) y (by rw [hp p, hpy])
    exact ⟨D₁.rot t p, by rw [hr, ht]⟩

/-- **`prequantum_unique`** (the statement of `NearPlane.lean`) from the lemmas above. -/
theorem prequantum_unique' [SimplyConnectedSpace B] [CompleteSpace EP] [IP.Boundaryless]
    [FiniteDimensional ℝ EB] (hgs : gs ≠ 0)
    (D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP) :
    ∃ Ψ : D₁.P → D₂.P, ∃ hΨ : ContMDiff IP IP ∞ Ψ, (∀ p, D₂.proj (Ψ p) = D₁.proj p) ∧
      (∀ t p, Ψ (D₁.rot t p) = D₂.rot t (Ψ p)) ∧ Function.Bijective Ψ ∧
      TauCeti.SmoothForm.mpullback Ψ hΨ D₂.θ = D₁.θ := by
  have hlp : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  obtain ⟨Ψ, hΨ⟩ := pu_glue (B := B) D₁.proj D₂.proj D₂.rot D₂.rot_zero D₂.rot_add D₂.rot_two_pi D₂.rot_free
    D₂.proj_rot D₁.proj_surjective (PuLocalIso D₁ D₂)
    (fun U V Ψ hVU hV h => pu_restrict hVU hV h) (fun U Ψ c h => pu_rot h c)
    (fun U Ψ x h hx => h.2.2.1 x hx)
    (fun b => pu_exists_local hgs D₁ D₂ b)
    (fun U Ψ Ψ' hU hc h h' => pu_unique_local hgs D₁ D₂ hc h h')
  have hg := pu_local_to_global hΨ
  have hs : ContMDiff IP IP ∞ Ψ := contMDiffOn_univ.mp (by simpa using hg.2.1)
  refine ⟨Ψ, hs, fun p => hg.2.2.1 p trivial, fun t p => hg.2.2.2.1 t p trivial,
    pu_bijective (fun p => hg.2.2.1 p trivial) (fun t p => hg.2.2.2.1 t p trivial), ?_⟩
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv]
  show (TauCeti.SmoothForm.mpullback Ψ hs D₂.θ).val x ![v 0] = D₁.θ.val x ![v 0]
  rw [mpb_one]
  exact hg.2.2.2.2 x trivial (v 0)

end EinsteinSmallDiameter.Construction.NearPlaneAux
