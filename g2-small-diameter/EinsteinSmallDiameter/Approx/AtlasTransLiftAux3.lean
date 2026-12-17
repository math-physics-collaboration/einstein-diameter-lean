import EinsteinSmallDiameter.Approx.AtlasTransLiftAux2

/-!
# Path lifting through a raw chart, part 3 (R3; lemma `raw_lift`)

Extension of a lift on `B(p', R)` to a slightly larger ball, and the final statement `raw_lift'`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Local extension at a boundary point `s` of the ball `B(p', R)`. -/
theorem atl_ext_local {c₀ A : ℝ} {D : G2Datum} {x y : D.M} {Φx Φy rx ry : E7 → D.M} {p' : E7}
    (S : AtlSetup c₀ A D x y Φx Φy rx ry p') {R : ℝ} (hR : 0 < R) (hRr : R ≤ atlR c₀ A)
    {η : E7 → E7} (hL : AtlLift c₀ rx ry p' R η) {s : E7} (hs : s ∈ sphere p' R) :
    ∃ δ > 0, ∃ ν : E7 → E7, ContDiffOn ℝ ∞ ν (ball s δ) ∧
      (∀ w ∈ ball s δ, ν w ∈ ball (0 : E7) (2 * c₀) ∧ ry (ν w) = rx w) ∧
      ∀ w ∈ ball s δ ∩ ball p' R, ν w = η w := by
  have hRle := atlR_le S.hc S.hA
  have hsub : ball p' R ⊆ ball (0 : E7) (2 * c₀) := fun z hz =>
    atl_ballsub S (hRr.trans hRle) (ball_subset_closedBall hz)
  have hbd := atl_bound S.hA S.hx S.hy S.hρ1 S.hρ2 hR hsub hL
  have hKR := atlK_mul_R S.hc S.hA
  have hK1 := atlK_ge S.hA
  have hηK : ∀ z ∈ ball p' R, η z ∈ closedBall (0 : E7) (c₀ / 4) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    have h1 := hbd z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h2 : atlK A * ‖z - p'‖ ≤ atlK A * atlR c₀ A := by
      apply mul_le_mul_of_nonneg_left (hz.le.trans hRr) (by linarith)
    unfold atlK at h2 hKR
    linarith
  have hsc : s ∈ closure (ball p' R) := by
    rw [closure_ball p' hR.ne']
    exact sphere_subset_closedBall hs
  haveI : NeBot (𝓝[ball p' R] s) := mem_closure_iff_nhdsWithin_neBot.1 hsc
  have hle : Filter.map η (𝓝[ball p' R] s) ≤ 𝓟 (closedBall (0 : E7) (c₀ / 4)) := by
    rw [le_principal_iff]
    exact Filter.mem_map.2 (Filter.mem_of_superset self_mem_nhdsWithin fun z hz => hηK z hz)
  obtain ⟨l, hlK, hl⟩ := (isCompact_closedBall (0 : E7) (c₀ / 4)).exists_mapClusterPt
    (f := 𝓝[ball p' R] s) (u := η) hle
  have hl2 : l ∈ ball (0 : E7) (2 * c₀) := by
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.1 hlK
    linarith [S.hc]
  have hs2 : s ∈ ball (0 : E7) (2 * c₀) := atl_ballsub S (hRr.trans hRle) (sphere_subset_closedBall hs)
  have ev2 : ∀ᶠ z in 𝓝[ball p' R] s, z ∈ ball p' R := self_mem_nhdsWithin
  have hrel : rx s = ry l := by
    by_contra hne
    obtain ⟨u, v, hu, hv, hsu, hlv, huv⟩ := t2_separation hne
    have ev1 : ∀ᶠ z in 𝓝[ball p' R] s, rx z ∈ u :=
      ((S.hx.smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds hs2)).eventually
        (hu.mem_nhds hsu)).filter_mono nhdsWithin_le_nhds
    have hryc : ContinuousAt ry l := S.hy.smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds hl2)
    have fr : ∃ᶠ z in 𝓝[ball p' R] s, η z ∈ ry ⁻¹' v :=
      mapClusterPt_iff_frequently.1 hl _ (hryc.preimage_mem_nhds (hv.mem_nhds hlv))
    obtain ⟨z, h1, h2, h3⟩ := (fr.and_eventually (ev1.and ev2)).exists
    have h4 := (hL.2.1 z h3).2
    have h5 : ry (η z) ∈ u := by rw [h4]; exact h2
    exact Set.disjoint_left.1 huv h5 h1
  obtain ⟨V, hV, hVsub, hinj, δ, hδ, hδsub, ν, hν, hν0, hνV⟩ := atl_locinv S.hx S.hy hl2 hs2 hrel
  have fr2 : ∃ᶠ z in 𝓝[ball p' R] s, η z ∈ V := mapClusterPt_iff_frequently.1 hl V hV
  have ev3 : ∀ᶠ z in 𝓝[ball p' R] s, z ∈ ball s δ :=
    (show ∀ᶠ z in 𝓝 s, z ∈ ball s δ from isOpen_ball.mem_nhds (mem_ball_self hδ)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨z0, hzV, hzb, hzB⟩ := (fr2.and_eventually (ev3.and ev2)).exists
  have hag0 : ν z0 = η z0 :=
    hinj (hνV z0 hzb).1 hzV (by rw [(hνV z0 hzb).2, ← (hL.2.1 z0 hzB).2])
  refine ⟨δ, hδ, ν, hν, fun w hw => ⟨hVsub (hνV w hw).1, (hνV w hw).2⟩, ?_⟩
  intro w hw
  refine atl_uniq S.hy (U := ball s δ ∩ ball p' R) (isOpen_ball.inter isOpen_ball)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    (hν.continuousOn.mono Set.inter_subset_left) (hL.1.continuousOn.mono Set.inter_subset_right)
    (fun z hz => hVsub (hνV z hz.1).1) (fun z hz => (hL.2.1 z hz.2).1)
    (fun z hz => by rw [(hνV z hz.1).2, (hL.2.1 z hz.2).2]) ⟨hzb, hzB⟩ hag0 w hw

/-- Extension: a lift on `B(p', R)`, `0 < R < r'`, extends to a lift on a larger ball. -/
theorem atl_ext {c₀ A : ℝ} {D : G2Datum} {x y : D.M} {Φx Φy rx ry : E7 → D.M} {p' : E7}
    (S : AtlSetup c₀ A D x y Φx Φy rx ry p') {R : ℝ} (hR : 0 < R) (hRr : R < atlR c₀ A)
    {η : E7 → E7} (hL : AtlLift c₀ rx ry p' R η) :
    ∃ ε > 0, R + ε ≤ atlR c₀ A ∧ ∃ η', AtlLift c₀ rx ry p' (R + ε) η' := by
  classical
  have hloc : ∀ s : {s : E7 // s ∈ sphere p' R}, ∃ δ > 0, ∃ ν : E7 → E7, ContDiffOn ℝ ∞ ν (ball s.1 δ) ∧
      (∀ w ∈ ball s.1 δ, ν w ∈ ball (0 : E7) (2 * c₀) ∧ ry (ν w) = rx w) ∧
      ∀ w ∈ ball s.1 δ ∩ ball p' R, ν w = η w := fun s => atl_ext_local S hR hRr.le hL s.2
  choose δ hδ ν hν hνe hνa using hloc
  set U : Option {s : E7 // s ∈ sphere p' R} → Set E7 :=
    fun o => Option.elim o (ball p' R) (fun s => ball s.1 (δ s)) with hU
  set νf : Option {s : E7 // s ∈ sphere p' R} → E7 → E7 :=
    fun o => Option.elim o η (fun s => ν s) with hνf
  have hUo : ∀ i, IsOpen (U i) := by
    intro i; cases i <;> exact isOpen_ball
  have hνc : ∀ i, ContDiffOn ℝ ∞ (νf i) (U i) := by
    intro i; cases i
    · exact hL.1
    · exact hν _
  have hνv : ∀ i, ∀ z ∈ U i, νf i z ∈ ball (0 : E7) (2 * c₀) ∧ ry (νf i z) = rx z := by
    intro i; cases i
    · exact hL.2.1
    · exact hνe _
  have hag : ∀ i j z, z ∈ U i → z ∈ U j → νf i z = νf j z := by
    intro i j z hzi hzj
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some s => exact (hνa s z ⟨hzj, hzi⟩).symm
    | some s1 =>
      cases j with
      | none => exact hνa s1 z ⟨hzi, hzj⟩
      | some s2 =>
        by_cases hs : s1 = s2
        · subst hs; rfl
        · have hne : s1.1 ≠ s2.1 := fun h => hs (Subtype.ext h)
          have hzi' : dist z s1.1 < δ s1 := hzi
          have hzj' : dist z s2.1 < δ s2 := hzj
          have hd : dist s1.1 s2.1 < δ s1 + δ s2 := by
            calc dist s1.1 s2.1 ≤ dist s1.1 z + dist z s2.1 := dist_triangle _ _ _
              _ < δ s1 + δ s2 := by rw [dist_comm s1.1 z]; linarith
          have h1 := hδ s1
          have h2 := hδ s2
          set a : ℝ := δ s2 / (δ s1 + δ s2) with ha
          set b : ℝ := δ s1 / (δ s1 + δ s2) with hb
          have ha0 : 0 < a := by positivity
          have hb0 : 0 < b := by positivity
          have hne0 : δ s1 + δ s2 ≠ 0 := by linarith
          have hab : a + b = 1 := by rw [ha, hb, ← add_div, add_comm (δ s2) (δ s1), div_self hne0]
          have hm := (strictConvex_closedBall ℝ p' R) (sphere_subset_closedBall s1.2)
            (sphere_subset_closedBall s2.2) hne ha0 hb0 hab
          rw [interior_closedBall p' hR.ne'] at hm
          set m : E7 := a • s1.1 + b • s2.1 with hmdef
          have hm1 : m ∈ ball s1.1 (δ s1) := by
            rw [mem_ball, dist_eq_norm]
            have : m - s1.1 = b • (s2.1 - s1.1) := by
              rw [hmdef, show a = 1 - b by linarith]; module
            rw [this, norm_smul, Real.norm_of_nonneg hb0.le, ← dist_eq_norm, dist_comm, hb]
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
          have hm2 : m ∈ ball s2.1 (δ s2) := by
            rw [mem_ball, dist_eq_norm]
            have : m - s2.1 = a • (s1.1 - s2.1) := by
              rw [hmdef, show a = 1 - b by linarith]; module
            rw [this, norm_smul, Real.norm_of_nonneg ha0.le, ← dist_eq_norm, ha]
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
          have hmagree : ν s1 m = ν s2 m := by
            rw [hνa s1 m ⟨hm1, hm⟩, hνa s2 m ⟨hm2, hm⟩]
          exact atl_uniq S.hy (U := ball s1.1 (δ s1) ∩ ball s2.1 (δ s2))
            (isOpen_ball.inter isOpen_ball) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
            ((hν s1).continuousOn.mono Set.inter_subset_left)
            ((hν s2).continuousOn.mono Set.inter_subset_right)
            (fun w hw => (hνe s1 w hw.1).1) (fun w hw => (hνe s2 w hw.2).1)
            (fun w hw => by rw [(hνe s1 w hw.1).2, (hνe s2 w hw.2).2]) ⟨hm1, hm2⟩ hmagree z ⟨hzi, hzj⟩
  obtain ⟨η', hη', hη'e⟩ := atl_glue U hUo νf hνc hag
  have hcover : closedBall p' R ⊆ ⋃ i, U i := by
    intro z hz
    rw [mem_closedBall] at hz
    rcases hz.lt_or_eq with h | h
    · exact Set.mem_iUnion.2 ⟨none, h⟩
    · exact Set.mem_iUnion.2 ⟨some ⟨z, h⟩, mem_ball_self (hδ _)⟩
  obtain ⟨ε, hε, hth⟩ := (isCompact_closedBall p' R).exists_thickening_subset_open
    (isOpen_iUnion hUo) hcover
  rw [thickening_closedBall hε hR.le] at hth
  set ε' : ℝ := min ε (atlR c₀ A - R) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by linarith)
  have hsub : ball p' (R + ε') ⊆ ⋃ i, U i := by
    refine (ball_subset_ball ?_).trans hth
    have := min_le_left ε (atlR c₀ A - R)
    linarith
  refine ⟨ε', hε'0, by have := min_le_right ε (atlR c₀ A - R); linarith, η', ?_, ?_, ?_⟩
  · exact hη'.mono hsub
  · intro q hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hsub hq)
    rw [hη'e i q hi]
    exact hνv i q hi
  · have hp : p' ∈ U none := mem_ball_self hR
    rw [hη'e none p' hp]
    exact hL.2.2

/-- **The lift on the whole ball `B(p', r')`.** -/
theorem atl_main {c₀ A : ℝ} {D : G2Datum} {x y : D.M} {Φx Φy rx ry : E7 → D.M} {p' : E7}
    (S : AtlSetup c₀ A D x y Φx Φy rx ry p') : ∃ η, AtlLift c₀ rx ry p' (atlR c₀ A) η := by
  set T : Set ℝ := {ρ | 0 < ρ ∧ ρ ≤ atlR c₀ A ∧ ∃ η, AtlLift c₀ rx ry p' ρ η} with hT
  obtain ⟨ρ0, hρ0, hρ0r, η0, hη0⟩ := atl_base S
  have hne : T.Nonempty := ⟨ρ0, hρ0, hρ0r, η0, hη0⟩
  have hbdd : BddAbove T := ⟨atlR c₀ A, fun ρ hρ => hρ.2.1⟩
  set R := sSup T with hRdef
  have hRpos : 0 < R := lt_of_lt_of_le hρ0 (le_csSup hbdd ⟨hρ0, hρ0r, η0, hη0⟩)
  have hRle : R ≤ atlR c₀ A := csSup_le hne fun ρ hρ => hρ.2.1
  have hRT : ∃ η, AtlLift c₀ rx ry p' R η := by
    refine atl_sup S hRpos fun ρ hρ hρR => ?_
    obtain ⟨ρ', hρ'T, hρρ'⟩ := exists_lt_of_lt_csSup hne hρR
    obtain ⟨-, -, η, hη⟩ := hρ'T
    exact ⟨η, hη.mono hρρ'.le hρ⟩
  by_cases hlt : R < atlR c₀ A
  · exfalso
    obtain ⟨η, hη⟩ := hRT
    obtain ⟨ε, hε, hεr, η', hη'⟩ := atl_ext S hRpos hlt hη
    have := le_csSup hbdd (show R + ε ∈ T from ⟨by linarith, hεr, η', hη'⟩)
    linarith
  · have : R = atlR c₀ A := le_antisymm hRle (not_lt.1 hlt)
    rw [this] at hRT
    exact hRT

/-- **Lemma T2.** -/
theorem raw_lift' (c₀ A : ℝ) (hc : 0 < c₀) (hA : 0 < A) :
    ∃ r' > 0, ∀ (D : G2Datum) (x y : D.M) (Φx Φy rx ry : E7 → D.M),
      RawChart D c₀ A x Φx rx → RawChart D c₀ A y Φy ry →
      D.ρ x / 2 ≤ D.ρ y → D.ρ y ≤ 2 * D.ρ x →
      ∀ p' : E7, ‖p'‖ ≤ 3 / 2 * c₀ → rx p' = y →
      ∃ τ' : E7 → E7, τ' p' = 0 ∧ ContDiffOn ℝ ∞ τ' (ball p' r') ∧
        ∀ q ∈ ball p' r', τ' q ∈ ball (0 : E7) (c₀ / 2) ∧ ry (τ' q) = rx q := by
  refine ⟨atlR c₀ A, atlR_pos hc hA, fun D x y Φx Φy rx ry hx hy hρ1 hρ2 p' hp hxp => ?_⟩
  have S : AtlSetup c₀ A D x y Φx Φy rx ry p' := ⟨hc, hA, hx, hy, hρ1, hρ2, hp, hxp⟩
  obtain ⟨η, hη⟩ := atl_main S
  have hR := atlR_pos hc hA
  have hsub : ball p' (atlR c₀ A) ⊆ ball (0 : E7) (2 * c₀) := fun z hz =>
    atl_ballsub S (atlR_le hc hA) (ball_subset_closedBall hz)
  have hbd := atl_bound hA hx hy hρ1 hρ2 hR hsub hη
  have hKR := atlK_mul_R hc hA
  have hK1 := atlK_ge hA
  refine ⟨η, hη.2.2, hη.1, fun q hq => ⟨?_, (hη.2.1 q hq).2⟩⟩
  rw [mem_ball_zero_iff]
  have h1 := hbd q hq
  rw [mem_ball, dist_eq_norm] at hq
  have h2 : atlK A * ‖q - p'‖ < atlK A * atlR c₀ A := mul_lt_mul_of_pos_left hq (by linarith)
  unfold atlK at h2 hKR
  linarith

end Approx
end EinsteinSmallDiameter
