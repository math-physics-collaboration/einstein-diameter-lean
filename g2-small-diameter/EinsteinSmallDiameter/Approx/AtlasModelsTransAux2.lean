import EinsteinSmallDiameter.Approx.AtlasModelsTransAux1

/-!
# Path lifting of a non-raw chart through a raw chart, part 2 (generalises `AtlasTransLiftAux2, 3`)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Base: a lift on a small ball around `p`. -/
theorem atm_base {c₀ A : ℝ} {D : G2Datum} {z : D.M} {Φz raw Φ : E7 → D.M} {p : E7} {s Rb : ℝ}
    (S : AtmSetup c₀ A D z Φz raw Φ p s Rb) :
    ∃ ρ > 0, ρ ≤ atmR c₀ A D z s Rb ∧ ∃ η, AtlLift c₀ Φ raw p ρ η := by
  have hR := atmR_pos S
  have hp0 : p ∈ ball p Rb := mem_ball_self S.hRb
  have h00 : (0 : E7) ∈ ball (0 : E7) (2 * c₀) := mem_ball_self (by linarith [S.hc])
  obtain ⟨V, hV, hVsub, hinj, δ, hδ, hδsub, ν, hν, hν0, hνV⟩ :=
    atm_locinv S h00 hp0 (by rw [S.hΦp, S.hy.zero])
  refine ⟨min δ (atmR c₀ A D z s Rb), lt_min hδ hR, min_le_right _ _, ν, ?_, ?_, ?_⟩
  · exact hν.mono (ball_subset_ball (min_le_left _ _))
  · intro q hq
    have := hνV q (ball_subset_ball (min_le_left _ _) hq)
    exact ⟨hVsub this.1, this.2⟩
  · exact hν0

/-- Supremum: lifts on all smaller balls glue to a lift on `B(p, R)`. -/
theorem atm_sup {c₀ A : ℝ} {D : G2Datum} {z : D.M} {Φz raw Φ : E7 → D.M} {p : E7} {s Rb : ℝ}
    (S : AtmSetup c₀ A D z Φz raw Φ p s Rb) {R : ℝ} (hR : 0 < R)
    (h : ∀ ρ, 0 < ρ → ρ < R → ∃ η, AtlLift c₀ Φ raw p ρ η) :
    ∃ η, AtlLift c₀ Φ raw p R η := by
  classical
  have hex : ∀ i : Set.Ioo (0 : ℝ) R, ∃ η, AtlLift c₀ Φ raw p i.1 η := fun i => h i.1 i.2.1 i.2.2
  choose ν hν using hex
  have hag : ∀ i j : Set.Ioo (0 : ℝ) R, ∀ y1, y1 ∈ ball p i.1 → y1 ∈ ball p j.1 → ν i y1 = ν j y1 := by
    intro i j y1 hzi hzj
    have hm : 0 < min i.1 j.1 := lt_min i.2.1 j.2.1
    have hi := (hν i).mono (min_le_left _ _) hm
    have hj := (hν j).mono (min_le_right _ _) hm
    refine atl_uniq S.hy (U := ball p (min i.1 j.1)) isOpen_ball (convex_ball _ _).isPreconnected
      hi.1.continuousOn hj.1.continuousOn (fun w hw => (hi.2.1 w hw).1) (fun w hw => (hj.2.1 w hw).1)
      (fun w hw => by rw [(hi.2.1 w hw).2, (hj.2.1 w hw).2]) (mem_ball_self hm)
      (by rw [hi.2.2, hj.2.2]) y1 ?_
    rw [mem_ball] at hzi hzj ⊢
    exact lt_min hzi hzj
  obtain ⟨η, hη, hηe⟩ := atl_glue (fun i : Set.Ioo (0 : ℝ) R => ball p i.1) (fun _ => isOpen_ball) ν
    (fun i => (hν i).1) hag
  have hU : (⋃ i : Set.Ioo (0 : ℝ) R, ball p i.1) = ball p R := by
    ext y1
    simp only [Set.mem_iUnion, mem_ball]
    constructor
    · rintro ⟨i, hi⟩; exact hi.trans i.2.2
    · intro hz
      have h0 : 0 ≤ dist y1 p := dist_nonneg
      refine ⟨⟨(dist y1 p + R) / 2, by linarith, by linarith⟩, by simp only; linarith⟩
  rw [hU] at hη
  have hp0 : p ∈ ball p R := mem_ball_self hR
  refine ⟨η, hη, fun q hq => ?_, ?_⟩
  · have hq' : q ∈ ⋃ i : Set.Ioo (0 : ℝ) R, ball p i.1 := by rw [hU]; exact hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq'
    rw [hηe i q hi]
    exact (hν i).2.1 q hi
  · have hq' : p ∈ ⋃ i : Set.Ioo (0 : ℝ) R, ball p i.1 := by rw [hU]; exact hp0
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq'
    rw [hηe i p hi]
    exact (hν i).2.2

/-- Local extension at a boundary point `u0` of the ball `B(p, R)`. -/
theorem atm_ext_local {c₀ A : ℝ} {D : G2Datum} {z : D.M} {Φz raw Φ : E7 → D.M} {p : E7} {s Rb : ℝ}
    (S : AtmSetup c₀ A D z Φz raw Φ p s Rb) {R : ℝ} (hR : 0 < R) (hRr : R ≤ atmR c₀ A D z s Rb)
    {η : E7 → E7} (hL : AtlLift c₀ Φ raw p R η) {u0 : E7} (hs : u0 ∈ sphere p R) :
    ∃ δ > 0, ∃ ν : E7 → E7, ContDiffOn ℝ ∞ ν (ball u0 δ) ∧
      (∀ w ∈ ball u0 δ, ν w ∈ ball (0 : E7) (2 * c₀) ∧ raw (ν w) = Φ w) ∧
      ∀ w ∈ ball u0 δ ∩ ball p R, ν w = η w := by
  have hRlt : R < Rb := lt_of_le_of_lt hRr (atmR_lt S)
  have hbd := atm_bound S hR hRlt.le hL
  have hKR := atmS_mul_R S
  have hK1 := atmS_pos S.hA D z S.hs
  have hηK : ∀ y1 ∈ ball p R, η y1 ∈ closedBall (0 : E7) (c₀ / 4) := by
    intro y1 hz
    rw [mem_closedBall_zero_iff]
    have h1 := hbd y1 hz
    rw [mem_ball, dist_eq_norm] at hz
    have h2 : atmS A D z s * ‖y1 - p‖ ≤ atmS A D z s * atmR c₀ A D z s Rb := by
      apply mul_le_mul_of_nonneg_left (hz.le.trans hRr) hK1.le
    linarith
  have hsc : u0 ∈ closure (ball p R) := by
    rw [closure_ball p hR.ne']
    exact sphere_subset_closedBall hs
  haveI : NeBot (𝓝[ball p R] u0) := mem_closure_iff_nhdsWithin_neBot.1 hsc
  have hle : Filter.map η (𝓝[ball p R] u0) ≤ 𝓟 (closedBall (0 : E7) (c₀ / 4)) := by
    rw [le_principal_iff]
    exact Filter.mem_map.2 (Filter.mem_of_superset self_mem_nhdsWithin fun y1 hz => hηK y1 hz)
  obtain ⟨l, hlK, hl⟩ := (isCompact_closedBall (0 : E7) (c₀ / 4)).exists_mapClusterPt
    (f := 𝓝[ball p R] u0) (u := η) hle
  have hl2 : l ∈ ball (0 : E7) (2 * c₀) := by
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.1 hlK
    linarith [S.hc]
  have hs2 : u0 ∈ ball p Rb := by
    rw [mem_ball]; have := mem_sphere.1 hs; linarith
  have ev2 : ∀ᶠ y1 in 𝓝[ball p R] u0, y1 ∈ ball p R := self_mem_nhdsWithin
  have hrel : Φ u0 = raw l := by
    by_contra hne
    obtain ⟨u, v, hu, hv, hsu, hlv, huv⟩ := t2_separation hne
    have ev1 : ∀ᶠ y1 in 𝓝[ball p R] u0, Φ y1 ∈ u :=
      ((S.hΦ.continuousOn.continuousAt (isOpen_ball.mem_nhds hs2)).eventually
        (hu.mem_nhds hsu)).filter_mono nhdsWithin_le_nhds
    have hrawc : ContinuousAt raw l := S.hy.smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds hl2)
    have fr : ∃ᶠ y1 in 𝓝[ball p R] u0, η y1 ∈ raw ⁻¹' v :=
      mapClusterPt_iff_frequently.1 hl _ (hrawc.preimage_mem_nhds (hv.mem_nhds hlv))
    obtain ⟨y1, h1, h2, h3⟩ := (fr.and_eventually (ev1.and ev2)).exists
    have h4 := (hL.2.1 y1 h3).2
    have h5 : raw (η y1) ∈ u := by rw [h4]; exact h2
    exact Set.disjoint_left.1 huv h5 h1
  obtain ⟨V, hV, hVsub, hinj, δ, hδ, hδsub, ν, hν, hν0, hνV⟩ := atm_locinv S hl2 hs2 hrel
  have fr2 : ∃ᶠ y1 in 𝓝[ball p R] u0, η y1 ∈ V := mapClusterPt_iff_frequently.1 hl V hV
  have ev3 : ∀ᶠ y1 in 𝓝[ball p R] u0, y1 ∈ ball u0 δ :=
    (show ∀ᶠ y1 in 𝓝 u0, y1 ∈ ball u0 δ from isOpen_ball.mem_nhds (mem_ball_self hδ)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨z0, hzV, hzb, hzB⟩ := (fr2.and_eventually (ev3.and ev2)).exists
  have hag0 : ν z0 = η z0 :=
    hinj (hνV z0 hzb).1 hzV (by rw [(hνV z0 hzb).2, ← (hL.2.1 z0 hzB).2])
  refine ⟨δ, hδ, ν, hν, fun w hw => ⟨hVsub (hνV w hw).1, (hνV w hw).2⟩, ?_⟩
  intro w hw
  refine atl_uniq S.hy (U := ball u0 δ ∩ ball p R) (isOpen_ball.inter isOpen_ball)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    (hν.continuousOn.mono Set.inter_subset_left) (hL.1.continuousOn.mono Set.inter_subset_right)
    (fun y1 hz => hVsub (hνV y1 hz.1).1) (fun y1 hz => (hL.2.1 y1 hz.2).1)
    (fun y1 hz => by rw [(hνV y1 hz.1).2, (hL.2.1 y1 hz.2).2]) ⟨hzb, hzB⟩ hag0 w hw

/-- Extension: a lift on `B(p, R)`, `0 < R < r'`, extends to a lift on a larger ball. -/
theorem atm_ext {c₀ A : ℝ} {D : G2Datum} {z : D.M} {Φz raw Φ : E7 → D.M} {p : E7} {s Rb : ℝ}
    (S : AtmSetup c₀ A D z Φz raw Φ p s Rb) {R : ℝ} (hR : 0 < R) (hRr : R < atmR c₀ A D z s Rb)
    {η : E7 → E7} (hL : AtlLift c₀ Φ raw p R η) :
    ∃ ε > 0, R + ε ≤ atmR c₀ A D z s Rb ∧ ∃ η', AtlLift c₀ Φ raw p (R + ε) η' := by
  classical
  have hloc : ∀ u0 : {u0 : E7 // u0 ∈ sphere p R}, ∃ δ > 0, ∃ ν : E7 → E7, ContDiffOn ℝ ∞ ν (ball u0.1 δ) ∧
      (∀ w ∈ ball u0.1 δ, ν w ∈ ball (0 : E7) (2 * c₀) ∧ raw (ν w) = Φ w) ∧
      ∀ w ∈ ball u0.1 δ ∩ ball p R, ν w = η w := fun u0 => atm_ext_local S hR hRr.le hL u0.2
  choose δ hδ ν hν hνe hνa using hloc
  set U : Option {u0 : E7 // u0 ∈ sphere p R} → Set E7 :=
    fun o => Option.elim o (ball p R) (fun u0 => ball u0.1 (δ u0)) with hU
  set νf : Option {u0 : E7 // u0 ∈ sphere p R} → E7 → E7 :=
    fun o => Option.elim o η (fun u0 => ν u0) with hνf
  have hUo : ∀ i, IsOpen (U i) := by
    intro i; cases i <;> exact isOpen_ball
  have hνc : ∀ i, ContDiffOn ℝ ∞ (νf i) (U i) := by
    intro i; cases i
    · exact hL.1
    · exact hν _
  have hνv : ∀ i, ∀ y1 ∈ U i, νf i y1 ∈ ball (0 : E7) (2 * c₀) ∧ raw (νf i y1) = Φ y1 := by
    intro i; cases i
    · exact hL.2.1
    · exact hνe _
  have hag : ∀ i j y1, y1 ∈ U i → y1 ∈ U j → νf i y1 = νf j y1 := by
    intro i j y1 hzi hzj
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some u0 => exact (hνa u0 y1 ⟨hzj, hzi⟩).symm
    | some s1 =>
      cases j with
      | none => exact hνa s1 y1 ⟨hzi, hzj⟩
      | some s2 =>
        by_cases hs : s1 = s2
        · subst hs; rfl
        · have hne : s1.1 ≠ s2.1 := fun h => hs (Subtype.ext h)
          have hzi' : dist y1 s1.1 < δ s1 := hzi
          have hzj' : dist y1 s2.1 < δ s2 := hzj
          have hd : dist s1.1 s2.1 < δ s1 + δ s2 := by
            calc dist s1.1 s2.1 ≤ dist s1.1 y1 + dist y1 s2.1 := dist_triangle _ _ _
              _ < δ s1 + δ s2 := by rw [dist_comm s1.1 y1]; linarith
          have h1 := hδ s1
          have h2 := hδ s2
          set a : ℝ := δ s2 / (δ s1 + δ s2) with ha
          set b : ℝ := δ s1 / (δ s1 + δ s2) with hb
          have ha0 : 0 < a := by positivity
          have hb0 : 0 < b := by positivity
          have hne0 : δ s1 + δ s2 ≠ 0 := by linarith
          have hab : a + b = 1 := by rw [ha, hb, ← add_div, add_comm (δ s2) (δ s1), div_self hne0]
          have hm := (strictConvex_closedBall ℝ p R) (sphere_subset_closedBall s1.2)
            (sphere_subset_closedBall s2.2) hne ha0 hb0 hab
          rw [interior_closedBall p hR.ne'] at hm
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
            (fun w hw => by rw [(hνe s1 w hw.1).2, (hνe s2 w hw.2).2]) ⟨hm1, hm2⟩ hmagree y1 ⟨hzi, hzj⟩
  obtain ⟨η', hη', hη'e⟩ := atl_glue U hUo νf hνc hag
  have hcover : closedBall p R ⊆ ⋃ i, U i := by
    intro y1 hz
    rw [mem_closedBall] at hz
    rcases hz.lt_or_eq with h | h
    · exact Set.mem_iUnion.2 ⟨none, h⟩
    · exact Set.mem_iUnion.2 ⟨some ⟨y1, h⟩, mem_ball_self (hδ _)⟩
  obtain ⟨ε, hε, hth⟩ := (isCompact_closedBall p R).exists_thickening_subset_open
    (isOpen_iUnion hUo) hcover
  rw [thickening_closedBall hε hR.le] at hth
  set ε' : ℝ := min ε (atmR c₀ A D z s Rb - R) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by linarith)
  have hsub : ball p (R + ε') ⊆ ⋃ i, U i := by
    refine (ball_subset_ball ?_).trans hth
    have := min_le_left ε (atmR c₀ A D z s Rb - R)
    linarith
  refine ⟨ε', hε'0, by have := min_le_right ε (atmR c₀ A D z s Rb - R); linarith, η', ?_, ?_, ?_⟩
  · exact hη'.mono hsub
  · intro q hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hsub hq)
    rw [hη'e i q hi]
    exact hνv i q hi
  · have hp : p ∈ U none := mem_ball_self hR
    rw [hη'e none p hp]
    exact hL.2.2

/-- **The lift on the whole ball `B(p, r')`.** -/
theorem atm_main {c₀ A : ℝ} {D : G2Datum} {z : D.M} {Φz raw Φ : E7 → D.M} {p : E7} {s Rb : ℝ}
    (S : AtmSetup c₀ A D z Φz raw Φ p s Rb) : ∃ η, AtlLift c₀ Φ raw p (atmR c₀ A D z s Rb) η := by
  set T : Set ℝ := {ρ | 0 < ρ ∧ ρ ≤ atmR c₀ A D z s Rb ∧ ∃ η, AtlLift c₀ Φ raw p ρ η} with hT
  obtain ⟨ρ0, hρ0, hρ0r, η0, hη0⟩ := atm_base S
  have hne : T.Nonempty := ⟨ρ0, hρ0, hρ0r, η0, hη0⟩
  have hbdd : BddAbove T := ⟨atmR c₀ A D z s Rb, fun ρ hρ => hρ.2.1⟩
  set R := sSup T with hRdef
  have hRpos : 0 < R := lt_of_lt_of_le hρ0 (le_csSup hbdd ⟨hρ0, hρ0r, η0, hη0⟩)
  have hRle : R ≤ atmR c₀ A D z s Rb := csSup_le hne fun ρ hρ => hρ.2.1
  have hRT : ∃ η, AtlLift c₀ Φ raw p R η := by
    refine atm_sup S hRpos fun ρ hρ hρR => ?_
    obtain ⟨ρ', hρ'T, hρρ'⟩ := exists_lt_of_lt_csSup hne hρR
    obtain ⟨-, -, η, hη⟩ := hρ'T
    exact ⟨η, hη.mono hρρ'.le hρ⟩
  by_cases hlt : R < atmR c₀ A D z s Rb
  · exfalso
    obtain ⟨η, hη⟩ := hRT
    obtain ⟨ε, hε, hεr, η', hη'⟩ := atm_ext S hRpos hlt hη
    have := le_csSup hbdd (show R + ε ∈ T from ⟨by linarith, hεr, η', hη'⟩)
    linarith
  · have : R = atmR c₀ A D z s Rb := le_antisymm hRle (not_lt.1 hlt)
    rw [this] at hRT
    exact hRT


end Approx
end EinsteinSmallDiameter
