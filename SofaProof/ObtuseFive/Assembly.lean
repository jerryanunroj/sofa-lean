import SofaProof.ObtuseFive.Continuity
import SofaProof.ObtuseFive.Reduce
import SofaProof.ThreePhase.Theta2

/-!
# Theorem 13.6.3 from its analytic inputs

We assemble the clauses of `ObtuseParameters` that concern the obtuse five-phase family
(the fields of `ObtuseParametersRest` in `SofaProof/Assembly.lean`) from the following named
statements of Chapter 16, and from `AcuteParameters` for the value at the right angle.

* `FiveUnique`: Theorem 13.6.3(b), uniqueness of the root on `[π/2, θ₂)` (Section 16.4.3,
  "Counting the solutions").
* `FiveSigns`: Theorem 13.6.3(e), the sign conditions `τ ≤ f(φ)` and `τ ≤ g(φ)` at every root
  (Lemma 16.1.1: `u > 0`, `v > 1`).
* `LamBounds`: Theorem 13.6.3(a), `2 ≤ λ < 11/4` at every root (Lemma 16.1.2).
* `RootsClosed`: Section 16.4.3, the roots over `[π/2, θ₂)` form a relatively closed set
  ("by the preceding bounds and boundary exclusions").
* `SwitchCrossing`: Lemma 16.3.1 with "Regularity at the switch" (Section 16.4.3): a root on
  the interface `ψ = θ / 2` crosses it upward as the angle increases.
* `LateObtuse`: Theorem 13.6.3(c),(d), "The switch between the two families": some angle in
  `(π/2, θ₂)` has only obtuse-type roots.

Continuity of the branch is proved by uniqueness and compactness
(`continuousOn_of_unique_root`), without the implicit function theorem.  The angle `θ₁` and the
signs of `ψ - θ / 2` on either side come from the intermediate value theorem and the
one-crossing lemma `FivePhase.Skeleton.zero_unique_of_crossing`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology

/-! ## The named inputs -/

/-- **Theorem 13.6.3(b)** (Section 16.4.3, "Counting the solutions"): for `π/2 ≤ θ < θ₂` the
five-phase equations of either order have exactly one root. -/
def FiveUnique : Prop := ∀ θ ∈ Ico (π / 2) θ₂, ∃! c, obtuseTriple θ c

/-- **Theorem 13.6.3(e), sign conditions** (Lemma 16.1.1: `u > 0` and `v > 1`): at every root
on `[π/2, θ₂)`, `τ ≤ f(φ)` and `τ ≤ g(φ)`. -/
def FiveSigns : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ c, obtuseTriple θ c →
    tan (θ / 2) ≤ fI θ c.2.2 c.1 ∧ tan (θ / 2) ≤ gI θ c.2.2 c.1

/-- **Theorem 13.6.3(a), the bound on `λ`** (Lemma 16.1.2): `2 ≤ λ < 11/4` at every root on
`[π/2, θ₂)`. -/
def LamBounds : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ c, obtuseTriple θ c → 2 ≤ c.2.2 ∧ c.2.2 < 11 / 4

/-- A crude bound on `λ` at every root on `[π/2, θ₂)`, enough for compactness (proved as
`ObtuseFive.lamBoundsWeak`, `LamBound.lean`). The sharp bound is `LamBounds`. -/
def LamBoundsWeak : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ c, obtuseTriple θ c → -2 ≤ c.2.2 ∧ c.2.2 ≤ 3000

/-- **Section 16.4.3, compactness of the solution set**: a limit of roots over `[π/2, θ₂)`, at an
angle of `[π/2, θ₂)`, is a root ("The Gerver solutions over `[π/2, θ₂]` form a compact set by
the preceding bounds and boundary exclusions"). -/
def RootsClosed : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ c,
    (θ, c) ∈ closure {p : ℝ × (ℝ × ℝ × ℝ) | p.1 ∈ Ico (π / 2) θ₂ ∧ obtuseTriple p.1 p.2} →
      obtuseTriple θ c

/-- **Lemma 16.3.1 and "Regularity at the switch"** (Section 16.4.3): near a root on the
interface `ψ = θ / 2`, the roots are of Gerver type to the left and of obtuse type to the
right. -/
def SwitchCrossing : Prop :=
  ∀ θ₀ ∈ Ioo (π / 2) θ₂, ∀ c₀, obtuseTriple θ₀ c₀ → c₀.2.1 = θ₀ / 2 →
    ∃ δ > 0, ∀ θ ∈ Ioo (π / 2) θ₂, ∀ c, obtuseTriple θ c → |θ - θ₀| < δ → dist c c₀ < δ →
      (θ < θ₀ → c.2.1 < θ / 2) ∧ (θ₀ < θ → θ / 2 < c.2.1)

/-- **Theorem 13.6.3(c),(d)** ("The switch between the two families", Section 16.4.3): some angle
of `(π/2, θ₂)` has only obtuse-type roots. -/
def LateObtuse : Prop :=
  ∃ θ ∈ Ioo (π / 2) θ₂, ∀ c, obtuseTriple θ c → θ / 2 < c.2.1

/-! ## Facts about `θ₂` -/

theorem theta2Spec_θ₂' : Theta2Spec θ₂ := Classical.epsilon_spec theta2_existsUnique.exists

theorem pi_div_two_lt_θ₂' : π / 2 < θ₂ := by
  have h := theta2Spec_θ₂'.1.1
  have e : arccos (-(1 / 3)) = π - arccos (1 / 3) := arccos_neg _
  have h2 : arccos (1 / 3) < π / 2 := arccos_lt_pi_div_two.mpr (by norm_num)
  linarith

theorem θ₂_lt_pi' : θ₂ < π := by
  have h := theta2Spec_θ₂'.1.2
  have h2 : arccos (-(4 / 5)) < π := arccos_lt_pi.mpr (by norm_num)
  linarith

/-! ## Elementary consequences of a root -/

theorem obtuseTriple_bounds {θ : ℝ} {c : ℝ × ℝ × ℝ} (h : obtuseTriple θ c) :
    0 < c.1 ∧ c.1 < θ ∧ 0 < c.2.1 ∧ c.2.1 < θ := by
  rcases h with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
  · exact ⟨h1, by linarith, by linarith, by linarith⟩
  · exact ⟨h1, by linarith, by linarith, by linarith⟩

/-- The sign conditions of `ObtuseFivePhaseSpec` are those of phase I. -/
theorem obtuseFivePhaseSpec_of_signs {θ : ℝ} {c : ℝ × ℝ × ℝ} (h : obtuseTriple θ c)
    (hf : tan (θ / 2) ≤ fI θ c.2.2 c.1) (hg : tan (θ / 2) ≤ gI θ c.2.2 c.1) :
    ObtuseFivePhaseSpec θ c.1 c.2.1 c.2.2 := by
  obtain ⟨φ, ψ, lam⟩ := c
  rcases h with ⟨h1, h2, h3, hJ, hM⟩ | ⟨h1, h2, h3, hM⟩
  · refine Or.inl ⟨h1, h2, h3, ?_, ?_, hJ, hM⟩
    · rw [fivePhaseArm_of_le le_rfl]; exact hf
    · rw [fivePhaseArm_of_IV (by simp only at *; linarith) (by simp only at *; linarith) le_rfl]
      rw [hJ]; exact hg
  · refine Or.inr ⟨h1, h2, h3, ?_, ?_, hM⟩
    · simp only [obtuseTypeArm, if_pos le_rfl]; exact hf
    · simp only at *
      have e1 : ¬ θ - φ ≤ φ := by linarith
      have e2 : ¬ θ - φ ≤ θ - ψ := by linarith
      have e3 : ¬ θ - φ ≤ ψ := by linarith
      simp only [obtuseTypeArm, if_neg e1, if_neg e2, if_neg e3, if_pos le_rfl, sub_sub_cancel,
        gII_self]
      exact hg

/-! ## A function with one upward crossing -/

/-- **One upward crossing.** A function continuous on `[a, b)`, negative at `a`, positive
somewhere in `(a, b)`, all of whose zeros in `(a, b)` are upward crossings, has exactly one zero
`z` in `(a, b)`; it is negative on `[a, z)` and positive on `(z, b)`. -/
theorem one_crossing {h : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn h (Ico a b)) (ha : h a < 0)
    (hpos : ∃ x ∈ Ioo a b, 0 < h x)
    (hX : ∀ z ∈ Ioo a b, h z = 0 →
      ∃ δ > 0, (∀ x ∈ Ioo (z - δ) z, h x < 0) ∧ ∀ x ∈ Ioo z (z + δ), 0 < h x) :
    ∃ z ∈ Ioo a b, h z = 0 ∧ (∀ y ∈ Ioo a b, h y = 0 → y = z) ∧
      (∀ x ∈ Ico a z, h x < 0) ∧ ∀ x ∈ Ioo z b, 0 < h x := by
  have huniq : ∀ y₁ ∈ Ioo a b, ∀ y₂ ∈ Ioo a b, h y₁ = 0 → h y₂ = 0 → y₁ = y₂ :=
    fun y₁ h₁ y₂ h₂ e₁ e₂ =>
      FivePhase.Skeleton.zero_unique_of_crossing (hc.mono Ioo_subset_Ico_self) hX h₁ h₂ e₁ e₂
  -- a zero between a point where `h < 0` and a point where `h > 0`
  have ivt : ∀ x y, a ≤ x → x < y → y < b → (h x < 0 ∧ 0 < h y ∨ 0 < h x ∧ h y < 0) →
      ∃ w ∈ Ioo x y, h w = 0 := by
    intro x y hx hxy hy hs
    have hcI : ContinuousOn h (Icc x y) := hc.mono fun t ht => ⟨hx.trans ht.1, ht.2.trans_lt hy⟩
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hxy.le hcI ⟨h1.le, h2.le⟩
      refine ⟨w, ⟨lt_of_le_of_ne hw.1 ?_, lt_of_le_of_ne hw.2 ?_⟩, hw0⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hxy.le hcI ⟨h2.le, h1.le⟩
      refine ⟨w, ⟨lt_of_le_of_ne hw.1 ?_, lt_of_le_of_ne hw.2 ?_⟩, hw0⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
  obtain ⟨x₀, hx₀, hx₀pos⟩ := hpos
  obtain ⟨z, hz, hz0⟩ := ivt a x₀ le_rfl hx₀.1 hx₀.2 (Or.inl ⟨ha, hx₀pos⟩)
  have hzI : z ∈ Ioo a b := ⟨hz.1, hz.2.trans hx₀.2⟩
  refine ⟨z, hzI, hz0, fun y hy e => huniq y hy z hzI e hz0, ?_, ?_⟩
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact ha
    by_contra hn
    push Not at hn
    rcases eq_or_lt_of_le hn with e | hp
    · have := huniq x ⟨hax, hx.2.trans hzI.2⟩ z hzI e.symm hz0
      linarith [hx.2]
    · obtain ⟨w, hw, hw0⟩ := ivt a x le_rfl hax (hx.2.trans hzI.2) (Or.inl ⟨ha, hp⟩)
      have := huniq w ⟨hw.1, hw.2.trans (hx.2.trans hzI.2)⟩ z hzI hw0 hz0
      linarith [hw.2, hx.2]
  · intro x hx
    by_contra hn
    push Not at hn
    rcases eq_or_lt_of_le hn with e | hneg
    · have := huniq x ⟨hzI.1.trans hx.1, hx.2⟩ z hzI e hz0
      linarith [hx.1]
    · obtain ⟨δ, hδ, -, hr⟩ := hX z hzI hz0
      set y := z + min δ (x - z) / 2 with hy
      have hm0 : 0 < min δ (x - z) := lt_min hδ (by linarith [hx.1])
      have hm1 : min δ (x - z) ≤ δ := min_le_left _ _
      have hm2 : min δ (x - z) ≤ x - z := min_le_right _ _
      have hzy : z < y := by rw [hy]; linarith
      have hyx : y < x := by rw [hy]; linarith
      have hyp : 0 < h y := hr y ⟨hzy, by rw [hy]; linarith⟩
      obtain ⟨w, hw, hw0⟩ := ivt y x (hzI.1.le.trans hzy.le) hyx hx.2 (Or.inr ⟨hyp, hneg⟩)
      have := huniq w ⟨by linarith [hzI.1, hw.1], hw.2.trans hx.2⟩ z hzI hw0 hz0
      linarith [hw.1]

/-! ## The assembly -/

section Assembly

variable (hA : AcuteParameters) (hU : FiveUnique) (hS : FiveSigns) (hL : LamBoundsWeak)
  (hC : RootsClosed) (hX : SwitchCrossing) (hO : LateObtuse)

include hU in
theorem root_constants {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) :
    obtuseTriple θ (obtuseFivePhaseConstants θ) :=
  Classical.epsilon_spec (hU θ hθ).exists

include hU in
theorem eq_constants {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) {c : ℝ × ℝ × ℝ}
    (h : obtuseTriple θ c) : c = obtuseFivePhaseConstants θ :=
  (hU θ hθ).unique h (root_constants hU hθ)

theorem pi_div_two_mem : π / 2 ∈ Ico (π / 2) θ₂ := ⟨le_rfl, pi_div_two_lt_θ₂'⟩

include hA hU in
/-- At the right angle the branch starts at the acute solution (Theorem 13.6.3(b)). -/
theorem constants_pi_div_two : obtuseFivePhaseConstants (π / 2) = fivePhaseConstants (π / 2) := by
  have hex := (hA.fiveUnique (π / 2) (φStar_lt_pi_div_two hA) le_rfl).exists
  have hspec : acuteTriple (π / 2) (fivePhaseConstants (π / 2)) := Classical.epsilon_spec hex
  exact (eq_constants hU pi_div_two_mem (Or.inl hspec)).symm

include hU hL hC in
/-- **The branch is continuous** (Theorem 13.6.3(b)), by uniqueness and compactness. -/
theorem continuousOn_constants : ContinuousOn obtuseFivePhaseConstants (Ico (π / 2) θ₂) := by
  refine continuousOn_of_unique_root
    ((isCompact_Icc (a := (0 : ℝ)) (b := π)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := π)).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 3000))))
    (R := obtuseTriple) (fun θ hθ => root_constants hU hθ)
    (fun θ hθ c hc => eq_constants hU hθ hc) ?_ hC
  intro θ hθ c hc
  obtain ⟨h1, h2, h3, h4⟩ := obtuseTriple_bounds hc
  have hπ : θ < π := hθ.2.trans θ₂_lt_pi'
  obtain ⟨l1, l2⟩ := hL θ hθ c hc
  exact ⟨⟨h1.le, by linarith⟩, ⟨h3.le, by linarith⟩, ⟨l1, l2⟩⟩

include hA hU hS hL hC in
/-- **`IsGerverBranch obtuseFivePhaseConstants`** (Theorem 13.6.3(b),(e)). -/
theorem isGerverBranch : IsGerverBranch obtuseFivePhaseConstants := by
  refine ⟨continuousOn_constants hU hL hC, constants_pi_div_two hA hU, fun θ hθ => ?_⟩
  have hr := root_constants hU hθ
  obtain ⟨hf, hg⟩ := hS θ hθ _ hr
  exact obtuseFivePhaseSpec_of_signs hr hf hg

/-- The sign function `ψ(θ) - θ / 2` along the branch. -/
def gap (θ : ℝ) : ℝ := (obtuseFivePhaseConstants θ).2.1 - θ / 2

include hU hL hC in
theorem continuousOn_gap : ContinuousOn gap (Ico (π / 2) θ₂) :=
  ((continuous_fst.comp continuous_snd).comp_continuousOn (continuousOn_constants hU hL hC)).sub
    (continuousOn_id.div_const 2)

include hA hU in
theorem gap_pi_div_two : gap (π / 2) < 0 := by
  have hr := root_constants hU pi_div_two_mem
  unfold gap
  rw [constants_pi_div_two hA hU] at hr ⊢
  rcases hr with ⟨-, -, h3, -⟩ | ⟨-, h2, h3, -⟩
  · linarith
  · exfalso
    -- the acute solution is of Gerver type
    have hex := (hA.fiveUnique (π / 2) (φStar_lt_pi_div_two hA) le_rfl).exists
    have hspec : acuteTriple (π / 2) (fivePhaseConstants (π / 2)) := Classical.epsilon_spec hex
    have := hspec.2.2.1
    linarith

include hU hL hC hX in
theorem gap_crossing : ∀ z ∈ Ioo (π / 2) θ₂, gap z = 0 →
    ∃ δ > 0, (∀ x ∈ Ioo (z - δ) z, gap x < 0) ∧ ∀ x ∈ Ioo z (z + δ), 0 < gap x := by
  intro z hz hz0
  have hzI : z ∈ Ico (π / 2) θ₂ := Ioo_subset_Ico_self hz
  have hr := root_constants hU hzI
  have he : (obtuseFivePhaseConstants z).2.1 = z / 2 := by unfold gap at hz0; linarith
  obtain ⟨δ, hδ, hloc⟩ := hX z hz _ hr he
  have hcont : ContinuousAt obtuseFivePhaseConstants z :=
    (continuousOn_constants hU hL hC).continuousAt (Ico_mem_nhds hz.1 hz.2)
  obtain ⟨ε, hε, hεδ⟩ := Metric.continuousAt_iff.mp hcont δ hδ
  have hI : Ioo (π / 2) θ₂ ∈ 𝓝 z := Ioo_mem_nhds hz.1 hz.2
  obtain ⟨η, hη, hηI⟩ := Metric.mem_nhds_iff.mp hI
  refine ⟨min (min ε δ) η, lt_min (lt_min hε hδ) hη, ?_, ?_⟩
  · intro x hx
    have hxz : |x - z| < min (min ε δ) η := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hxI : x ∈ Ioo (π / 2) θ₂ := hηI (by
      rw [Metric.mem_ball, Real.dist_eq]; exact hxz.trans_le (min_le_right _ _))
    have hd : dist (obtuseFivePhaseConstants x) (obtuseFivePhaseConstants z) < δ :=
      hεδ (by rw [Real.dist_eq]; exact hxz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have := (hloc x hxI _ (root_constants hU (Ioo_subset_Ico_self hxI))
      (hxz.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hd).1 hx.2
    unfold gap; linarith
  · intro x hx
    have hxz : |x - z| < min (min ε δ) η := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hxI : x ∈ Ioo (π / 2) θ₂ := hηI (by
      rw [Metric.mem_ball, Real.dist_eq]; exact hxz.trans_le (min_le_right _ _))
    have hd : dist (obtuseFivePhaseConstants x) (obtuseFivePhaseConstants z) < δ :=
      hεδ (by rw [Real.dist_eq]; exact hxz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have := (hloc x hxI _ (root_constants hU (Ioo_subset_Ico_self hxI))
      (hxz.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hd).2 hx.1
    unfold gap; linarith

include hU hO in
theorem gap_late : ∃ x ∈ Ioo (π / 2) θ₂, 0 < gap x := by
  obtain ⟨x, hx, hob⟩ := hO
  refine ⟨x, hx, ?_⟩
  have := hob _ (root_constants hU (Ioo_subset_Ico_self hx))
  unfold gap; linarith

theorem theta1Spec_iff {x : ℝ} : Theta1Spec x ↔ x ∈ Ioo (π / 2) θ₂ ∧ gap x = 0 := by
  unfold Theta1Spec gap
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by rw [h3]; ring⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by linarith⟩

include hA hU hL hC hX hO in
theorem gap_structure : ∃ z ∈ Ioo (π / 2) θ₂, gap z = 0 ∧
    (∀ y ∈ Ioo (π / 2) θ₂, gap y = 0 → y = z) ∧
      (∀ x ∈ Ico (π / 2) z, gap x < 0) ∧ ∀ x ∈ Ioo z θ₂, 0 < gap x :=
  one_crossing (continuousOn_gap hU hL hC) (gap_pi_div_two hA hU) (gap_late hU hO)
    (gap_crossing hU hL hC hX)

include hA hU hL hC hX hO in
theorem θ₁_eq : ∃ z ∈ Ioo (π / 2) θ₂, θ₁ = z ∧ gap z = 0 ∧
    (∀ y ∈ Ioo (π / 2) θ₂, gap y = 0 → y = z) ∧
      (∀ x ∈ Ico (π / 2) z, gap x < 0) ∧ ∀ x ∈ Ioo z θ₂, 0 < gap x := by
  obtain ⟨z, hz, hz0, hu, hl, hr⟩ := gap_structure hA hU hL hC hX hO
  have hex : ∃ x, Theta1Spec x := ⟨z, theta1Spec_iff.mpr ⟨hz, hz0⟩⟩
  have hθ₁ : Theta1Spec θ₁ := Classical.epsilon_spec hex
  obtain ⟨h1, h2⟩ := theta1Spec_iff.mp hθ₁
  exact ⟨z, hz, hu _ h1 h2, hz0, hu, hl, hr⟩

include hA hU hS hL hC hX hO in
/-- **The obtuse five-phase clauses of `ObtuseParameters`** (Theorem 13.6.3) from the named
inputs of Chapter 16 and `AcuteParameters`. -/
theorem obtuseFiveClauses :
    (∀ θ ∈ Ico (π / 2) θ₂, ∃! c, obtuseTriple θ c) ∧
    IsGerverBranch obtuseFivePhaseConstants ∧
    (∃! x, Theta1Spec x) ∧
    (∀ θ ∈ Ico (π / 2) θ₁, (obtuseFivePhaseConstants θ).2.1 < θ / 2) ∧
    (∀ θ ∈ Ioo θ₁ θ₂, θ / 2 < (obtuseFivePhaseConstants θ).2.1) ∧
    (π / 2 < θ₁ ∧ θ₁ < θ₂) := by
  obtain ⟨z, hz, hθ₁, hz0, hu, hl, hr⟩ := θ₁_eq hA hU hL hC hX hO
  refine ⟨hU, isGerverBranch hA hU hS hL hC, ?_, ?_, ?_, ?_⟩
  · refine ⟨z, theta1Spec_iff.mpr ⟨hz, hz0⟩, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := theta1Spec_iff.mp hy
    exact hu y h1 h2
  · intro θ hθ
    rw [hθ₁] at hθ
    have := hl θ hθ
    unfold gap at this; linarith
  · intro θ hθ
    rw [hθ₁] at hθ
    have := hr θ hθ
    unfold gap at this; linarith
  · rw [hθ₁]; exact hz

end Assembly

end AngledSofa.ObtuseFive
