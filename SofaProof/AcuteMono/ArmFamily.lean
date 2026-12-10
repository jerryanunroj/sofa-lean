import SofaProof.AcuteMono.ArmSmooth
import SofaProof.AcuteMono.ConstStrict
import SofaProof.AcuteMono.FamilyReg
import SofaProof.AcuteMono.Selection
import SofaProof.AcuteMono.GreenSplit

/-!
# The arm along the five-phase family

Along the family `c(θ) = fivePhaseConstants θ`, `φ* < θ < π/2`, the arm `arm5 θ x` is, at every
`(θ, x)`, one of the four smooth phase formulas `armP j (γ(θ), x)` of `ArmSmooth.lean`, where
`γ(θ) = (θ, c(θ))`. This file proves:

* `continuousAt_arm5`: the arm is jointly continuous in `(θ, x)`. The phase formulas agree at
  the breakpoints: at `φ` and `θ - ψ` by construction, and at `θ - φ` by the junction
  `fIV(θ - φ) = gI(φ)`, which holds along the family;
* `lipschitz_arm5`: `θ ↦ arm5 θ x` and `θ ↦ arm5 θ (θ - x)` are Lipschitz near `θ₀`, with a
  constant independent of `x` in a compact set (by `lipschitzOnWith_of_selection`);
* `hasDerivAt_arm5` and `hasDerivAt_arm5_refl`: off the breakpoints at `θ₀` the arm is
  differentiable in `θ` at fixed time.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology FivePhase
open scoped NNReal

/-- The parameter space `(θ, φ, ψ, λ)`. -/
abbrev ParA := ℝ × ℝ × ℝ × ℝ

/-- The four phase formulas of the arm, in `z = ((θ, φ, ψ, λ), t)`. -/
def armP : Fin 4 → ParA × ℝ → ℝ
  | 0 => fun z => fI z.1.1 z.1.2.2.2 z.2
  | 1 => fun z => fMidE z.1.1 z.1.2.1 z.1.2.2.2 z.2
  | 2 => fun z => fIVE z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2
  | 3 => fun z => gI z.1.1 z.1.2.2.2 (z.1.1 - z.2)

/-- The phase formulas at the reflected time `θ - t`. -/
def armR (j : Fin 4) (z : ParA × ℝ) : ℝ := armP j (z.1, z.1.1 - z.2)

theorem contDiffAt_armP (j : Fin 4) {z : ParA × ℝ} (hs : sin z.1.1 ≠ 0) (hc : cos z.1.1 ≠ 0)
    (hc2 : cos (z.1.1 / 2) ≠ 0) : ContDiffAt ℝ ⊤ (armP j) z := by
  fin_cases j
  · exact contDiffAt_armI hs
  · exact contDiffAt_armM hs hc hc2
  · exact contDiffAt_armIV hs hc hc2
  · exact contDiffAt_armV hs

theorem contDiffAt_armR (j : Fin 4) {z : ParA × ℝ} (hs : sin z.1.1 ≠ 0) (hc : cos z.1.1 ≠ 0)
    (hc2 : cos (z.1.1 / 2) ≠ 0) : ContDiffAt ℝ ⊤ (armR j) z := by
  have h := contDiffAt_armP j (z := (z.1, z.1.1 - z.2)) hs hc hc2
  exact h.comp z (f := fun z : ParA × ℝ => (z.1, z.1.1 - z.2)) (by fun_prop)

/-- The family `γ(θ) = (θ, c(θ))`. -/
def gam (θ : ℝ) : ParA := (θ, fivePhaseConstants θ)

theorem trig_ne {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    sin θ ≠ 0 ∧ cos θ ≠ 0 ∧ cos (θ / 2) ≠ 0 :=
  ⟨(sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne',
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩).ne',
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'⟩

/-- The phase of time `x` at angle `θ`. -/
def phaseIdx (θ x : ℝ) : Fin 4 :=
  if x ≤ (fivePhaseConstants θ).1 then 0
  else if x ≤ θ - (fivePhaseConstants θ).2.1 then 1
  else if x ≤ θ - (fivePhaseConstants θ).1 then 2 else 3

theorem arm5_eq_phase {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (x : ℝ) :
    arm5 θ x = armP (phaseIdx θ x) (gam θ, x) := by
  unfold arm5 fivePhaseArm phaseIdx
  split_ifs
  · rfl
  · exact fMid_eq_E hs hc _ _ _
  · exact fIV_eq_E hs hc _ _ _ _
  · rfl

theorem arm5_refl_eq_phase {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (x : ℝ) :
    arm5 θ (θ - x) = armR (phaseIdx θ (θ - x)) (gam θ, x) :=
  arm5_eq_phase hs hc (θ - x)

/-- A function defined by a comparison is continuous where both branches are and agree on
the switching locus. -/
theorem continuousAt_ite_le {X : Type*} [TopologicalSpace X] {u v A B : X → ℝ} {p : X}
    (hu : ContinuousAt u p) (hv : ContinuousAt v p) (hA : ContinuousAt A p)
    (hB : ContinuousAt B p) (heq : u p = v p → A p = B p) :
    ContinuousAt (fun q => if u q ≤ v q then A q else B q) p := by
  rcases lt_trichotomy (u p) (v p) with h | h | h
  · have hev : ∀ᶠ q in 𝓝 p, u q < v q :=
      (hu.prodMk hv).eventually (isOpen_lt continuous_fst continuous_snd |>.mem_nhds h)
    refine (hA.congr ?_)
    filter_upwards [hev] with q hq
    rw [if_pos hq.le]
  · intro U hU
    have hp : (if u p ≤ v p then A p else B p) = A p := if_pos h.le
    change U ∈ 𝓝 (if u p ≤ v p then A p else B p) at hU
    rw [hp] at hU
    have hU' : U ∈ 𝓝 (B p) := by rwa [← heq h]
    rw [Filter.mem_map]
    filter_upwards [Filter.mem_map.1 (hA hU), Filter.mem_map.1 (hB hU')] with q h1 h2
    simp only [mem_preimage] at h1 h2 ⊢
    split_ifs <;> assumption
  · have hev : ∀ᶠ q in 𝓝 p, v q < u q :=
      (hv.prodMk hu).eventually (isOpen_lt continuous_fst continuous_snd |>.mem_nhds h)
    have hp : (if u p ≤ v p then A p else B p) = B p := if_neg (not_le.2 h)
    refine (hB.congr ?_)
    filter_upwards [hev] with q hq
    rw [if_neg (not_le.2 hq)]

section Family

variable (pa : AcuteParameters)
include pa

theorem continuousAt_gam {θ₁ : ℝ} (h₀ : φStar < θ₁) (h₁ : θ₁ < π / 2) :
    ContinuousAt gam θ₁ :=
  continuousAt_id.prodMk
    ((continuousOn_fivePhaseConstants pa).continuousAt (Ioo_mem_nhds h₀ h₁))

/-- **The arm is jointly continuous along the family.** -/
theorem continuousAt_arm5 {θ₁ x₁ : ℝ} (h₀ : φStar < θ₁) (h₁ : θ₁ < π / 2) :
    ContinuousAt (fun q : ℝ × ℝ => arm5 q.1 q.2) (θ₁, x₁) := by
  have S := setup_of pa h₀ h₁
  have hγ : ContinuousAt (fun q : ℝ × ℝ => gam q.1) (θ₁, x₁) :=
    ContinuousAt.comp (x := (θ₁, x₁)) (f := Prod.fst) (g := gam) (continuousAt_gam pa h₀ h₁)
      continuousAt_fst
  have hm : ContinuousAt (fun q : ℝ × ℝ => (gam q.1, q.2)) (θ₁, x₁) :=
    hγ.prodMk continuousAt_snd
  obtain ⟨hs, hc, hc2⟩ := trig_ne S.h0 S.h1
  have hP : ∀ j, ContinuousAt (fun q : ℝ × ℝ => armP j (gam q.1, q.2)) (θ₁, x₁) := fun j =>
    ContinuousAt.comp (g := armP j) (contDiffAt_armP j (z := (gam θ₁, x₁)) hs hc hc2).continuousAt hm
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (θ₁, x₁), sin q.1 ≠ 0 ∧ cos q.1 ≠ 0 := by
    have : ∀ᶠ q : ℝ × ℝ in 𝓝 (θ₁, x₁), q.1 ∈ Ioo φStar (π / 2) :=
      continuousAt_fst.eventually (Ioo_mem_nhds h₀ h₁)
    filter_upwards [this] with q hq
    have := trig_ne ((φStar_pos pa).trans hq.1) hq.2
    exact ⟨this.1, this.2.1⟩
  have hcφ : ContinuousAt (fun q : ℝ × ℝ => (fivePhaseConstants q.1).1) (θ₁, x₁) :=
    (continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp hγ))
  have hcψ : ContinuousAt (fun q : ℝ × ℝ => (fivePhaseConstants q.1).2.1) (θ₁, x₁) :=
    (continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp
      (continuous_snd.continuousAt.comp hγ)))
  have hA1 : ContinuousAt (fun q : ℝ × ℝ => fMid q.1 (fivePhaseConstants q.1).1
      (fivePhaseConstants q.1).2.2 q.2) (θ₁, x₁) :=
    (hP 1).congr (by filter_upwards [hnear] with q hq using (fMid_eq_E hq.1 hq.2 _ _ _).symm)
  have hA2 : ContinuousAt (fun q : ℝ × ℝ => fIV q.1 (fivePhaseConstants q.1).1
      (fivePhaseConstants q.1).2.1 (fivePhaseConstants q.1).2.2 q.2) (θ₁, x₁) :=
    (hP 2).congr (by filter_upwards [hnear] with q hq using (fIV_eq_E hq.1 hq.2 _ _ _ _).symm)
  unfold arm5 fivePhaseArm
  refine continuousAt_ite_le continuousAt_snd hcφ (hP 0) ?_ ?_
  · refine continuousAt_ite_le continuousAt_snd (continuousAt_fst.sub hcψ) hA1 ?_ ?_
    · refine continuousAt_ite_le continuousAt_snd (continuousAt_fst.sub hcφ) hA2 (hP 3) ?_
      intro h
      simp only at h ⊢
      rw [h, sub_sub_cancel]
      exact S.junction
    · intro h
      simp only at h ⊢
      rw [if_pos (by rw [h]; linarith [S.φψ]), h]
      exact (fIV_self _ _ _ _).symm
  · intro h
    simp only at h ⊢
    rw [if_pos (by rw [h]; exact S.φ_lt_θψ.le), h]
    exact (fMid_self _ _ _).symm

end Family

/-! ## Differentiability and Lipschitz bounds at fixed time -/

/-- The velocity of the family, `γ'(θ₀) = (1, c'(θ₀))`. -/
def gamD (θ₀ : ℝ) : ParA := ((1 : ℝ), fderiv ℝ fivePhaseConstants θ₀ 1)

theorem eventually_le_iff {f g : ℝ → ℝ} {θ₀ : ℝ} (hf : ContinuousAt f θ₀)
    (hg : ContinuousAt g θ₀) (hne : f θ₀ ≠ g θ₀) :
    ∀ᶠ θ in 𝓝 θ₀, (f θ ≤ g θ ↔ f θ₀ ≤ g θ₀) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := (hf.prodMk hg).eventually (isOpen_lt continuous_fst continuous_snd |>.mem_nhds h)
    filter_upwards [this] with θ hθ
    exact ⟨fun _ => h.le, fun _ => hθ.le⟩
  · have := (hg.prodMk hf).eventually (isOpen_lt continuous_fst continuous_snd |>.mem_nhds h)
    filter_upwards [this] with θ hθ
    exact ⟨fun h' => absurd h' (not_le.2 hθ), fun h' => absurd h' (not_le.2 h)⟩

section Family2

variable (pa : AcuteParameters)
include pa

theorem hasStrictDerivAt_gam {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) :
    HasStrictDerivAt gam (gamD θ₀) θ₀ :=
  (hasStrictDerivAt_id θ₀).prodMk
    (hasStrictFDerivAt_fivePhaseConstants pa h₀ h₁).hasStrictDerivAt

theorem trig_ne_near {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) :
    ∀ᶠ θ in 𝓝 θ₀, sin θ ≠ 0 ∧ cos θ ≠ 0 := by
  filter_upwards [Ioo_mem_nhds h₀ h₁] with θ hθ
  have := trig_ne ((φStar_pos pa).trans hθ.1) hθ.2
  exact ⟨this.1, this.2.1⟩

/-- Off the breakpoints at `θ₀`, the phase of a continuously moving time does not change. -/
theorem phaseIdx_eventually {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {u : ℝ → ℝ}
    (hu : ContinuousAt u θ₀) (h1 : u θ₀ ≠ (fivePhaseConstants θ₀).1)
    (h2 : u θ₀ ≠ θ₀ - (fivePhaseConstants θ₀).2.1) (h3 : u θ₀ ≠ θ₀ - (fivePhaseConstants θ₀).1) :
    ∀ᶠ θ in 𝓝 θ₀, phaseIdx θ (u θ) = phaseIdx θ₀ (u θ₀) := by
  have hc := (continuousOn_fivePhaseConstants pa).continuousAt (Ioo_mem_nhds h₀ h₁)
  have hφ : ContinuousAt (fun θ => (fivePhaseConstants θ).1) θ₀ :=
    continuous_fst.continuousAt.comp hc
  have hψ : ContinuousAt (fun θ => (fivePhaseConstants θ).2.1) θ₀ :=
    continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp hc)
  have e1 := eventually_le_iff hu hφ h1
  have e2 := eventually_le_iff hu (continuousAt_id.sub hψ) h2
  have e3 := eventually_le_iff hu (continuousAt_id.sub hφ) h3
  filter_upwards [e1, e2, e3] with θ k1 k2 k3
  simp only [Pi.sub_apply, id] at k2 k3
  simp only [phaseIdx, k1, k2, k3]

/-- **The variation of the arm at fixed time**, off the breakpoints. -/
theorem hasDerivAt_arm5 {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {x : ℝ}
    (h1 : x ≠ (fivePhaseConstants θ₀).1) (h2 : x ≠ θ₀ - (fivePhaseConstants θ₀).2.1)
    (h3 : x ≠ θ₀ - (fivePhaseConstants θ₀).1) :
    HasDerivAt (fun θ => arm5 θ x)
      (fderiv ℝ (armP (phaseIdx θ₀ x)) (gam θ₀, x) (gamD θ₀, 0)) θ₀ := by
  have S := setup_of pa h₀ h₁
  obtain ⟨hs, hc, hc2⟩ := trig_ne S.h0 S.h1
  have hd := hasDerivAt_family (G := armP (phaseIdx θ₀ x)) (t := x)
    (hasStrictDerivAt_gam pa h₀ h₁).hasDerivAt
    ((contDiffAt_armP _ (z := (gam θ₀, x)) hs hc hc2).differentiableAt (by simp))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [trig_ne_near pa h₀ h₁,
    phaseIdx_eventually pa h₀ h₁ (u := fun _ => x) continuousAt_const h1 h2 h3] with θ hθ hj
  rw [arm5_eq_phase hθ.1 hθ.2, hj]

/-- **The variation of the arm at the reflected time**, off the breakpoints. -/
theorem hasDerivAt_arm5_refl {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {x : ℝ}
    (h1 : θ₀ - x ≠ (fivePhaseConstants θ₀).1) (h2 : θ₀ - x ≠ θ₀ - (fivePhaseConstants θ₀).2.1)
    (h3 : θ₀ - x ≠ θ₀ - (fivePhaseConstants θ₀).1) :
    HasDerivAt (fun θ => arm5 θ (θ - x))
      (fderiv ℝ (armR (phaseIdx θ₀ (θ₀ - x))) (gam θ₀, x) (gamD θ₀, 0)) θ₀ := by
  have S := setup_of pa h₀ h₁
  obtain ⟨hs, hc, hc2⟩ := trig_ne S.h0 S.h1
  have hd := hasDerivAt_family (G := armR (phaseIdx θ₀ (θ₀ - x))) (t := x)
    (hasStrictDerivAt_gam pa h₀ h₁).hasDerivAt
    ((contDiffAt_armR _ (z := (gam θ₀, x)) hs hc hc2).differentiableAt (by simp))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [trig_ne_near pa h₀ h₁,
    phaseIdx_eventually pa h₀ h₁ (u := fun θ => θ - x) (continuousAt_id.sub continuousAt_const)
      h1 h2 h3] with θ hθ hj
  rw [arm5_refl_eq_phase hθ.1 hθ.2, hj]

/-- **Uniform Lipschitz bounds for the arm along the family.** -/
theorem lipschitz_arm5 {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {K : Set ℝ}
    (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∃ ε > 0, Metric.ball θ₀ ε ⊆ Ioo φStar (π / 2) ∧ ∀ x ∈ K,
      LipschitzOnWith C (fun θ => arm5 θ x) (Metric.ball θ₀ ε) ∧
      LipschitzOnWith C (fun θ => arm5 θ (θ - x)) (Metric.ball θ₀ ε) := by
  have S := setup_of pa h₀ h₁
  obtain ⟨hs, hc, hc2⟩ := trig_ne S.h0 S.h1
  have hγ := hasStrictDerivAt_gam pa h₀ h₁
  have hP : ∀ j, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 θ₀, ∀ t ∈ K,
      LipschitzOnWith C (fun θ => armP j (gam θ, t)) s := fun j =>
    lipschitzOnWith_family hK hγ fun t _ =>
      (contDiffAt_armP j (z := (gam θ₀, t)) hs hc hc2).of_le le_top
  have hR : ∀ j, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 θ₀, ∀ t ∈ K,
      LipschitzOnWith C (fun θ => armR j (gam θ, t)) s := fun j =>
    lipschitzOnWith_family hK hγ fun t _ =>
      (contDiffAt_armR j (z := (gam θ₀, t)) hs hc hc2).of_le le_top
  choose CP sP hsP hLP using hP
  choose CR sR hsR hLR using hR
  set C : ℝ≥0 := Finset.univ.sup fun j => CP j ⊔ CR j
  have hCP : ∀ j, CP j ≤ C := fun j =>
    le_sup_left.trans (Finset.le_sup (f := fun j => CP j ⊔ CR j) (Finset.mem_univ j))
  have hCR : ∀ j, CR j ≤ C := fun j =>
    le_sup_right.trans (Finset.le_sup (f := fun j => CP j ⊔ CR j) (Finset.mem_univ j))
  have hmem : (⋂ j, sP j) ∩ (⋂ j, sR j) ∩ Ioo φStar (π / 2) ∈ 𝓝 θ₀ :=
    inter_mem (inter_mem (iInter_mem.2 hsP) (iInter_mem.2 hsR)) (Ioo_mem_nhds h₀ h₁)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hmem
  have hball : Metric.ball θ₀ ε ⊆ Ioo φStar (π / 2) := fun θ hθ => (hεs hθ).2
  have hoc : (Metric.ball θ₀ ε).OrdConnected := by
    rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  refine ⟨C, ε, hε, hball, fun x hx => ⟨?_, ?_⟩⟩
  · refine lipschitzOnWith_of_selection (P := fun j θ => armP j (gam θ, x)) Metric.isOpen_ball hoc
      ?_ (fun j => ((hLP j x hx).weaken (hCP j)).mono
        fun θ hθ => mem_iInter.1 (hεs hθ).1.1 j) ?_
    · intro θ hθ
      have hθ' := hball hθ
      exact ((continuousAt_arm5 pa (x₁ := x) hθ'.1 hθ'.2).comp
        (f := fun θ : ℝ => (θ, x)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    · intro θ hθ
      have hθ' := hball hθ
      have := trig_ne ((φStar_pos pa).trans hθ'.1) hθ'.2
      exact ⟨phaseIdx θ x, arm5_eq_phase this.1 this.2.1 x⟩
  · refine lipschitzOnWith_of_selection (P := fun j θ => armR j (gam θ, x)) Metric.isOpen_ball hoc
      ?_ (fun j => ((hLR j x hx).weaken (hCR j)).mono
        fun θ hθ => mem_iInter.1 (hεs hθ).1.2 j) ?_
    · intro θ hθ
      have hθ' := hball hθ
      exact ((continuousAt_arm5 pa (x₁ := θ - x) hθ'.1 hθ'.2).comp
        (f := fun θ : ℝ => (θ, θ - x))
        (continuousAt_id.prodMk (continuousAt_id.sub continuousAt_const))).continuousWithinAt
    · intro θ hθ
      have hθ' := hball hθ
      have := trig_ne ((φStar_pos pa).trans hθ'.1) hθ'.2
      exact ⟨phaseIdx θ (θ - x), arm5_refl_eq_phase this.1 this.2.1 x⟩

end Family2

end AngledSofa.AcuteMono
