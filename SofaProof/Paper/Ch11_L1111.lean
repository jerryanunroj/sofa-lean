import SofaProof.Acute.RotationBounds
import SofaProof.Acute.UniqTools
import SofaProof.Obtuse.Classify

/-!
# Lemma 11.1.1: reduction at the Hammersley area

We use the angle of the hallway in the frame of the sofa, `ϕ(σ) = ϑ(0) − ϑ(σ)` (Definition
3.1.1), with net rotation `ω = ϕ(1)`.

**Lemma 11.1.1 (Reduction at the Hammersley area).** Let `0 < θ ≤ π/2`. If a moving sofa `S` has
`|S| ≥ H(θ)`, every motion has `ω > 0` and a congruent copy of `S` rotates by `min(ω, θ)` in
standard position.

## Formalization

Motions are those of the specification (`IsMovingSofa θ s m`, Definition 1.1.2, starting at the
identity), not the general motions of Definition 3.1.1; only these are used later. Such a motion is written `m σ p = R_{ϑ(σ)} p + b(σ)`
with a continuous rotation angle `ϑ`, `ϑ(0) = 0` (such a `ϑ` exists by
`Sofa.exists_rotationAngle`, and it is unique since it is a continuous lift with fixed initial
value). The net rotation is `ω = ϑ(0) − ϑ(1) = −ϑ(1)`. We prove the lemma for every motion and
every such angle `ϑ`: `ω > 0`, and a translate of `s` (a congruent copy) is a sofa rotating by
`min(ω, θ)` in standard position (`Acute.IsStdSofa θ (min ω θ)`, Definition 5.2.1).

## Proof (as printed)

By Lemma 5.6.1, `H(θ) > 2/s > max{√2, 1/s}` (we use `1/s < H(θ)` and
`sec(θ/2) < H(θ)`). If `ϕ` reaches `(θ − π)/2`, the two normals are `u_{−θ/2}` and `u_{θ/2}`;
Lemma 3.3.3 gives `|S| ≤ sec(θ/2) < H(θ)`. Otherwise `ω ≤ 0` would put `θ − ω` in
`[θ, (θ + π)/2)`, giving `|S| ≤ max(1/s, sec(θ/2)) < H(θ)` by the exit bound of
Proposition 3.3.4. Both are impossible. By Lemma 3.2.1 the intermediate hallways are available up
to `min(ω, θ)`; translating the copy gives the end conditions of Definition 5.2.1
(`Acute.exists_translate_isStdSofa`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal unitInterval

/-- **Lemma 11.1.1** (Reduction at the Hammersley area). For `0 < θ ≤ π/2`, a moving sofa `s`
with `|s| ≥ H(θ)`, any motion `m` of it and its rotation angle `ϑ` (continuous, `ϑ(0) = 0`):
the net rotation `ω = −ϑ(1)` is positive, and a translate of `s` rotates by `min(ω, θ)` in
standard position. -/
theorem lemma1111 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) {s : Set ℝ²} {m : I → E(2)}
    (hm : IsMovingSofa θ s m) (hA : ENNReal.ofReal (hammersleyH θ) ≤ volume s)
    {ϑ : I → ℝ} (hϑc : Continuous ϑ) (hϑ0 : ϑ 0 = 0) (hϑ : ∀ r p, m r p = rot (ϑ r) p + m r 0) :
    0 < -ϑ 1 ∧ ∃ q : ℝ², IsStdSofa θ (min (-ϑ 1) θ) ((· + q) '' s) := by
  have hpi := pi_pos
  have hθπ : θ < π := by linarith
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  have hc : IsCompact s := hm.isCompact hθ0 hθπ
  have hne := hm.isConnected.nonempty
  have hP : s ⊆ Hstrip := fun p hp => by
    have := mem_firstArm.1 (hm.initial hp)
    exact ⟨this.2.1, this.2.2⟩
  set ω := -ϑ 1 with hω
  -- every turned position between `0` and `ω` is visited (proof of Lemma 3.2.1)
  have hvisit : ∀ t ∈ uIcc 0 ω, ∃ y, s ⊆ hallAt θ t y := by
    intro t ht
    have hcont : Continuous fun r => -ϑ r := hϑc.neg
    have hrange : uIcc (-ϑ 0) (-ϑ 1) ⊆ range fun r => -ϑ r := by
      rcases le_total (-ϑ 0) (-ϑ 1) with h | h
      · rw [uIcc_of_le h]; exact intermediate_value_univ 0 1 hcont
      · rw [uIcc_of_ge h]; exact intermediate_value_univ 1 0 hcont
    rw [hϑ0, neg_zero] at hrange
    obtain ⟨r, hr⟩ := hrange ht
    have hsub := subset_hallAt_of_image hsθ (hϑ r) (hm.subset_hallway r)
    simp only at hr
    rw [hr] at hsub
    exact ⟨_, hsub⟩
  have hexit := subset_exitStrip_of_image hsθ (hϑ 1) hm.final
  rw [← hω] at hexit
  -- the strict Hammersley bounds (Lemma 5.6.1)
  obtain ⟨hb1, hb2⟩ := hammersleyH_bounds_strict hθ0 hθ1
  have hfin : volume s ≠ ⊤ := hc.measure_lt_top.ne
  have hnot : ∀ c, c < hammersleyH θ → volume s ≤ ENNReal.ofReal c → False := fun c hc' h => by
    have h1 := hA.trans h
    rw [ENNReal.ofReal_le_ofReal_iff'] at h1
    rcases h1 with h1 | h1
    · linarith
    · have : 0 < 1 / sin θ := one_div_pos.2 (sin_pos_of_pos_of_lt_pi hθ0 hθπ)
      linarith
  -- `ω > 0`
  have hωpos : 0 < ω := by
    by_contra hω0
    push Not at hω0
    rcases le_or_gt ω ((θ - π) / 2) with hωb | hωb
    · -- the time `(θ − π)/2` is visited: Lemma 3.3.3
      obtain ⟨y, hy⟩ := hvisit ((θ - π) / 2) (by rw [uIcc_of_ge hω0]; exact ⟨hωb, by linarith⟩)
      exact hnot _ hb2 (lem333 θ hθ0 hθπ s y hc hP hy)
    · -- the exit bound of Proposition 3.3.4(b)
      have hΩ : s ∈ classOmega θ ω := ⟨⟨hc, hP, hvisit⟩, _, hexit⟩
      exact hnot _ (one_div_sin_lt_hammersleyH hθ0 hθ1 hω0 hωb)
        (prop334b θ ω hθ0 hθπ (by linarith) (by linarith) s hΩ)
  refine ⟨hωpos, ?_⟩
  rcases le_or_gt θ ω with hI | hI
  · -- `ω ≥ θ`: the initial strip supplies both end conditions
    rw [min_eq_right hI]
    have hs : Setup θ θ := ⟨hθ0, hθ1, hθ0, le_rfl⟩
    refine exists_translate_isStdSofa hs hc hm.isConnected hP
      (fun t ht => hvisit t (by rw [uIcc_of_le hωpos.le]; exact ⟨ht.1, ht.2.trans hI⟩))
      (fun p hp => ?_)
    rw [al_self, inner_u_pi_div_two]
    have := (supportFn_le_iff hc hne _ _).2 fun p hp => by
      rw [inner_u_pi_div_two]; exact (hP hp).2
    linarith [(hP hp).1]
  · -- `0 < ω < θ`: the exit strip supplies the condition at `α(ω)`
    rw [min_eq_left hI.le]
    have hsω : Setup θ ω := ⟨hθ0, hθ1, hωpos, hI.le⟩
    refine exists_translate_isStdSofa hsω hc hm.isConnected hP
      (fun t ht => hvisit t (by rw [uIcc_of_le hωpos.le]; exact ht)) (fun p hp => ?_)
    have := (supportFn_le_iff hc hne _ _).2 fun p hp => (hexit hp).2
    linarith [(hexit hp).1]

/-- **Lemma 11.1.1**, existence form: every motion of a moving sofa with `|s| ≥ H(θ)` has a
rotation angle, and for it the conclusions of `lemma1111` hold. -/
theorem lemma1111_exists {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) {s : Set ℝ²} {m : I → E(2)}
    (hm : IsMovingSofa θ s m) (hA : ENNReal.ofReal (hammersleyH θ) ≤ volume s) :
    ∃ ϑ : I → ℝ, Continuous ϑ ∧ ϑ 0 = 0 ∧ (∀ r p, m r p = rot (ϑ r) p + m r 0) ∧
      0 < -ϑ 1 ∧ ∃ q : ℝ², IsStdSofa θ (min (-ϑ 1) θ) ((· + q) '' s) := by
  obtain ⟨ϑ, hϑc, hϑ0, hϑ⟩ := exists_rotationAngle hm.continuous hm.zero
  exact ⟨ϑ, hϑc, hϑ0, hϑ, lemma1111 hθ0 hθ1 hm hA hϑc hϑ0 hϑ⟩

end AngledSofa.Paper
