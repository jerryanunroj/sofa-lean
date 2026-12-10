import SofaProof.Paper.Ch10_G107Red
import SofaProof.Paper.Ch10_G107Five
import SofaProof.Final

/-!
# Theorem 10.7.1: Guttesen's conjecture

**Theorem 10.7.1 (Guttesen's conjecture).** Let `0 < θ ≤ π/2`.

(a) If `θ ≤ φ*`, Guttesen's path is `q = q_{K_θ} + (τ, 0)`. It is the only path in the phase
`(0,0;1)` with `q(0) = 0` satisfying (C1) and (C2), and his closed form satisfies them. Moreover
`S(q) = S_θ + (τ, 0)`.

(b) If `φ* < θ ≤ π/2`, the shooting conditions (C1)–(C3) have exactly one solution with
`0 < φ < ψ < θ/2`. It equals the solution of Theorem 10.5.1, `q = q_K + (τ, 0)` for the
five-phase cap `K` of Definition 10.2.3, and `S(q) = G_θ + (τ, 0)`.

Consequently, Guttesen's sofa exists for every `0 < θ ≤ π/2`, it is a translate of `G_θ`, it is
an optimal moving sofa of area `μ(θ)`, and it is unique up to congruence.

## Frames

Guttesen's paths start at `q(0) = 0`, so the outer corner starts at `y(0) = w(0) = (τ, 1)`: the
frame of the specification, whose sofas (`onePhaseSofa θ`, `fivePhaseSofa`, `G θ`) are the
paper's sofas translated by `(τ, 0)` (`SofaStatement/Challenge.lean`). The caps of the paper
(`K_θ = cap841K θ θ` of Proposition 8.4.1, the five-phase cap of Definition 10.2.3) are normalized
by `y(0) = (0, 1)`. Hence the translations by `(τ, 0)` in the statement, and `G θ` (of the
specification) is the printed `G_θ + (τ, 0)`.

## The paths

* `IsReducedBranch θ q`: the reduced branch (phase `(0,0;1)` on `[0, θ]`, `q(0) = 0`, Guttesen's
  closed-form initial velocity); `ShootC1`, `ShootC2`, `ShootC3`, `Shooting`: (C1)–(C3), for the
  half path on `[0, θ/2]` (`Ch10_G107Defs.lean`). Its explicit solution is
  `redPath θ = innerCorner θ f_θ` (`Ch10_G107Red.lean`).
* `IsFiveBranch θ φ ψ q`: the five-phase branch with cuts `φ < ψ` (Guttesen's `a, b`), the phases
  `(1,0;0)`, `(1,0;1)`, `(0,0;1)` on `[0, θ/2]` and the mirror image on `[θ/2, θ]`. A *solution of
  (C1)–(C3)* is a triple `(φ, ψ, q'(0))` of unknowns of the shooting problem for which a
  five-phase branch with these cuts and this initial velocity satisfies (C1)–(C3). The corner
  path of the five-phase arm with cuts `φ, ψ` is `fivePath θ φ ψ` (`Ch10_G107Five.lean`).
* `IsGuttesenPath θ q`: Guttesen's path for the angle `θ`, the reduced branch for `θ ≤ φ*` and a
  five-phase branch solving (C1)–(C3) for `θ > φ*`. Guttesen's sofa is `S(q) = sofa θ q`.

## Main statements

* `theorem1071a`: Theorem 10.7.1(a).
* `theorem1071b`: Theorem 10.7.1(b).
* `theorem1071_consequently`: the final sentence, with the optimality and the uniqueness up to
  congruence taken from the Main Theorem (`AngledSofa.fullStatement`, parts (a), (b), (e), and
  `paperConstant = sofaConstant`).
-/

noncomputable section

namespace AngledSofa.Paper.G107

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Paper FivePhase
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-- **Theorem 10.7.1(a).** For `0 < θ ≤ φ*`:
* his path is `q = q_{K_θ} + (τ, 0)`: every reduced branch (Guttesen's closed form: phase
  `(0,0;1)`, `q(0) = 0`, his initial velocity) equals `redPath θ` on `[0, θ]`, and
  `redPath θ = q_{K_θ} + (τ, 0)` on `[0, θ]`, with `K_θ = cap841K θ θ` the cap of
  Proposition 8.4.1;
* `redPath θ` is a reduced branch (his closed form) and satisfies (C1) and (C2);
* it is the only `C¹` path on `[0, θ]` in the phase `(0,0;1)` with `q(0) = 0` satisfying (C1) and
  (C2) (no initial velocity assumed);
* every reduced branch satisfies (C1), (C2), and `S(q) = S_θ + (τ, 0)`:
  `S(q) = (K_θ ∖ N(K_θ)) + (τ, 0)`, which is the specification's `onePhaseSofa θ`; its area is
  `A₁(θ)` (his area formula). -/
theorem theorem1071a (h0 : 0 < θ) (hφ : θ ≤ φStar) :
    IsReducedBranch θ (redPath θ) ∧ ShootC1 θ (redPath θ) ∧ ShootC2 θ (redPath θ) ∧
    (∀ t ∈ Icc 0 θ, redPath θ t = innerC θ (cap841K θ θ) t + !₂[tan (θ / 2), 0]) ∧
    (∀ q : ℝ → ℝ², IsReducedBranch θ q → ∀ t ∈ Icc 0 θ, q t = redPath θ t) ∧
    (∀ q : ℝ → ℝ², q 0 = 0 → ContDiffOn ℝ 1 q (Icc 0 θ) → PhaseODE θ GPhase.p001 q 0 θ →
      ShootC1 θ q → ShootC2 θ q → ∀ t ∈ Icc 0 θ, q t = redPath θ t) ∧
    (∀ q : ℝ → ℝ², IsReducedBranch θ q →
      ShootC1 θ q ∧ ShootC2 θ q ∧
      (∀ t ∈ Icc 0 θ, q t = innerC θ (cap841K θ θ) t + !₂[tan (θ / 2), 0]) ∧
      sofa θ q = (· + !₂[tan (θ / 2), 0]) '' (cap841K θ θ \ nicheθ θ θ (cap841K θ θ)) ∧
      sofa θ q = onePhaseSofa θ ∧ volume (sofa θ q) = ENNReal.ofReal (A₁ θ)) := by
  have h1 : θ < π / 2 := lt_of_le_of_lt hφ φStar_lt_pi_div_two'
  obtain ⟨hC1, hC2⟩ := g107_redPath_shooting h0 h1
  refine ⟨g107_redPath_isReducedBranch h0 h1, hC1, hC2,
    fun t ht => g107_redPath_eq_innerC h0 h1 ht, fun q hq => g107_red_unique_vel0 h0 h1 hq,
    fun q hq0 hq hode hc1 hc2 => g107_red_unique h0 h1 hq0 hq hode hc1 hc2, fun q hq => ?_⟩
  have he := g107_red_unique_vel0 h0 h1 hq
  have hc := g107_shootC12_congr h0 (q := q) (p := redPath θ)
    fun t ht => he t ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨s1, s2⟩ := g107_red_sofa h0 h1 he
  refine ⟨hc.1.2 hC1, hc.2.2 hC2,
    fun t ht => (he t ht).trans (g107_redPath_eq_innerC h0 h1 ht), s1, s2, ?_⟩
  rw [s1, t813cap_volume_translate]
  exact (t813cap_first h0 hφ).2.2.2.2.2

/-- **Theorem 10.7.1(b).** For `φ* < θ ≤ π/2`:
* (C1)–(C3) have exactly one solution `(φ, ψ, q'(0))` with `0 < φ < ψ < θ/2` (the cuts are part
  of `IsFiveBranch`);
* every solution has `(φ, ψ, λ) = fivePhaseConstants θ` with `λ = lamOf θ φ ψ`: the solution of
  Theorem 10.5.1;
* the path is determined: it is the corner path `fivePath θ φ ψ` of the five-phase arm on
  `[0, θ]`;
* the five-phase cap `K` of Definition 10.2.3 (cuts `φ, ψ`, `y(0) = (0, 1)`) exists and is unique,
  and `q = q_K + (τ, 0)` on `[0, θ]`;
* `S(q) = G_θ + (τ, 0)`: `S(q) = (K ∖ N(K)) + (τ, 0)`, which is the specification's `G θ`. -/
theorem theorem1071b (hθ : φStar < θ) (h1 : θ ≤ π / 2) :
    (∃! p : ℝ × ℝ × ℝ², ∃ q : ℝ → ℝ², IsFiveBranch θ p.1 p.2.1 q ∧
      HasDerivWithinAt q p.2.2 (Icc 0 (θ / 2)) 0 ∧ Shooting θ p.1 p.2.1 q) ∧
    ∀ (φ ψ : ℝ) (q : ℝ → ℝ²), IsFiveBranch θ φ ψ q → Shooting θ φ ψ q →
      (φ, ψ, lamOf θ φ ψ) = fivePhaseConstants θ ∧
      (∀ t ∈ Icc 0 θ, q t = fivePath θ φ ψ t) ∧
      (∃! K : Set ℝ², IsFivePhaseCap θ φ ψ K ∧ outerC θ K 0 = FiveSofa.pt 0 1) ∧
      (∀ K : Set ℝ², IsFivePhaseCap θ φ ψ K → outerC θ K 0 = FiveSofa.pt 0 1 →
        (∀ t ∈ Icc 0 θ, q t = innerC θ K t + !₂[tan (θ / 2), 0]) ∧
        sofa θ q = (· + !₂[tan (θ / 2), 0]) '' (K \ nicheθ θ θ K)) ∧
      sofa θ q = G θ := by
  have h0 : 0 < θ := φStar_pos'.trans hθ
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hf0 := fun φ ψ (hφ : 0 < φ) (hφψ : φ < ψ) (hψ : ψ < θ / 2) =>
    g107_continuous_fiveArm h0 h1 hφ hφψ hψ
  have hmain : ∀ (φ ψ : ℝ) (q : ℝ → ℝ²), IsFiveBranch θ φ ψ q → Shooting θ φ ψ q →
      (φ, ψ, lamOf θ φ ψ) = fivePhaseConstants θ ∧
      (∀ t ∈ Icc 0 θ, q t = fivePath θ φ ψ t) ∧
      (∃! K : Set ℝ², IsFivePhaseCap θ φ ψ K ∧ outerC θ K 0 = FiveSofa.pt 0 1) ∧
      (∀ K : Set ℝ², IsFivePhaseCap θ φ ψ K → outerC θ K 0 = FiveSofa.pt 0 1 →
        (∀ t ∈ Icc 0 θ, q t = innerC θ K t + !₂[tan (θ / 2), 0]) ∧
        sofa θ q = (· + !₂[tan (θ / 2), 0]) '' (K \ nicheθ θ θ K)) ∧
      sofa θ q = G θ := by
    intro φ ψ q hB hS
    obtain ⟨hc, hq⟩ := g107_five_solution hθ h1 hB hS
    obtain ⟨K₀, hK₀, -⟩ := prop1052_existsUnique_cap' hθ h1 hB.hφ hB.hφψ hB.hψ
    refine ⟨hc, hq, prop1052_existsUnique_cap' hθ h1 hB.hφ hB.hφψ hB.hψ, fun K hK hy => ?_,
      ((g107_five_cap hθ h1 hc hK₀.1 hK₀.2).2 q hq).2⟩
    obtain ⟨e1, e2⟩ := g107_five_cap hθ h1 hc hK hy
    exact ⟨fun t ht => (hq t ht).trans (e1 t ht), (e2 q hq).1⟩
  refine ⟨?_, hmain⟩
  obtain ⟨hφ, hφψ, hψ, -⟩ := g107_fiveConstants hθ h1
  set c := fivePhaseConstants θ
  have hD0 : UniqueDiffWithinAt ℝ (Icc 0 (θ / 2)) 0 := g107_uniqueDiffWithinAt_half h0
    ⟨le_rfl, by linarith⟩
  refine ⟨(c.1, c.2.1, symVel θ (fivePhaseArm θ c.1 c.2.1 (lamOf θ c.1 c.2.1)) 0),
    ⟨fivePath θ c.1 c.2.1, (g107_fivePath_solution hθ h1).1,
      (g107_hasDerivAt_innerCorner hs (hf0 _ _ hφ hφψ hψ) 0).hasDerivWithinAt,
      (g107_fivePath_solution hθ h1).2⟩, ?_⟩
  rintro ⟨φ, ψ, v⟩ ⟨q, hB, hv, hS⟩
  obtain ⟨hc, hq⟩ := g107_five_solution hθ h1 hB hS
  have e1 : φ = c.1 := congrArg Prod.fst hc
  have e2 : ψ = c.2.1 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) hc
  subst e1 e2
  have hqD : ∀ t ∈ Icc 0 (θ / 2), q t = fivePath θ c.1 c.2.1 t :=
    fun t ht => hq t ⟨ht.1, by linarith [ht.2]⟩
  have hv' : HasDerivWithinAt (fivePath θ c.1 c.2.1) v (Icc 0 (θ / 2)) 0 :=
    hv.congr (fun t ht => (hqD t ht).symm) (hqD 0 ⟨le_rfl, by linarith⟩).symm
  have := hv'.derivWithin hD0
  rw [fivePath, g107_derivWithin_innerCorner hs (hf0 _ _ hφ hφψ hψ) hD0] at this
  simp only [this]

/-- **Guttesen's path** for the angle `θ` (Section 10.7): the reduced branch for
`θ ≤ φ*`, and a five-phase branch solving the shooting conditions (C1)–(C3) for `θ > φ*`.
Guttesen's sofa is `S(q) = sofa θ q`. -/
def IsGuttesenPath (θ : ℝ) (q : ℝ → ℝ²) : Prop :=
  (θ ≤ φStar ∧ IsReducedBranch θ q) ∨
    (φStar < θ ∧ ∃ φ ψ : ℝ, IsFiveBranch θ φ ψ q ∧ Shooting θ φ ψ q)

/-- Guttesen's sofa is `G θ`, the specification's `G_θ + (τ, 0)`. -/
theorem g107_guttesen_sofa (h0 : 0 < θ) (h1 : θ ≤ π / 2) {q : ℝ → ℝ²}
    (hq : IsGuttesenPath θ q) : sofa θ q = G θ := by
  rcases hq with ⟨hφ, hB⟩ | ⟨hφ, φ, ψ, hB, hS⟩
  · rw [G, if_pos hφ]
    exact ((theorem1071a h0 hφ).2.2.2.2.2.2 q hB).2.2.2.2.1
  · exact ((theorem1071b hφ h1).2 φ ψ q hB hS).2.2.2.2

/-- Guttesen's path exists for every `0 < θ ≤ π/2`. -/
theorem g107_guttesen_exists (h0 : 0 < θ) (h1 : θ ≤ π / 2) : ∃ q, IsGuttesenPath θ q := by
  rcases le_or_gt θ φStar with hφ | hφ
  · exact ⟨redPath θ, Or.inl ⟨hφ, (theorem1071a h0 hφ).1⟩⟩
  · obtain ⟨p, ⟨q, hB, -, hS⟩, -⟩ := (theorem1071b hφ h1).1
    exact ⟨q, Or.inr ⟨hφ, p.1, p.2.1, hB, hS⟩⟩

/-- **Theorem 10.7.1, final sentence.** For every `0 < θ ≤ π/2`:
* Guttesen's sofa exists: there is a Guttesen path `q`;
* it is a translate of `G_θ`: `S(q) = G θ = G_θ + (τ, 0)` for every Guttesen path (for
  `θ ≤ φ*`, `G_θ = S_θ`; the explicit forms `(K ∖ N(K)) + (τ, 0)` are in `theorem1071a` and
  `theorem1071b`);
* it is an optimal moving sofa of area `μ(θ)`: it moves through the hallway, and its area is
  `μ(θ) = sofaConstant θ`, which is also the supremum `paperConstant θ` over the unpositioned
  sofas of the introduction;
* it is unique up to congruence: an unpositioned sofa of the introduction has area `μ(θ)` if and
  only if it is congruent to `S(q)`.

The last three items are the Main Theorem (parts (a), (b), (e)) for `G θ`. -/
theorem theorem1071_consequently (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    (∃ q, IsGuttesenPath θ q) ∧
    (∀ q, IsGuttesenPath θ q → sofa θ q = G θ) ∧
    (∀ q, IsGuttesenPath θ q →
      (∃ m, IsMovingSofa θ (sofa θ q) m) ∧ volume (sofa θ q) = sofaConstant θ) ∧
    paperConstant θ = sofaConstant θ ∧
    (∀ q, IsGuttesenPath θ q → ∀ s : Set ℝ², IsPaperSofa θ s →
      (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' sofa θ q)) := by
  obtain ⟨-, -, -, -, -, hpc, ha, hb, -, -, he, -⟩ := fullStatement.1
  have hG : (∃ m, IsMovingSofa θ (G θ) m) ∧ volume (G θ) = sofaConstant θ := by
    rcases le_or_gt θ φStar with hφ | hφ
    · exact ⟨(ha θ h0 hφ).1, (ha θ h0 hφ).2.1⟩
    · exact hb θ hφ h1
  refine ⟨g107_guttesen_exists h0 h1, fun q hq => g107_guttesen_sofa h0 h1 hq, fun q hq => ?_,
    hpc θ h0 (by linarith [pi_pos]), fun q hq s hs => ?_⟩
  · rw [g107_guttesen_sofa h0 h1 hq]; exact hG
  · rw [g107_guttesen_sofa h0 h1 hq]; exact (he θ s hs).1 h0 h1

end AngledSofa.Paper.G107
