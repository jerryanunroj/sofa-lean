import SofaProof.Paper.Ch15L1532Num

/-!
# Lemma 15.3.2: area bounds at the comparison angle

Lemma 15.3.2 of the paper: with `h₊ = √3 − 1`, `θ₊ = arccos(−h₊)`, `u₀ = √3`,
`A₀ = A₃(θ₊, u₀)` and `D = −H₃(θ₊, u₀)`,
`T(3π/4) < √(2√3) < A₀ + m(u₀)D < G₃(θ₊) < A₀ + m(2)D < T(θ₊)` (15.24).

Here `A₃` is the trial area (15.22) (`A3`), `m` the marginal area (15.23) (`mslope`), `H₃` the
excess time (`Theta3.H3`), `G₃` the three-phase area at the match (`ThreePhaseMatch.G3`) and
`T = Tarea` the teardrop area. Proved as `lemma_15_3_2 : Lemma1532`.

* The two inner comparisons integrate (15.23) over the missing time (`integrate_mslope` in
  `Ch15L1532Area.lean`), using `G₃(θ₊) = A₃(θ₊, U)` (`G3_eq_A3`, (15.22) at the match),
  `H₃(θ₊, U) = 0` and `√3 < U ≤ 2` (`Uspeed_θplus_bounds`).
* The outer comparisons are numerical (`Ch15L1532Num.lean`).
* `theta_c_bounds`: the use of the lemma, `3π/4 < θc < θ₊`, with the strict decrease of `G₃ − T`.
* `Lemma1532Outer` (the chain without the two intermediate quantities) is kept as a corollary.
-/

noncomputable section

namespace AngledSofa.Paper.L1532

open Real Set AngledSofa.ThreePhaseMatch AngledSofa.Theta3

/-- `h₊ = √3 − 1` (Section 15.3.2). -/
def hplus : ℝ := √3 - 1

/-- `θ₊ = arccos(−h₊)` is the angle `θplus` of `Theta3/Main.lean`. -/
lemma θplus_eq_arccos_hplus : θplus = arccos (-hplus) := by
  unfold θplus hplus; ring_nf

/-- The trial speed `u₀ = √3`. -/
def u0 : ℝ := √3

/-- `A₀ = A₃(θ₊, u₀)`. -/
def A0 : ℝ := A3 θplus u0

/-- The missing time `D = −H₃(θ₊, u₀)`. -/
def Dmiss : ℝ := -H3 θplus u0

/-- `D > 0` (stated before Lemma 15.3.2). -/
theorem Dmiss_pos : 0 < Dmiss := D_pos

/-- **Lemma 15.3.2** (Area bounds at the comparison angle), the chain (15.24):
`T(3π/4) < √(2√3) < A₀ + m(u₀)D < G₃(θ₊) < A₀ + m(2)D < T(θ₊)`. -/
def Lemma1532 : Prop :=
  Tarea (3 * π / 4) < √(2 * √3) ∧
    √(2 * √3) < A0 + mslope θplus u0 * Dmiss ∧
    A0 + mslope θplus u0 * Dmiss < G3 θplus ∧
    G3 θplus < A0 + mslope θplus 2 * Dmiss ∧
    A0 + mslope θplus 2 * Dmiss < Tarea θplus

/-- The two inner comparisons of (15.24), by integrating (15.23) over the missing time. -/
theorem inner_bounds :
    A0 + mslope θplus u0 * Dmiss < G3 θplus ∧ G3 θplus < A0 + mslope θplus 2 * Dmiss := by
  obtain ⟨hθ1, hθ2⟩ := θplus_obtuse
  obtain ⟨r1, r2⟩ := r3_bounds
  obtain ⟨hU1, hU2⟩ := Uspeed_θplus_bounds
  have hG : G3 θplus = A3 θplus (Uspeed θplus) :=
    G3_eq_A3 hθ1 hθ2 (by rw [dd_θplus]; linarith)
  have hH : H3 θplus (Uspeed θplus) = 0 := H3_Uspeed hθ1 hθ2
  have hQ : 0 < Q3 θplus (Uspeed θplus) := Q3_θplus_pos (by linarith) hU2
  obtain ⟨k1, k2⟩ := integrate_mslope hθ1 hθ2 (v := √3) (w := Uspeed θplus) (by linarith) hU1 hQ
  have hD := D_pos
  have hm : mslope θplus (Uspeed θplus) ≤ mslope θplus 2 := by
    rcases hU2.lt_or_eq with h | h
    · exact (mslope_lt hθ1 hθ2 (by linarith) h).le
    · rw [h]
  have hm' : mslope θplus (Uspeed θplus) * -H3 θplus (√3) ≤ mslope θplus 2 * -H3 θplus (√3) :=
    mul_le_mul_of_nonneg_right hm hD.le
  rw [hH] at k1 k2
  unfold A0 Dmiss u0
  rw [hG]
  constructor <;> linarith

/-- **Lemma 15.3.2**, proved. -/
theorem lemma_15_3_2 : Lemma1532 := by
  obtain ⟨i1, i2⟩ := inner_bounds
  exact ⟨Tarea_three_pi_div_four_lt, floor_lt_lower, i1, i2,
    upper_lt.trans Tarea_θplus_gt⟩

/-- The outer chain of (15.24), `T(3π/4) < √(2√3) < G₃(θ₊) < T(θ₊)`. -/
def Lemma1532Outer : Prop :=
  Tarea (3 * π / 4) < sqrt (2 * sqrt 3) ∧ sqrt (2 * sqrt 3) < G3 θplus ∧ G3 θplus < Tarea θplus

theorem lemma1532Outer : Lemma1532Outer := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lemma_15_3_2
  exact ⟨h1, h2.trans h3, h4.trans h5⟩

lemma sqrt3_bounds : 4 / 3 < sqrt 3 ∧ sqrt 3 < 9 / 5 := by
  have h := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 := sqrt_nonneg 3
  constructor <;> nlinarith

lemma three_pi_div_four_eq : 3 * π / 4 = arccos (-(sqrt 2 / 2)) := by
  have hc : cos (3 * π / 4) = -(sqrt 2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  rw [← hc, arccos_cos (by positivity) (by linarith [pi_pos])]

lemma sqrt2_bounds : 7 / 5 < sqrt 2 ∧ sqrt 2 < 3 / 2 := by
  have h := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := sqrt_nonneg 2
  constructor <;> nlinarith

lemma three_pi_div_four_lt_θplus : 3 * π / 4 < θplus := by
  obtain ⟨a1, a2⟩ := sqrt3_bounds
  obtain ⟨b1, b2⟩ := sqrt2_bounds
  rw [three_pi_div_four_eq, θplus]
  -- `1 − √3 < −√2/2` since `(√3 − 1)² = 4 − 2√3 > 1/2`
  have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h2 := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine arccos_lt_arccos (by linarith) ?_ (by linarith)
  nlinarith

lemma three_pi_div_four_mem : 3 * π / 4 ∈ threePhaseRange := by
  obtain ⟨b1, b2⟩ := sqrt2_bounds
  rw [three_pi_div_four_eq]
  exact ⟨arccos_le_arccos (by linarith), arccos_le_arccos (by linarith)⟩

lemma θplus_mem : θplus ∈ threePhaseRange := by
  obtain ⟨a1, a2⟩ := sqrt3_bounds
  rw [θplus]
  exact ⟨arccos_le_arccos (by linarith), arccos_le_arccos (by linarith)⟩

/-- **The use of Lemma 15.3.2**: given the outer chain and the strict decrease of `G₃`
(`g3StrictAnti`), the crossing angle satisfies `3π/4 < θc < θ₊`. -/
theorem theta_c_bounds_of (h : Lemma1532Outer) : 3 * π / 4 < θc ∧ θc < θplus := by
  obtain ⟨h1, h2, h3⟩ := h
  have hG := g3StrictAnti
  have hgap := gap_strictAntiOn hG
  have hc := θc_mem hG
  have hc0 := G3_θc hG
  have hm1 := three_pi_div_four_mem
  have hm2 := θplus_mem
  have hlt := three_pi_div_four_lt_θplus
  have hG34 := hG hm1 hm2 hlt
  constructor
  · by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hl | he
    · have := hgap hc hm1 hl
      simp only at this
      linarith
    · rw [he] at hc0
      linarith
  · by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hl | he
    · have := hgap hm2 hc hl
      simp only at this
      linarith
    · rw [← he] at hc0
      linarith

/-- (15.27), first part: `3π/4 < θc < θ₊`, from Lemma 15.3.2. -/
theorem theta_c_bounds : 3 * π / 4 < θc ∧ θc < θplus := theta_c_bounds_of lemma1532Outer

end AngledSofa.Paper.L1532
