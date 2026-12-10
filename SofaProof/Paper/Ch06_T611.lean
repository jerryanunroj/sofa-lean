import Sofa.Nef
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Theorem 6.1.1 (first variation of simple Nef polygons)

A Boolean function `E : {0, 1}ⁿ → {0, 1}` is monotone if `Pᵢ ≤ Qᵢ` for all `i` implies
`E(P) ≤ E(Q)`. For half-planes `H₁, …, Hₙ` (each open or closed) put
`E(H₁, …, Hₙ) = {p : E(1_{H₁}(p), …, 1_{Hₙ}(p)) = 1}`. If `E` is monotone and the boundary lines
`l₁, …, lₙ` are pairwise distinct, `X = E(H₁, …, Hₙ)` is a simple Nef polygon.

**Theorem 6.1.1.** Let `X = E(H₁, …, Hₙ)` be a bounded simple Nef polygon with
`Hᵢ = H⁻(φᵢ, hᵢ)` or `H⁻°(φᵢ, hᵢ)`. Fix `i`, and let `X′_δ` be obtained by replacing `Hᵢ` with the
same kind of half-plane at level `hᵢ + δ`. Then for `|δ|` small,
`|X′_δ| = |X| + H¹(∂X ∩ lᵢ) δ + O_{E,H₁,…,Hₙ}(δ²)`.

## Formalization

We use sofa-formal's Nef sets:
* `Sofa.HP` is a half-plane `{p · u_φ ≤ h}` or `{p · u_φ < h}`;
* `Sofa.nefSet E H` is `E(H₁, …, Hₙ)` for `E : (ι → Prop) → Prop` over any finite index type;
* `Sofa.MonotoneBool E` is monotonicity;
* `Sofa.pushed H i δ` replaces `Hᵢ` by the same kind of half-plane at level `hᵢ + δ`.

The boundary line of `H` is `thm611_line H = {p · u_φ = h}`, `∂X` is `frontier X`, and `H¹` is
the one-dimensional Hausdorff measure `μH[1]`.

`thm611` states the theorem with explicit constants: there are `C` and `δ₀ > 0` such that
`||X′_δ| − |X| − H¹(∂X ∩ lᵢ) δ| ≤ C δ²` for `|δ| < δ₀`. It also proves that `H¹(∂X ∩ lᵢ)`, `|X|`
and every `|X′_δ|` with `|δ| < δ₀` are finite, so the real-valued identity involves no junk
values. The constants depend only on `H` (hence on `E` and `H₁, …, Hₙ`, as printed).

## Proof (as printed)

Moving the line changes membership only in the swept strip, so `|X′_δ| − |X| = ∫₀^δ L(x) dx`,
where `L(x)` is the length of the slice, along the line at level `hᵢ + x`, of the switching set
`W` on which `E` with input `i` on and off differ (`Sofa.volume_pushed_sdiff`). Away from the
finitely many intersections on `lᵢ`, `D(0, y) = 1` exactly at boundary points of `X`
(`thm611_mem_frontier_iff`), so `L(0) = H¹(∂X ∩ lᵢ)` (`thm611_L0`). Near `x = 0` the other
parallel lines change no input, and every transverse line cuts the slice at an affine function
of `x`, so `L(x) = L(0) + O(|x|)` (`thm611_slice_symmDiff`, via `Sofa.volume_slice_symmDiff_le`).
Integrating proves the formula (`thm611_integral_bounds`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace ENNReal symmDiff EuclideanGeometry

/-- The boundary line `{p · u_φ = h}` of a half-plane. -/
def thm611_line (H : HP) : Set ℝ² := {p | ⟪p, u H.θ⟫ = H.c}

/-! ## Elementary facts -/

/-- Distinct parallel lines: if `l' ≠ l` and `u_{φ'} ∥ u_φ`, then `h cos(φ' − φ) ≠ h'`. -/
theorem thm611_par_ne {G G' : HP} (hne : thm611_line G' ≠ thm611_line G)
    (hsin : sin (G'.θ - G.θ) = 0) : G.c * cos (G'.θ - G.θ) ≠ G'.c := by
  intro heq
  apply hne
  have hc2 : cos (G'.θ - G.θ) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq (G'.θ - G.θ)]
  have hc0 : cos (G'.θ - G.θ) ≠ 0 := by intro h; rw [h] at hc2; norm_num at hc2
  ext p
  have hp : ⟪p, u G'.θ⟫ = ⟪p, u G.θ⟫ * cos (G'.θ - G.θ) := by
    conv_lhs => rw [decomp_u_v G.θ p]
    rw [inner_rotCoord_u, hsin, mul_zero, add_zero]
  simp only [thm611_line, mem_ofPred_eq]
  rw [hp, ← heq]
  constructor
  · intro h; exact mul_right_cancel₀ hc0 h
  · intro h; rw [h]

/-- Membership in a half-plane is unchanged by a move smaller than the distance to its line. -/
theorem thm611_mem_iff_of_near (G : HP) {p q : ℝ²}
    (h : |⟪q - p, u G.θ⟫| < |⟪p, u G.θ⟫ - G.c|) : G.mem q ↔ G.mem p := by
  rw [inner_sub_left] at h
  rcases lt_trichotomy ⟪p, u G.θ⟫ G.c with hl | he | hg
  · have : ⟪q, u G.θ⟫ < G.c := by
      rw [abs_of_neg (by linarith : ⟪p, u G.θ⟫ - G.c < 0)] at h
      linarith [le_abs_self (⟪q, u G.θ⟫ - ⟪p, u G.θ⟫)]
    exact ⟨fun _ => HP.mem_of_inner_lt hl, fun _ => HP.mem_of_inner_lt this⟩
  · rw [he, sub_self, abs_zero] at h; exact absurd h (not_lt.2 (abs_nonneg _))
  · have : G.c < ⟪q, u G.θ⟫ := by
      rw [abs_of_pos (by linarith : 0 < ⟪p, u G.θ⟫ - G.c)] at h
      linarith [neg_abs_le (⟪q, u G.θ⟫ - ⟪p, u G.θ⟫)]
    exact ⟨fun h' => absurd h' (HP.not_mem_of_inner this),
      fun h' => absurd h' (HP.not_mem_of_inner hg)⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : (ι → Prop) → Prop} {H : ι → HP}

omit [Fintype ι] [DecidableEq ι] in
theorem thm611_E_iff (hE : MonotoneBool E) {P Q : ι → Prop} (h : ∀ j, P j ↔ Q j) :
    E P ↔ E Q :=
  ⟨hE P Q fun j => (h j).1, hE Q P fun j => (h j).2⟩

omit [Fintype ι] in
theorem thm611_E_update (hE : MonotoneBool E) (P : ι → Prop) (i : ι) {b b' : Prop}
    (h : b → b') : E (Function.update P i b) → E (Function.update P i b') :=
  hE _ _ fun j hj => by
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self] at hj ⊢; exact h hj
    · rw [Function.update_of_ne hji] at hj ⊢; exact hj

omit [Fintype ι] [DecidableEq ι] in
/-- The simplicity condition for the half-planes parallel to `Hᵢ`. -/
theorem thm611_simple (hdist : ∀ j k, j ≠ k → thm611_line (H j) ≠ thm611_line (H k)) (i : ι) :
    ∀ j, j ≠ i → sin ((H j).θ - (H i).θ) = 0 → (H i).c * cos ((H j).θ - (H i).θ) ≠ (H j).c :=
  fun j hj hsin => thm611_par_ne (hdist j i hj) hsin

/-! ## The boundary on the line `lᵢ` -/

/-- **The switching set on `lᵢ` is `∂X`.** At a point `p` of `lᵢ` off every other line `l_j`,
switching the `i`-th input on changes `E` from false to true exactly when `p ∈ ∂X`. -/
theorem thm611_mem_frontier_iff (hE : MonotoneBool E) (i : ι) {p : ℝ²}
    (hp : ⟪p, u (H i).θ⟫ = (H i).c) (hoff : ∀ j, j ≠ i → ⟪p, u (H j).θ⟫ ≠ (H j).c) :
    p ∈ nefSet (switchE E i) H ↔ p ∈ frontier (nefSet E H) := by
  -- a radius on which all other inputs are constant
  obtain ⟨ρ, hρ, hρj⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j, j ≠ i → ρ ≤ |⟪p, u (H j).θ⟫ - (H j).c| := by
    let g : ι → ℝ := fun j => if j ≠ i then |⟪p, u (H j).θ⟫ - (H j).c| else 1
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
    refine ⟨Finset.univ.inf' hne g, ?_, fun j hj => ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro j _
      simp only [g]
      split_ifs with h
      · exact abs_pos.2 (sub_ne_zero.2 (hoff j h))
      · exact one_pos
    · have := Finset.inf'_le g (Finset.mem_univ j)
      have hg : g j = |⟪p, u (H j).θ⟫ - (H j).c| := if_pos hj
      rwa [hg] at this
  set P : ι → Prop := fun j => (H j).mem p with hP
  have hball : ∀ q, dist q p < ρ →
      (q ∈ nefSet E H ↔ E (Function.update P i ((H i).mem q))) := by
    intro q hq
    refine thm611_E_iff hE fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      refine thm611_mem_iff_of_near (H j) ?_
      calc |⟪q - p, u (H j).θ⟫| ≤ ‖q - p‖ * ‖u (H j).θ‖ := abs_real_inner_le_norm _ _
        _ < ρ := by rw [norm_u, mul_one, ← dist_eq_norm]; exact hq
        _ ≤ _ := hρj j hj
  have hsw : p ∈ nefSet (switchE E i) H ↔
      E (Function.update P i True) ∧ ¬ E (Function.update P i False) := Iff.rfl
  rw [hsw, frontier_eq_closure_inter_closure]
  -- the two sides of `lᵢ` near `p`
  have hside : ∀ a : ℝ, 0 < a → a < ρ →
      dist (p - a • u (H i).θ) p < ρ ∧ ⟪p - a • u (H i).θ, u (H i).θ⟫ < (H i).c ∧
      dist (p + a • u (H i).θ) p < ρ ∧ (H i).c < ⟪p + a • u (H i).θ, u (H i).θ⟫ := by
    intro a ha haρ
    have hn : ‖a • u (H i).θ‖ = a := by rw [norm_smul, norm_u, mul_one, Real.norm_of_nonneg ha.le]
    have hu : ⟪u (H i).θ, u (H i).θ⟫ = 1 := inner_u_u _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hn]; exact haρ
    · rw [inner_sub_left, real_inner_smul_left, hu, hp]; linarith
    · rw [dist_eq_norm, add_sub_cancel_left, hn]; exact haρ
    · rw [inner_add_left, real_inner_smul_left, hu, hp]; linarith
  constructor
  · rintro ⟨hT, hF⟩
    refine ⟨Metric.mem_closure_iff.2 fun ε hε => ?_, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
    · set a := min ε ρ / 2 with ha
      have ha0 : 0 < a := by positivity
      have haρ : a < ρ := by linarith [min_le_right ε ρ]
      have haε : a < ε := by linarith [min_le_left ε ρ]
      obtain ⟨h1, h2, -, -⟩ := hside a ha0 haρ
      refine ⟨p - a • u (H i).θ, (hball _ h1).2 ?_, ?_⟩
      · exact thm611_E_update hE P i (fun _ => HP.mem_of_inner_lt h2) hT
      · rw [dist_comm, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_u, mul_one,
          Real.norm_of_nonneg ha0.le]
        exact haε
    · set a := min ε ρ / 2 with ha
      have ha0 : 0 < a := by positivity
      have haρ : a < ρ := by linarith [min_le_right ε ρ]
      have haε : a < ε := by linarith [min_le_left ε ρ]
      obtain ⟨-, -, h3, h4⟩ := hside a ha0 haρ
      refine ⟨p + a • u (H i).θ, fun hmem => hF ?_, ?_⟩
      · exact thm611_E_update hE P i (fun h => HP.not_mem_of_inner h4 h) ((hball _ h3).1 hmem)
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_u, mul_one,
          Real.norm_of_nonneg ha0.le]
        exact haε
  · rintro ⟨hcl, hcl'⟩
    constructor
    · by_contra hT
      obtain ⟨b, hb, hbd⟩ := Metric.mem_closure_iff.1 hcl ρ hρ
      exact hT (thm611_E_update hE P i (fun _ => trivial) ((hball b (by rwa [dist_comm])).1 hb))
    · intro hF
      obtain ⟨b, hb, hbd⟩ := Metric.mem_closure_iff.1 hcl' ρ hρ
      exact hb ((hball b (by rwa [dist_comm])).2 (thm611_E_update hE P i (fun h => h.elim) hF))

/-- The parametrization `r ↦ h u_φ + r v_φ` of a line. -/
def thm611_param (θ c : ℝ) (r : ℝ) : ℝ² := c • u θ + r • v θ

theorem thm611_isometry (θ c : ℝ) : Isometry (thm611_param θ c) := by
  refine Isometry.of_dist_eq fun r r' => ?_
  rw [dist_eq_norm, thm611_param, thm611_param, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
    norm_v, mul_one, Real.dist_eq, Real.norm_eq_abs]

theorem thm611_image_param (θ c : ℝ) (Y : Set ℝ²) :
    thm611_param θ c '' slice Y θ c = Y ∩ {p | ⟪p, u θ⟫ = c} := by
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨hr, by simp only [thm611_param, mem_ofPred_eq, inner_add_smul_u_v]⟩
  · rintro ⟨hY, hp⟩
    have hp' : ⟪p, u θ⟫ = c := hp
    refine ⟨⟪p, v θ⟫, ?_, ?_⟩
    · show c • u θ + ⟪p, v θ⟫ • v θ ∈ Y
      rw [← hp', ← decomp_u_v θ p]; exact hY
    · show c • u θ + ⟪p, v θ⟫ • v θ = p
      rw [← hp', ← decomp_u_v θ p]

/-- **`L(0) = H¹(∂X ∩ lᵢ)`**: the slice of the switching set along `lᵢ` has length
`H¹(∂X ∩ lᵢ)`, and this length is finite when `X` is bounded. -/
theorem thm611_L0 (hE : MonotoneBool E)
    (hdist : ∀ j k, j ≠ k → thm611_line (H j) ≠ thm611_line (H k))
    (hbdd : Bornology.IsBounded (nefSet E H)) (i : ι) :
    volume (slice (nefSet (switchE E i) H) (H i).θ (H i).c) =
      μH[1] (frontier (nefSet E H) ∩ thm611_line (H i)) ∧
    μH[1] (frontier (nefSet E H) ∩ thm611_line (H i)) ≠ ⊤ := by
  set θ := (H i).θ with hθ
  set c := (H i).c with hc
  set F : Set ℝ := ↑((Finset.univ : Finset ι).image fun j => (H j).endpt θ c) with hFd
  have hF : volume F = 0 := (Finset.finite_toSet _).measure_zero _
  -- off `F`, the two slices agree
  have hagree : ∀ r, r ∉ F → (r ∈ slice (nefSet (switchE E i) H) θ c ↔
      r ∈ slice (frontier (nefSet E H)) θ c) := by
    intro r hr
    refine thm611_mem_frontier_iff hE i (by rw [inner_add_smul_u_v]) fun j hj heq => ?_
    rw [inner_rotCoord_u] at heq
    by_cases hsin : sin ((H j).θ - θ) = 0
    · rw [hsin, mul_zero, add_zero] at heq
      exact thm611_simple hdist i j hj hsin heq
    · apply hr
      rw [hFd, Finset.coe_image, Finset.coe_univ, image_univ, mem_range]
      refine ⟨j, ?_⟩
      rw [HP.endpt, div_eq_iff hsin]
      linarith
  have hle : ∀ A B : Set ℝ, (∀ r, r ∉ F → (r ∈ A ↔ r ∈ B)) → volume A ≤ volume B := by
    intro A B hAB
    calc volume A ≤ volume (B ∪ F) := measure_mono fun r hr => by
          by_cases hrF : r ∈ F
          · exact Or.inr hrF
          · exact Or.inl ((hAB r hrF).1 hr)
      _ ≤ volume B + volume F := measure_union_le _ _
      _ = volume B := by rw [hF, add_zero]
  have heq : volume (slice (nefSet (switchE E i) H) θ c) =
      volume (slice (frontier (nefSet E H)) θ c) :=
    le_antisymm (hle _ _ hagree) (hle _ _ fun r hr => (hagree r hr).symm)
  have himg : μH[1] (frontier (nefSet E H) ∩ thm611_line (H i)) =
      volume (slice (frontier (nefSet E H)) θ c) := by
    rw [show thm611_line (H i) = {p | ⟪p, u θ⟫ = c} from rfl, ← thm611_image_param,
      (thm611_isometry θ c).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbdd.closure
  have hfin : volume (slice (frontier (nefSet E H)) θ c) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (volume_slice_le (fun p hp => hR p (frontier_subset_closure hp)) θ c)
  exact ⟨heq.trans himg.symm, himg ▸ hfin⟩

/-! ## The slices of the switching set near `lᵢ` -/

/-- **`L(x) = L(0) + O(|x|)`.** Near `lᵢ` the slices of the switching set `W` along the lines
parallel to `lᵢ` differ from the slice along `lᵢ` by a set of length `O(|x|)`. -/
theorem thm611_slice_symmDiff (hdist : ∀ j k, j ≠ k → thm611_line (H j) ≠ thm611_line (H k))
    (i : ι) : ∃ Λ η : ℝ, 0 ≤ Λ ∧ 0 < η ∧ ∀ s, |s - (H i).c| < η →
      volume (slice (nefSet (switchE E i) H) (H i).θ s ∆
        slice (nefSet (switchE E i) H) (H i).θ (H i).c) ≤ ENNReal.ofReal (Λ * |s - (H i).c|) := by
  have hsimple := thm611_simple hdist i
  set H₁ := Function.update H i (dummyHP (H i).θ) with hH₁
  have hW₁ : nefSet (switchE E i) H₁ = nefSet (switchE E i) H :=
    nefSet_update_of_ignores (switchE_ignores E i) H _
  -- a safety margin for the parallel half-planes
  obtain ⟨η, hη, hηle⟩ : ∃ η > 0, ∀ j, j ≠ i → sin ((H j).θ - (H i).θ) = 0 →
      η ≤ |(H i).c * cos ((H j).θ - (H i).θ) - (H j).c| := by
    let g : ι → ℝ := fun j => if j ≠ i ∧ sin ((H j).θ - (H i).θ) = 0 then
      |(H i).c * cos ((H j).θ - (H i).θ) - (H j).c| else 1
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
    refine ⟨Finset.univ.inf' hne g, ?_, fun j hj hs => ?_⟩
    · show 0 < _
      rw [Finset.lt_inf'_iff]
      intro j _
      simp only [g]
      split_ifs with h
      · exact abs_pos.2 (sub_ne_zero.2 (hsimple j h.1 h.2))
      · exact one_pos
    · have := Finset.inf'_le g (Finset.mem_univ j)
      have hg : g j = |(H i).c * cos ((H j).θ - (H i).θ) - (H j).c| := if_pos ⟨hj, hs⟩
      rwa [hg] at this
  set Λ := ∑ j, |cos ((H₁ j).θ - (H i).θ) / sin ((H₁ j).θ - (H i).θ)| with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨Λ, η, hΛ0, hη, fun s hs => ?_⟩
  have hpar : ∀ j, sin ((H₁ j).θ - (H i).θ) = 0 → ∀ r : ℝ,
      ((H₁ j).mem (s • u (H i).θ + r • v (H i).θ) ↔
        (H₁ j).mem ((H i).c • u (H i).θ + r • v (H i).θ)) := by
    intro j hsin r
    by_cases hj : j = i
    · exfalso
      subst hj
      rw [hH₁, Function.update_self] at hsin
      simp only [dummyHP, add_sub_cancel_left, sin_pi_div_two] at hsin
      exact one_ne_zero hsin
    · have hHj : H₁ j = H j := Function.update_of_ne hj _ _
      rw [hHj] at hsin ⊢
      have ha := hηle j hj hsin
      have e1 : ⟪s • u (H i).θ + r • v (H i).θ, u (H j).θ⟫ =
          s * cos ((H j).θ - (H i).θ) := by rw [inner_rotCoord_u, hsin]; ring
      have e2 : ⟪(H i).c • u (H i).θ + r • v (H i).θ, u (H j).θ⟫ =
          (H i).c * cos ((H j).θ - (H i).θ) := by rw [inner_rotCoord_u, hsin]; ring
      have hcos : |cos ((H j).θ - (H i).θ)| ≤ 1 := abs_cos_le_one _
      have hdiff : |s * cos ((H j).θ - (H i).θ) - (H i).c * cos ((H j).θ - (H i).θ)| < η := by
        rw [← sub_mul, abs_mul]
        calc |s - (H i).c| * |cos ((H j).θ - (H i).θ)| ≤ |s - (H i).c| * 1 :=
              mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
          _ < η := by linarith
      rw [abs_sub_lt_iff] at hdiff
      rcases lt_or_gt_of_ne (sub_ne_zero.2 (hsimple j hj hsin)) with hneg | hpos
      · rw [abs_of_neg hneg] at ha
        exact iff_of_true (HP.mem_of_inner_lt (by rw [e1]; linarith))
          (HP.mem_of_inner_lt (by rw [e2]; linarith))
      · rw [abs_of_pos hpos] at ha
        exact iff_of_false (HP.not_mem_of_inner (by rw [e1]; linarith))
          (HP.not_mem_of_inner (by rw [e2]; linarith))
  have key := volume_slice_symmDiff_le (switchE E i) H₁ H₁ (fun _ => rfl)
    (H i).θ s (H i).c hpar
  rw [hW₁] at key
  have hsum : ∑ j, ENNReal.ofReal |(H₁ j).endpt (H i).θ s - (H₁ j).endpt (H i).θ (H i).c| =
      ENNReal.ofReal (Λ * |s - (H i).c|) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _), hΛ, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [HP.endpt, HP.endpt, div_sub_div_same,
      show (H₁ j).c - s * cos ((H₁ j).θ - (H i).θ) -
        ((H₁ j).c - (H i).c * cos ((H₁ j).θ - (H i).θ)) =
        ((H i).c - s) * cos ((H₁ j).θ - (H i).θ) by ring,
      mul_div_assoc, abs_mul, abs_sub_comm]
    ring
  rwa [hsum] at key

theorem thm611_le_add_symmDiff (A B : Set ℝ) : volume A ≤ volume B + volume (A ∆ B) :=
  (measure_mono fun x hx => by
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · exact Or.inr (Or.inl ⟨hx, hxB⟩)).trans (measure_union_le B (A ∆ B))

/-- **Integrating `L(x) = L(0) + O(|x|)`.** Over an interval `(a, b)` of length `d` within
distance `d` of `hᵢ`, the integral of the slice lengths is `L(0) d + O(d²)`. -/
theorem thm611_integral_bounds {Y : Set ℝ²} {θ c L₀ Λ η : ℝ}
    (hL₀ : volume (slice Y θ c) = ENNReal.ofReal L₀) (hL₀0 : 0 ≤ L₀) (hΛ : 0 ≤ Λ)
    (hlip : ∀ s, |s - c| < η → volume (slice Y θ s ∆ slice Y θ c) ≤
      ENNReal.ofReal (Λ * |s - c|))
    {a b : ℝ} (hab : a ≤ b) (hη : b - a < η) (hs : ∀ s ∈ Ioo a b, |s - c| ≤ b - a) :
    (∫⁻ s in Ioo a b, volume (slice Y θ s)) ≠ ⊤ ∧
    |(∫⁻ s in Ioo a b, volume (slice Y θ s)).toReal - L₀ * (b - a)| ≤ Λ * (b - a) ^ 2 := by
  have hd0 : 0 ≤ b - a := by linarith
  have hΛd : 0 ≤ Λ * (b - a) := mul_nonneg hΛ hd0
  have hpt : ∀ s ∈ Ioo a b, volume (slice Y θ s) ≤ ENNReal.ofReal (L₀ + Λ * (b - a)) ∧
      ENNReal.ofReal (L₀ - Λ * (b - a)) ≤ volume (slice Y θ s) := by
    intro s hsI
    have h1 := hs s hsI
    have h2 : |s - c| < η := lt_of_le_of_lt h1 hη
    have h3 : ENNReal.ofReal (Λ * |s - c|) ≤ ENNReal.ofReal (Λ * (b - a)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 hΛ)
    have hl := (hlip s h2).trans h3
    constructor
    · calc volume (slice Y θ s) ≤ volume (slice Y θ c) + volume (slice Y θ s ∆ slice Y θ c) :=
            thm611_le_add_symmDiff _ _
        _ ≤ ENNReal.ofReal L₀ + ENNReal.ofReal (Λ * (b - a)) := by rw [hL₀]; gcongr
        _ = ENNReal.ofReal (L₀ + Λ * (b - a)) := (ENNReal.ofReal_add hL₀0 hΛd).symm
    · rw [ENNReal.ofReal_sub _ hΛd, tsub_le_iff_right, ← hL₀]
      calc volume (slice Y θ c) ≤ volume (slice Y θ s) + volume (slice Y θ c ∆ slice Y θ s) :=
            thm611_le_add_symmDiff _ _
        _ ≤ volume (slice Y θ s) + ENNReal.ofReal (Λ * (b - a)) := by
            rw [symmDiff_comm]; gcongr
  have hvol : volume (Ioo a b) = ENNReal.ofReal (b - a) := Real.volume_Ioo
  have hup : (∫⁻ s in Ioo a b, volume (slice Y θ s)) ≤
      ENNReal.ofReal ((L₀ + Λ * (b - a)) * (b - a)) := by
    calc (∫⁻ s in Ioo a b, volume (slice Y θ s))
        ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal (L₀ + Λ * (b - a)) :=
          setLIntegral_mono' measurableSet_Ioo fun s hsI => (hpt s hsI).1
      _ = ENNReal.ofReal ((L₀ + Λ * (b - a)) * (b - a)) := by
          rw [setLIntegral_const, hvol, ENNReal.ofReal_mul (by linarith)]
  have hlo : ENNReal.ofReal ((L₀ - Λ * (b - a)) * (b - a)) ≤
      ∫⁻ s in Ioo a b, volume (slice Y θ s) := by
    calc ENNReal.ofReal ((L₀ - Λ * (b - a)) * (b - a)) =
          ∫⁻ _ in Ioo a b, ENNReal.ofReal (L₀ - Λ * (b - a)) := by
          rw [setLIntegral_const, hvol, ENNReal.ofReal_mul' hd0]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun s hsI => (hpt s hsI).2
  have hfin : (∫⁻ s in Ioo a b, volume (slice Y θ s)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  refine ⟨hfin, ?_⟩
  have hup' := ENNReal.toReal_le_of_le_ofReal (by positivity) hup
  have hlo' := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hlo
  rw [abs_le]
  constructor <;> nlinarith

/-! ## Theorem 6.1.1 -/

omit [Fintype ι] in
theorem thm611_pushed_pushed (H : ι → HP) (i : ι) (δ : ℝ) :
    pushed (pushed H i δ) i (-δ) = H := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [pushed_apply_self, pushed_apply_self, HP.withOffset_c, add_neg_cancel_right]
    rfl
  · rw [pushed_apply_ne hj, pushed_apply_ne hj]

/-- **Theorem 6.1.1 (first variation of simple Nef polygons).** Let `X = E(H₁, …, Hₙ)` be a
bounded simple Nef polygon: `E` is monotone and the boundary lines `l_j` of the half-planes `H_j`
(each open or closed) are pairwise distinct. Fix `i`, and let `X′_δ` be obtained by replacing
`Hᵢ` with the same kind of half-plane at level `hᵢ + δ`. Then `H¹(∂X ∩ lᵢ)` is finite, and there
are `C` and `δ₀ > 0` such that for `|δ| < δ₀` the area `|X′_δ|` is finite and
`||X′_δ| − |X| − H¹(∂X ∩ lᵢ) δ| ≤ C δ²`. -/
theorem thm611 (hE : MonotoneBool E)
    (hdist : ∀ j k, j ≠ k → thm611_line (H j) ≠ thm611_line (H k))
    (hbdd : Bornology.IsBounded (nefSet E H)) (i : ι) :
    μH[1] (frontier (nefSet E H) ∩ thm611_line (H i)) ≠ ⊤ ∧
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, |δ| < δ₀ →
      volume (nefSet E (pushed H i δ)) ≠ ⊤ ∧
      |(volume (nefSet E (pushed H i δ))).toReal - (volume (nefSet E H)).toReal -
        (μH[1] (frontier (nefSet E H) ∩ thm611_line (H i))).toReal * δ| ≤ C * δ ^ 2 := by
  obtain ⟨hL0, hfin0⟩ := thm611_L0 hE hdist hbdd i
  refine ⟨hfin0, ?_⟩
  obtain ⟨Λ, η, hΛ, hη, hlip⟩ := thm611_slice_symmDiff (E := E) hdist i
  set W := nefSet (switchE E i) H with hW
  set L₀ := (μH[1] (frontier (nefSet E H) ∩ thm611_line (H i))).toReal with hL₀def
  have hL₀ : volume (slice W (H i).θ (H i).c) = ENNReal.ofReal L₀ := by
    rw [hL0, hL₀def, ENNReal.ofReal_toReal hfin0]
  have hXfin : volume (nefSet E H) ≠ ⊤ := hbdd.measure_lt_top.ne
  refine ⟨Λ, η, hη, fun δ hδ => ?_⟩
  rcases le_or_gt 0 δ with hδ0 | hδ0
  · -- pushing outward
    rw [abs_of_nonneg hδ0] at hδ
    have hsub := nefSet_subset_pushed (E := E) (H := H) (i := i) hE hδ0
    have e1 := measure_add_sdiff (μ := volume) (measurableSet_nefSet E H).nullMeasurableSet
      (nefSet E (pushed H i δ))
    rw [union_eq_self_of_subset_left hsub, volume_pushed_sdiff hδ0] at e1
    obtain ⟨hIfin, hI⟩ := thm611_integral_bounds hL₀ ENNReal.toReal_nonneg hΛ hlip
      (a := (H i).c) (b := (H i).c + δ) (by linarith) (by linarith) fun s hs => by
        rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.2]
    rw [← e1]
    refine ⟨ENNReal.add_ne_top.2 ⟨hXfin, hIfin⟩, ?_⟩
    rw [ENNReal.toReal_add hXfin hIfin]
    rw [show (H i).c + δ - (H i).c = δ by ring] at hI
    have : (volume (nefSet E H)).toReal + (∫⁻ s in Ioo (H i).c ((H i).c + δ),
        volume (slice W (H i).θ s)).toReal - (volume (nefSet E H)).toReal - L₀ * δ =
        (∫⁻ s in Ioo (H i).c ((H i).c + δ), volume (slice W (H i).θ s)).toReal - L₀ * δ := by
      ring
    rw [this]
    exact hI
  · -- pushing inward: `X` is `X′_δ` pushed outward by `-δ`
    rw [abs_of_neg hδ0] at hδ
    have hback := thm611_pushed_pushed H i δ
    have hH'i : pushed H i δ i = (H i).withOffset ((H i).c + δ) := pushed_apply_self H i δ
    have hW' : nefSet (switchE E i) (pushed H i δ) = W :=
      nefSet_update_of_ignores (switchE_ignores E i) H _
    have hsub := nefSet_subset_pushed (E := E) (H := pushed H i δ) (i := i) hE
      (by linarith : 0 ≤ -δ)
    rw [hback] at hsub
    have e1 := measure_add_sdiff (μ := volume)
      (measurableSet_nefSet E (pushed H i δ)).nullMeasurableSet (nefSet E H)
    rw [union_eq_self_of_subset_left hsub] at e1
    have e2 := volume_pushed_sdiff (E := E) (H := pushed H i δ) (i := i) (by linarith : 0 ≤ -δ)
    rw [hback, hW', hH'i, HP.withOffset_c, HP.withOffset_θ, add_neg_cancel_right] at e2
    rw [e2] at e1
    obtain ⟨hIfin, hI⟩ := thm611_integral_bounds hL₀ ENNReal.toReal_nonneg hΛ hlip
      (a := (H i).c + δ) (b := (H i).c) (by linarith) (by linarith) fun s hs => by
        rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.1]
    have hX'fin : volume (nefSet E (pushed H i δ)) ≠ ⊤ :=
      ne_top_of_le_ne_top hXfin (measure_mono hsub)
    refine ⟨hX'fin, ?_⟩
    rw [← e1, ENNReal.toReal_add hX'fin hIfin]
    rw [show (H i).c - ((H i).c + δ) = -δ by ring, neg_sq] at hI
    set I := (∫⁻ s in Ioo ((H i).c + δ) (H i).c, volume (slice W (H i).θ s)).toReal
    have : (volume (nefSet E (pushed H i δ))).toReal -
        ((volume (nefSet E (pushed H i δ))).toReal + I) - L₀ * δ = -(I - L₀ * -δ) := by ring
    rw [this, abs_neg]
    exact hI

end AngledSofa.Paper
