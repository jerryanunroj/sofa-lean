import SofaProof.Obtuse.PatternI.Ch20Step

/-!
# Lemma 20.6.4 (first part): the two pieces of a separation

Under the separation (20.8) at time `w` with normal `ν`, the pieces `R` and `L` are disjoint and
cover `S` (`pieces_disjoint`, `pieces_cover`). Following the printed proof:

* `u_ν = λ u_α(w) + μ u_β(w)` with `λ = sin(β − ν)/s > 0` and `μ = sin(ν − α)/s > 0`
  (`sin_mul_inner_u`). So every `z ∈ S` has
  `λ A(z) + μ B(z) = (z − q) · u_ν ≤ h_S(ν) − q · u_ν < 0`, and `A`, `B` cannot both be
  nonnegative.
* Both cannot be negative either, since `S` avoids the wedge `W_S(w)` (Lemma 2.4.3,
  `subset_suppHall`).

This reduces `Lem2065` to its feasibility part `Lem2065feas` (Lemma 20.6.5 proper):
`lem2065_of`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

/-- **Lemma 20.6.5** (translation, for `Θ = [0, θ]`): under the separation (20.8), with
`γ = π − θ` and `ν₀ = max(ν, π/2 − γ)`, for all sufficiently small `ε > 0` the set
`S_ε = L ∪ (R + ε v_{ν₀})` lies in `S_I`. -/
def Lem2065feas : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ S ∈ classI θ, (∃ a b : ℝ, projX S = Icc a b) →
    ∀ w ∈ Icc 0 θ, ∀ ν : ℝ, SepAt θ S w ν →
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        pieceL θ S w ∪ (· + ε • v (max ν (θ - π / 2))) '' pieceR θ S w ∈ classI θ

/-- `sin(β − α) u_ν = sin(β − ν) u_α + sin(ν − α) u_β`, tested against `z`. -/
theorem sin_mul_inner_u (z : ℝ²) (α β ν : ℝ) :
    sin (β - α) * ⟪z, u ν⟫ = sin (β - ν) * ⟪z, u α⟫ + sin (ν - α) * ⟪z, u β⟫ := by
  simp only [inner_u_decomp, sin_sub]
  ring

theorem be_sub_al (θ w : ℝ) : be w - al θ w = θ := by unfold be al; ring

variable {θ : ℝ} {S : Set ℝ²} {w ν : ℝ}

/-- **Lemma 20.6.4**: under (20.8) the pieces `R` and `L` are disjoint. -/
theorem pieces_disjoint (hθ0 : 0 < θ) (hθπ : θ < π) (hS : IsCompact S) (h : SepAt θ S w ν) :
    Disjoint (pieceR θ S w) (pieceL θ S w) := by
  obtain ⟨-, -, -, -, hαν, hνβ, -, -, hsupp⟩ := h
  rw [Set.disjoint_left]
  rintro z ⟨hzS, hA⟩ ⟨-, hB⟩
  simp only [mem_ofPred_eq] at hA hB
  set q := innerC θ S w
  have hl : 0 < sin (be w - ν) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [be_sub_al θ w])
  have hm : 0 < sin (ν - al θ w) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [be_sub_al θ w])
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hdec := sin_mul_inner_u (z - q) (al θ w) (be w) ν
  rw [be_sub_al] at hdec
  have hz : ⟪z, u ν⟫ ≤ supportFn S ν := le_supportFn hS hzS ν
  have hneg : ⟪z - q, u ν⟫ < 0 := by rw [inner_sub_left]; linarith
  have : 0 ≤ sin (be w - ν) * ⟪z - q, u (al θ w)⟫ + sin (ν - al θ w) * ⟪z - q, u (be w)⟫ :=
    add_nonneg (mul_nonneg hl.le hA) (mul_nonneg hm.le hB)
  nlinarith

/-- **Lemma 20.6.4**: the pieces `R` and `L` cover `S` (it avoids the wedge `W_S(w)`). -/
theorem pieces_cover (hθ0 : 0 < θ) (hθπ : θ < π) (hS : S ∈ classI θ) (hw : w ∈ Icc 0 θ) :
    S ⊆ pieceR θ S w ∪ pieceL θ S w := by
  intro z hz
  by_contra hnot
  simp only [pieceR, pieceL, mem_union, mem_inter_iff, mem_ofPred_eq, not_or, not_and,
    not_le] at hnot
  obtain ⟨hA, hB⟩ := hnot
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθπ
    rw [cos_pi] at this; linarith
  obtain ⟨y, hy⟩ := hS.2.2 w hw
  have hmem := subset_suppHall hS.1 hy hz
  apply hmem.2
  constructor
  · show ⟪z, u (al θ w)⟫ < supportFn S (al θ w) - 1
    have := hA hz
    rw [inner_sub_left, inner_innerC_u_al hs hc] at this
    linarith
  · show ⟪z, u (be w)⟫ < supportFn S (be w) - 1
    have := hB hz
    rw [inner_sub_left, inner_innerC_u_be hs hc] at this
    linarith

/-- `Lem2065` from its feasibility part (Lemma 20.6.5 proper) and the proved first part of
Lemma 20.6.4. -/
theorem lem2065_of (h : Lem2065feas) : Lem2065 := by
  intro θ h0 hc S hS hint w hw ν hsep
  have hθπ : θ < π := hc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 < θ := by linarith [pi_pos]
  exact ⟨⟨pieces_disjoint hθ0 hθπ hS.1 hsep, pieces_cover hθ0 hθπ hS hw⟩,
    h θ h0 hc S hS hint w hw ν hsep⟩

end AngledSofa.Obtuse.PatternI
