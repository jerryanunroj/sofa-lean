import SofaProof.Acute.Hallway

/-!
# Corollary 2.4.5, as printed

**Corollary 2.4.5.** For `0 < ω ≤ θ`, the set of directions `d` in which every `Q⁺_S(t)`,
`t ∈ [0, ω]`, is closed is `[π + ω, 2π − θ]`, interpreted as empty if `ω + θ > π`. For
`θ ≤ π/2` it is nonempty, since `ω + θ ≤ π`, and it contains `3π/2`. For `θ > π/2` and `ω = θ`
it is empty. The same holds for the wedges `W_S(t)`.

A set `X` is closed in the direction `d` if `X + λd ⊆ X` for all `λ ≥ 0` (Section 2.2). A
direction is a unit vector `u_φ`, and the arc `[π + ω, 2π − θ]` of `S¹` is the set of `φ` with
`φ + 2πk ∈ [π + ω, 2π − θ]` for some integer `k`.

The hallway angle is `0 < θ < π` throughout (Section 2.1). The set `S` is arbitrary (the
statement only involves its support values `a(t)`, `b(t)`).

## Proof (as printed)

For either pair of half-planes, translation by every nonnegative multiple of `d` preserves the
intersection exactly when `d · u_α ≤ 0` and `d · u_β ≤ 0`: a positive projection would
eventually violate the corresponding inequality (`cor245_closedDir_inter_iff`). With
`u_φ · u_α(t) = sin(φ + θ − t)` and `u_φ · u_β(t) = sin(φ − t)`, the admissible arc at time `t`
is `[π + t, 2π + t − θ]`. The largest lower endpoint over `0 ≤ t ≤ ω` is `π + ω` and the
smallest upper endpoint is `2π − θ` (`cor245_dir_arc_iff`).

## Main statements

* `IsClosedDir X d`: `X` is closed in the direction `d`.
* `cor245_Qplus`, `cor245_wedge`: the two characterizations.
* `cor245_three_pi_div_two`: for `θ ≤ π/2` the direction `3π/2` is admissible.
* `cor245_empty`: for `θ > π/2` and `ω = θ` no direction is admissible.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

/-- `X` is closed in the direction `d`: `X + λ d ⊆ X` for all `λ ≥ 0` (Section 2.2). -/
def IsClosedDir (X : Set ℝ²) (d : ℝ²) : Prop := ∀ p ∈ X, ∀ r : ℝ, 0 ≤ r → p + r • d ∈ X

variable {θ ω : ℝ}

/-! ## A pair of half-planes -/

/-- A positive projection of `d` on `n` eventually violates `p · n ≤ a` (or `< a`) along
`p₀ + r d`, starting from a point with `p₀ · n = a − 1`. -/
theorem cor245_not_closed_of_pos {d p₀ n : ℝ²} {a : ℝ} (hp : ⟪p₀, n⟫ = a - 1) (hd : 0 < ⟪d, n⟫) :
    a < ⟪p₀ + (2 / ⟪d, n⟫) • d, n⟫ := by
  rw [inner_add_left, real_inner_smul_left, hp, div_mul_cancel₀ _ hd.ne']
  linarith

/-- The intersection of the closed half-planes `p · u_α ≤ a`, `p · u_β ≤ b` (resp. the open
ones) is closed in the direction `d` iff `d · u_α ≤ 0` and `d · u_β ≤ 0`. -/
theorem cor245_closedDir_inter_iff (hθ : sin θ ≠ 0) (t a b : ℝ) (d : ℝ²) (strict : Bool) :
    IsClosedDir {p | (if strict then ⟪p, u (al θ t)⟫ < a else ⟪p, u (al θ t)⟫ ≤ a) ∧
        (if strict then ⟪p, u (be t)⟫ < b else ⟪p, u (be t)⟫ ≤ b)} d ↔
      ⟪d, u (al θ t)⟫ ≤ 0 ∧ ⟪d, u (be t)⟫ ≤ 0 := by
  constructor
  · intro hX
    set p₀ := cornerAt θ t (a - 1) (b - 1) with hp₀
    have h1 : ⟪p₀, u (al θ t)⟫ = a - 1 := inner_cornerAt_u_al hθ _ _
    have h2 : ⟪p₀, u (be t)⟫ = b - 1 := inner_cornerAt_u_be hθ _ _
    have hmem : p₀ ∈ {p | (if strict then ⟪p, u (al θ t)⟫ < a else ⟪p, u (al θ t)⟫ ≤ a) ∧
        (if strict then ⟪p, u (be t)⟫ < b else ⟪p, u (be t)⟫ ≤ b)} := by
      cases strict <;> simp only [mem_ofPred_eq, h1, h2, Bool.false_eq_true, ite_false,
        ite_true] <;> constructor <;> linarith
    refine ⟨?_, ?_⟩
    · by_contra hpos
      push Not at hpos
      have hc := (hX p₀ hmem _ (div_nonneg zero_le_two hpos.le)).1
      have := cor245_not_closed_of_pos h1 hpos
      cases strict <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hc <;> linarith
    · by_contra hpos
      push Not at hpos
      have hc := (hX p₀ hmem _ (div_nonneg zero_le_two hpos.le)).2
      have := cor245_not_closed_of_pos h2 hpos
      cases strict <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hc <;> linarith
  · rintro ⟨hd1, hd2⟩ p hp r hr
    have e1 : ⟪p + r • d, u (al θ t)⟫ = ⟪p, u (al θ t)⟫ + r * ⟪d, u (al θ t)⟫ := by
      rw [inner_add_left, real_inner_smul_left]
    have e2 : ⟪p + r • d, u (be t)⟫ = ⟪p, u (be t)⟫ + r * ⟪d, u (be t)⟫ := by
      rw [inner_add_left, real_inner_smul_left]
    have m1 : r * ⟪d, u (al θ t)⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hd1
    have m2 : r * ⟪d, u (be t)⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hd2
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨?_, ?_⟩ <;> cases strict <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, e1, e2] at hp1 hp2 ⊢ <;> linarith

theorem cor245_QplusSθ_eq_bool (S : Set ℝ²) (t : ℝ) :
    QplusSθ θ S t = {p | (if false then ⟪p, u (al θ t)⟫ < supportFn S (al θ t)
        else ⟪p, u (al θ t)⟫ ≤ supportFn S (al θ t)) ∧
      (if false then ⟪p, u (be t)⟫ < supportFn S (be t)
        else ⟪p, u (be t)⟫ ≤ supportFn S (be t))} := by
  ext p; simp [QplusSθ, hpLe]

theorem cor245_wedgeS_eq_bool (S : Set ℝ²) (t : ℝ) :
    wedgeS θ S t = {p | (if true then ⟪p, u (al θ t)⟫ < supportFn S (al θ t) - 1
        else ⟪p, u (al θ t)⟫ ≤ supportFn S (al θ t) - 1) ∧
      (if true then ⟪p, u (be t)⟫ < supportFn S (be t) - 1
        else ⟪p, u (be t)⟫ ≤ supportFn S (be t) - 1)} := by
  ext p; simp [wedgeS, hpLt]

/-! ## The admissible arc -/

theorem cor245_inner_u_u_al (φ t : ℝ) : ⟪u φ, u (al θ t)⟫ = sin (φ + θ - t) := by
  rw [real_inner_comm, inner_u_u_eq_cos, ← cos_pi_div_two_sub]; congr 1; simp only [al]; ring

theorem cor245_inner_u_u_be (φ t : ℝ) : ⟪u φ, u (be t)⟫ = sin (φ - t) := by
  rw [real_inner_comm, inner_u_u_eq_cos, ← cos_pi_div_two_sub]; congr 1; simp only [be]; ring

theorem cor245_sin_nonpos_of_mem_Icc_pi {x : ℝ} (h1 : π ≤ x) (h2 : x ≤ 2 * π) : sin x ≤ 0 := by
  have : sin x = sin (x - 2 * π) := by rw [sin_sub_two_pi]
  rw [this]
  exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

/-- The angle computation of Corollary 2.4.5: for `0 < ω ≤ θ < π`,
`u_φ · u_α(t) ≤ 0` and `u_φ · u_β(t) ≤ 0` for all `t ∈ [0, ω]` iff `φ ≡ ψ (mod 2π)` for some
`ψ ∈ [π + ω, 2π − θ]`. -/
theorem cor245_dir_arc_iff (hω : 0 < ω) (hωθ : ω ≤ θ) (hθ : θ < π) (φ : ℝ) :
    (∀ t ∈ Icc 0 ω, ⟪u φ, u (al θ t)⟫ ≤ 0 ∧ ⟪u φ, u (be t)⟫ ≤ 0) ↔
      ∃ k : ℤ, φ + k * (2 * π) ∈ Icc (π + ω) (2 * π - θ) := by
  have hpi := pi_pos
  simp only [cor245_inner_u_u_al, cor245_inner_u_u_be]
  constructor
  · intro h
    set ψ := toIcoMod two_pi_pos 0 φ with hψ
    have hψmem : ψ ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico two_pi_pos 0 φ
    rw [zero_add] at hψmem
    have hψeq : φ - toIcoDiv two_pi_pos 0 φ • (2 * π) = ψ := self_sub_toIcoDiv_zsmul _ _ _
    rw [zsmul_eq_mul] at hψeq
    set k := toIcoDiv two_pi_pos 0 φ
    have hsin : ∀ x : ℝ, sin (φ + x) = sin (ψ + x) := by
      intro x
      rw [← hψeq, show φ - k * (2 * π) + x = φ + x + (-k : ℤ) * (2 * π) by push_cast; ring,
        sin_add_int_mul_two_pi]
    obtain ⟨h0a, h0b⟩ := h 0 ⟨le_rfl, hω.le⟩
    obtain ⟨hωa, hωb⟩ := h ω ⟨hω.le, le_rfl⟩
    rw [sub_zero, show φ + θ = φ + θ by rfl, hsin θ] at h0a
    rw [sub_zero, show φ = φ + 0 by ring, hsin 0, add_zero] at h0b
    rw [show φ - ω = φ + -ω by ring, hsin (-ω)] at hωb
    -- `ψ ≥ π`
    have h1 : π ≤ ψ := by
      by_contra hlt
      push Not at hlt
      rcases eq_or_lt_of_le hψmem.1 with h0 | hpos
      · rw [← h0, zero_add] at h0a
        linarith [sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ) hθ]
      · linarith [sin_pos_of_pos_of_lt_pi hpos hlt]
    -- `ψ ≤ 2π − θ`
    have h2 : ψ ≤ 2 * π - θ := by
      by_contra hlt
      push Not at hlt
      have : sin (ψ + θ) = sin (ψ + θ - 2 * π) := by rw [sin_sub_two_pi]
      rw [this] at h0a
      linarith [sin_pos_of_pos_of_lt_pi (by linarith : 0 < ψ + θ - 2 * π)
        (by linarith [hψmem.2] : ψ + θ - 2 * π < π)]
    -- `ψ ≥ π + ω`
    have h3 : π + ω ≤ ψ := by
      by_contra hlt
      push Not at hlt
      linarith [sin_pos_of_pos_of_lt_pi (by linarith : 0 < ψ + -ω) (by linarith : ψ + -ω < π)]
    refine ⟨-k, ?_⟩
    rw [show φ + ((-k : ℤ) : ℝ) * (2 * π) = ψ by rw [← hψeq]; push_cast; ring]
    exact ⟨h3, h2⟩
  · rintro ⟨k, hk1, hk2⟩ t ⟨ht0, htω⟩
    set φ' := φ + k * (2 * π)
    have hs : ∀ x : ℝ, sin (φ + x) = sin (φ' + x) := by
      intro x
      rw [show φ' + x = φ + x + k * (2 * π) by ring, sin_add_int_mul_two_pi]
    rw [show φ + θ - t = φ + (θ - t) by ring, hs, show φ - t = φ + -t by ring, hs]
    exact ⟨cor245_sin_nonpos_of_mem_Icc_pi (by linarith) (by linarith),
      cor245_sin_nonpos_of_mem_Icc_pi (by linarith) (by linarith)⟩

/-! ## Corollary 2.4.5 -/

/-- **Corollary 2.4.5** for `Q⁺_S(t)`: for `0 < ω ≤ θ < π`, every `Q⁺_S(t)`, `t ∈ [0, ω]`, is
closed in the direction `u_φ` iff `φ` lies on the arc `[π + ω, 2π − θ]` (mod `2π`). -/
theorem cor245_Qplus (hω : 0 < ω) (hωθ : ω ≤ θ) (hθ : θ < π) (S : Set ℝ²) (φ : ℝ) :
    (∀ t ∈ Icc 0 ω, IsClosedDir (QplusSθ θ S t) (u φ)) ↔
      ∃ k : ℤ, φ + k * (2 * π) ∈ Icc (π + ω) (2 * π - θ) := by
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) hθ).ne'
  rw [← cor245_dir_arc_iff hω hωθ hθ φ]
  refine forall₂_congr fun t _ => ?_
  rw [cor245_QplusSθ_eq_bool, cor245_closedDir_inter_iff hsθ]

/-- **Corollary 2.4.5** for the wedges `W_S(t)`. -/
theorem cor245_wedge (hω : 0 < ω) (hωθ : ω ≤ θ) (hθ : θ < π) (S : Set ℝ²) (φ : ℝ) :
    (∀ t ∈ Icc 0 ω, IsClosedDir (wedgeS θ S t) (u φ)) ↔
      ∃ k : ℤ, φ + k * (2 * π) ∈ Icc (π + ω) (2 * π - θ) := by
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) hθ).ne'
  rw [← cor245_dir_arc_iff hω hωθ hθ φ]
  refine forall₂_congr fun t _ => ?_
  rw [cor245_wedgeS_eq_bool, cor245_closedDir_inter_iff hsθ]

/-- **Corollary 2.4.5**: for `θ ≤ π/2` the arc is nonempty (`ω + θ ≤ π`) and contains `3π/2`;
so every `Q⁺_S(t)` and every `W_S(t)`, `t ∈ [0, ω]`, is closed in the direction `u_{3π/2}`. -/
theorem cor245_three_pi_div_two (hω : 0 < ω) (hωθ : ω ≤ θ) (hθ : θ ≤ π / 2) (S : Set ℝ²) :
    ω + θ ≤ π ∧ (∀ t ∈ Icc 0 ω, IsClosedDir (QplusSθ θ S t) (u (3 * π / 2))) ∧
      (∀ t ∈ Icc 0 ω, IsClosedDir (wedgeS θ S t) (u (3 * π / 2))) := by
  have hpi := pi_pos
  have harc : ∃ k : ℤ, 3 * π / 2 + k * (2 * π) ∈ Icc (π + ω) (2 * π - θ) :=
    ⟨0, by simp only [Int.cast_zero, zero_mul, add_zero]; constructor <;> linarith⟩
  exact ⟨by linarith, (cor245_Qplus hω hωθ (by linarith) S _).2 harc,
    (cor245_wedge hω hωθ (by linarith) S _).2 harc⟩

/-- **Corollary 2.4.5**: if `ω + θ > π` (in particular for `θ > π/2` and `ω = θ`) the arc is
empty: no direction is a common closed direction of the `Q⁺_S(t)`, nor of the `W_S(t)`. -/
theorem cor245_empty (hω : 0 < ω) (hωθ : ω ≤ θ) (hθ : θ < π) (hsum : π < ω + θ)
    (S : Set ℝ²) (φ : ℝ) :
    ¬ (∀ t ∈ Icc 0 ω, IsClosedDir (QplusSθ θ S t) (u φ)) ∧
      ¬ (∀ t ∈ Icc 0 ω, IsClosedDir (wedgeS θ S t) (u φ)) := by
  have hno : ¬ ∃ k : ℤ, φ + k * (2 * π) ∈ Icc (π + ω) (2 * π - θ) := by
    rintro ⟨k, h1, h2⟩; linarith
  exact ⟨fun h => hno ((cor245_Qplus hω hωθ hθ S φ).1 h),
    fun h => hno ((cor245_wedge hω hωθ hθ S φ).1 h)⟩

/-- **Corollary 2.4.5**, the case `θ > π/2`, `ω = θ`. -/
theorem cor245_empty_full (hθ1 : π / 2 < θ) (hθ : θ < π) (S : Set ℝ²) (φ : ℝ) :
    ¬ (∀ t ∈ Icc 0 θ, IsClosedDir (QplusSθ θ S t) (u φ)) ∧
      ¬ (∀ t ∈ Icc 0 θ, IsClosedDir (wedgeS θ S t) (u φ)) :=
  cor245_empty (by linarith [pi_pos]) le_rfl hθ (by linarith) S φ

end AngledSofa.Paper
