import SofaProof.Paper.Ch14_L1424

/-!
# Lemma 14.2.4, the boundary: the curve is the whole boundary of the body

This file completes `Ch14_L1424.lean`. There, with `Γ` the closed curve
`q → P⁻ → C → A → P⁺ → q` (`L1424.curve`) and `K = conv Γ` (`L1424.body`), it is shown that
`K` is a convex body, `Γ ⊆ ∂K`, and the printed supporting normals. Here we prove `∂K ⊆ Γ`, so
`∂K = Γ`: the curve bounds `K` (**Lemma 14.2.4**, "the curve bounds a convex body").

## Proof

The curve is parametrized as one closed loop `Γ : [0, 7] → ℝ²` (`loop`), seven pieces glued end
to end (`cat`), with a nondecreasing tangent angle `α` (`loopAngle`) of total turn at most `2π`
(as in the printed proof: `0`, then `[0, κ]` on `C`, `[θ, θ + κ]` on `A`, `θ + κ` and `π` on
the two segments, then the corner path `q` whose tangent angle `3π/2 + arctan(slope)` lies in
`(π, 2π)` and increases, and `θ + κ + π` on the last segment). The only analytic input is
`IsArc.ms`: on any parameter interval where `n · u(α) ≥ 0`, the projection `n · Γ` does not
decrease.

Let `z ∈ ∂K` and let `n ≠ 0` be an outward normal of a supporting line at `z`
(Hahn–Banach). Let `M = n · z`, the maximum of `n · Γ`. The points of `Γ` on the supporting line
have parameters `D = {s : n · Γ(s) = M}`; let `a, b ∈ D` minimize and maximize the coordinate
`g = Jn · Γ` along the line. By convexity `g(a) ≤ Jn · z ≤ g(b)`. The sinusoid
`n · u(α)` has one sign on each half-turn, and `α` turns by at most `2π`, so its sign cannot
alternate `−, +, −, +` along the loop (`psi_four`). Hence one of the two arcs of the loop from
`a` to `b` lies on the supporting line (`arc_or`), and by the intermediate value theorem that arc
passes through `z`. So `z ∈ Γ`.
-/

noncomputable section

namespace AngledSofa.Paper.L1424B

open Real Set Sofa AngledSofa.Obtuse L1415 L1424
open scoped RealInnerProductSpace

/-! ## Sinusoids -/

/-- `ψ_n(α) = n · u(α)`. -/
def psi (n : ℝ²) (a : ℝ) : ℝ := n 0 * cos a + n 1 * sin a

theorem psi_neg (n : ℝ²) (a : ℝ) : psi (-n) a = -psi n a := by
  simp only [psi, PiLp.neg_apply]; ring

theorem psi_add_two_pi (n : ℝ²) (a : ℝ) : psi n (a + 2 * π) = psi n a := by
  simp only [psi, cos_add_two_pi, sin_add_two_pi]

/-- A sinusoid negative at both ends of an interval of length `≤ π` is nonpositive on it. -/
theorem psi_three (n : ℝ²) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ a + π)
    (ha : psi n a < 0) (hc : psi n c < 0) : psi n b ≤ 0 := by
  by_contra hb
  push Not at hb
  rcases hab.eq_or_lt with rfl | hab'
  · linarith
  rcases hbc.eq_or_lt with rfl | hbc'
  · linarith
  have e : psi n b * sin (c - a) = psi n a * sin (c - b) + psi n c * sin (b - a) := by
    simp only [psi, sin_sub]; ring
  have h1 : 0 < sin (c - b) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2 : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3 : 0 ≤ sin (c - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  nlinarith [mul_nonneg hb.le h3, mul_neg_of_neg_of_pos ha h1, mul_neg_of_neg_of_pos hc h2]

/-- Along a turn of at most `2π`, a sinusoid cannot change sign `−, +, −, +`. -/
theorem psi_four (n : ℝ²) {a₁ a₂ a₃ a₄ : ℝ} (h₁₂ : a₁ ≤ a₂) (h₂₃ : a₂ ≤ a₃) (h₃₄ : a₃ ≤ a₄)
    (h₄₁ : a₄ ≤ a₁ + 2 * π) (h₁ : psi n a₁ < 0) (h₂ : 0 < psi n a₂) (h₃ : psi n a₃ < 0)
    (h₄ : 0 < psi n a₄) : False := by
  by_cases h : a₃ ≤ a₁ + π
  · linarith [psi_three n h₁₂ h₂₃ h h₁ h₃]
  · have := psi_three n (c := a₁ + 2 * π) h₃₄ h₄₁ (by linarith) h₃
      (by rw [psi_add_two_pi]; exact h₁)
    linarith

/-- The same with the signs `+, −, +, −`. -/
theorem psi_four' (n : ℝ²) {a₁ a₂ a₃ a₄ : ℝ} (h₁₂ : a₁ ≤ a₂) (h₂₃ : a₂ ≤ a₃) (h₃₄ : a₃ ≤ a₄)
    (h₄₁ : a₄ ≤ a₁ + 2 * π) (h₁ : 0 < psi n a₁) (h₂ : psi n a₂ < 0) (h₃ : 0 < psi n a₃)
    (h₄ : psi n a₄ < 0) : False :=
  psi_four (-n) h₁₂ h₂₃ h₃₄ h₄₁ (by rw [psi_neg]; linarith) (by rw [psi_neg]; linarith)
    (by rw [psi_neg]; linarith) (by rw [psi_neg]; linarith)

/-! ## Arcs with a monotone tangent angle -/

/-- Gluing two functions at `k`. -/
def cat {X : Type*} (f g : ℝ → X) (k : ℝ) (s : ℝ) : X := if s ≤ k then f s else g s

/-- `Γ` is continuous on `[a, c]`, `α` is nondecreasing there, and on every subinterval where
`ψ_n(α) ≥ 0` the projection `n · Γ` does not decrease. -/
structure IsArc (Γ : ℝ → ℝ²) (α : ℝ → ℝ) (a c : ℝ) : Prop where
  le : a ≤ c
  cont : ContinuousOn Γ (Icc a c)
  mono : MonotoneOn α (Icc a c)
  ms : ∀ n : ℝ², ∀ s₁ s₂, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ c →
    (∀ s ∈ Ioo s₁ s₂, 0 ≤ psi n (α s)) → ⟪Γ s₁, n⟫ ≤ ⟪Γ s₂, n⟫

namespace IsArc

variable {Γ Γ₁ Γ₂ : ℝ → ℝ²} {α α₁ α₂ : ℝ → ℝ} {a k c : ℝ}

theorem eqOn_left : EqOn (cat Γ₁ Γ₂ k) Γ₁ (Icc a k) := fun _ hs => if_pos hs.2

theorem eqOn_right (hΓ : Γ₁ k = Γ₂ k) : EqOn (cat Γ₁ Γ₂ k) Γ₂ (Icc k c) := fun s hs => by
  unfold cat
  by_cases h : s ≤ k
  · rw [if_pos h, le_antisymm h hs.1]; exact hΓ
  · rw [if_neg h]

theorem cat (h₁ : IsArc Γ₁ α₁ a k) (h₂ : IsArc Γ₂ α₂ k c) (hΓ : Γ₁ k = Γ₂ k)
    (hα : α₁ k ≤ α₂ k) : IsArc (L1424B.cat Γ₁ Γ₂ k) (L1424B.cat α₁ α₂ k) a c where
  le := h₁.le.trans h₂.le
  cont := by
    rw [← Icc_union_Icc_eq_Icc h₁.le h₂.le]
    exact (h₁.cont.congr eqOn_left).union_of_isClosed ((h₂.cont.congr (eqOn_right hΓ)))
      isClosed_Icc isClosed_Icc
  mono := by
    intro s hs t ht hst
    unfold L1424B.cat
    by_cases hsk : s ≤ k
    · by_cases htk : t ≤ k
      · rw [if_pos hsk, if_pos htk]; exact h₁.mono ⟨hs.1, hsk⟩ ⟨ht.1, htk⟩ hst
      · push Not at htk
        rw [if_pos hsk, if_neg htk.not_ge]
        exact (h₁.mono ⟨hs.1, hsk⟩ ⟨h₁.le, le_rfl⟩ hsk).trans
          (hα.trans (h₂.mono ⟨le_rfl, h₂.le⟩ ⟨htk.le, ht.2⟩ htk.le))
    · push Not at hsk
      have htk : ¬ t ≤ k := fun h => by linarith
      rw [if_neg hsk.not_ge, if_neg htk]
      exact h₂.mono ⟨hsk.le, hs.2⟩ ⟨(not_le.mp htk).le, ht.2⟩ hst
  ms := by
    intro n s₁ s₂ h₁s h₁₂ h₂s hd
    have L : ∀ s₁ s₂, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ k → (∀ s ∈ Ioo s₁ s₂, 0 ≤ psi n (α₁ s)) →
        ⟪L1424B.cat Γ₁ Γ₂ k s₁, n⟫ ≤ ⟪L1424B.cat Γ₁ Γ₂ k s₂, n⟫ := fun s₁ s₂ h1 h12 h2 hd => by
      rw [eqOn_left ⟨h1, h12.trans h2⟩, eqOn_left ⟨h1.trans h12, h2⟩]
      exact h₁.ms n s₁ s₂ h1 h12 h2 hd
    have R : ∀ s₁ s₂, k ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ c → (∀ s ∈ Ioo s₁ s₂, 0 ≤ psi n (α₂ s)) →
        ⟪L1424B.cat Γ₁ Γ₂ k s₁, n⟫ ≤ ⟪L1424B.cat Γ₁ Γ₂ k s₂, n⟫ := fun s₁ s₂ h1 h12 h2 hd => by
      rw [eqOn_right hΓ ⟨h1, h12.trans h2⟩, eqOn_right hΓ ⟨h1.trans h12, h2⟩]
      exact h₂.ms n s₁ s₂ h1 h12 h2 hd
    have hl : ∀ s ∈ Ioo s₁ s₂, s ≤ k → 0 ≤ psi n (α₁ s) := fun s hs hsk => by
      have := hd s hs; unfold L1424B.cat at this; rwa [if_pos hsk] at this
    have hr : ∀ s ∈ Ioo s₁ s₂, k < s → 0 ≤ psi n (α₂ s) := fun s hs hsk => by
      have := hd s hs; unfold L1424B.cat at this; rwa [if_neg hsk.not_ge] at this
    by_cases h2k : s₂ ≤ k
    · exact L s₁ s₂ h₁s h₁₂ h2k (fun s hs => hl s hs (hs.2.le.trans h2k))
    by_cases h1k : k ≤ s₁
    · exact R s₁ s₂ h1k h₁₂ h₂s (fun s hs => hr s hs (h1k.trans_lt hs.1))
    push Not at h2k h1k
    exact (L s₁ k h₁s h1k.le le_rfl (fun s hs => hl s ⟨hs.1, hs.2.trans h2k⟩ hs.2.le)).trans
      (R k s₂ le_rfl h2k.le h₂s (fun s hs => hr s ⟨h1k.trans hs.1, hs.2⟩ hs.1))

theorem image_cat (h₁ : IsArc Γ₁ α₁ a k) (h₂ : IsArc Γ₂ α₂ k c) (hΓ : Γ₁ k = Γ₂ k) :
    L1424B.cat Γ₁ Γ₂ k '' Icc a c = Γ₁ '' Icc a k ∪ Γ₂ '' Icc k c := by
  rw [← Icc_union_Icc_eq_Icc h₁.le h₂.le, image_union, eqOn_left.image_eq,
    (eqOn_right hΓ).image_eq]

/-- If `n · Γ` decreases strictly, `ψ_n(α) < 0` somewhere in between. -/
theorem exists_neg (h : IsArc Γ α a c) (n : ℝ²) {s₁ s₂ : ℝ} (h1 : a ≤ s₁) (h12 : s₁ ≤ s₂)
    (h2 : s₂ ≤ c) (hlt : ⟪Γ s₂, n⟫ < ⟪Γ s₁, n⟫) : ∃ t ∈ Ioo s₁ s₂, psi n (α t) < 0 := by
  by_contra hc
  push Not at hc
  exact absurd (h.ms n s₁ s₂ h1 h12 h2 hc) (not_le.mpr hlt)

/-- If `n · Γ` increases strictly, `ψ_n(α) > 0` somewhere in between. -/
theorem exists_pos (h : IsArc Γ α a c) (n : ℝ²) {s₁ s₂ : ℝ} (h1 : a ≤ s₁) (h12 : s₁ ≤ s₂)
    (h2 : s₂ ≤ c) (hlt : ⟪Γ s₁, n⟫ < ⟪Γ s₂, n⟫) : ∃ t ∈ Ioo s₁ s₂, 0 < psi n (α t) := by
  obtain ⟨t, ht, h'⟩ := h.exists_neg (-n) h1 h12 h2 (by rw [inner_neg_right, inner_neg_right]; linarith)
  exact ⟨t, ht, by rw [psi_neg] at h'; linarith⟩

end IsArc

/-! ## The maximal set of a projection along a closed arc -/

section Loop

variable {Γ : ℝ → ℝ²} {α : ℝ → ℝ} {L : ℝ}

/-- On a closed arc turning by at most `2π`, the parameters where `n · Γ` is maximal contain one
of the two arcs between any two of them. -/
theorem arc_or (hA : IsArc Γ α 0 L) (hcl : Γ 0 = Γ L) (hw : α L ≤ α 0 + 2 * π) (n : ℝ²)
    {M : ℝ} (hS : ∀ s ∈ Icc 0 L, ⟪Γ s, n⟫ ≤ M) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h12 : s₁ ≤ s₂)
    (h2 : s₂ ≤ L) (hM1 : ⟪Γ s₁, n⟫ = M) (hM2 : ⟪Γ s₂, n⟫ = M) :
    (∀ s ∈ Icc s₁ s₂, ⟪Γ s, n⟫ = M) ∨
      ((∀ s ∈ Icc s₂ L, ⟪Γ s, n⟫ = M) ∧ ∀ s ∈ Icc 0 s₁, ⟪Γ s, n⟫ = M) := by
  have hm : ∀ {x y : ℝ}, x ∈ Icc 0 L → y ∈ Icc 0 L → x ≤ y → α x ≤ α y :=
    fun hx hy hxy => hA.mono hx hy hxy
  by_contra hc
  simp only [not_or, not_and_or, not_forall] at hc
  obtain ⟨⟨s', hs', hne'⟩, hc2⟩ := hc
  have hlt' : ⟪Γ s', n⟫ < M := lt_of_le_of_ne (hS s' ⟨h1.trans hs'.1, hs'.2.trans h2⟩) hne'
  have h0L : ⟪Γ 0, n⟫ = ⟪Γ L, n⟫ := by rw [hcl]
  obtain ⟨t₁, ht₁, ht₁'⟩ := hA.exists_neg n h1 hs'.1 (hs'.2.trans h2) (by linarith)
  obtain ⟨t₂, ht₂, ht₂'⟩ := hA.exists_pos n (h1.trans hs'.1) hs'.2 h2 (by linarith)
  have I : ∀ {t : ℝ} {x y : ℝ}, 0 ≤ x → y ≤ L → t ∈ Ioo x y → t ∈ Icc 0 L :=
    fun hx hy ht => ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩
  have i₁ : t₁ ∈ Icc 0 L := I h1 (hs'.2.trans h2) ht₁
  have i₂ : t₂ ∈ Icc 0 L := I (h1.trans hs'.1) h2 ht₂
  have i0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, h1.trans (h12.trans h2)⟩
  have iL : L ∈ Icc 0 L := ⟨h1.trans (h12.trans h2), le_rfl⟩
  have a12 := hm i₁ i₂ (ht₁.2.le.trans ht₂.1.le)
  rcases hc2 with ⟨s'', hs'', hne''⟩ | ⟨s'', hs'', hne''⟩
  · -- a second dip after `s₂`
    have hlt'' : ⟪Γ s'', n⟫ < M := lt_of_le_of_ne (hS s'' ⟨h1.trans (h12.trans hs''.1), hs''.2⟩) hne''
    obtain ⟨t₃, ht₃, ht₃'⟩ := hA.exists_neg n (h1.trans h12) hs''.1 hs''.2 (by linarith)
    have i₃ : t₃ ∈ Icc 0 L := I (h1.trans h12) hs''.2 ht₃
    have a23 := hm i₂ i₃ (ht₂.2.le.trans ht₃.1.le)
    by_cases hL : ⟪Γ s'', n⟫ < ⟪Γ L, n⟫
    · obtain ⟨t₄, ht₄, ht₄'⟩ := hA.exists_pos n (h1.trans (h12.trans hs''.1)) hs''.2 le_rfl hL
      have i₄ : t₄ ∈ Icc 0 L := I (h1.trans (h12.trans hs''.1)) le_rfl ht₄
      exact psi_four n a12 a23 (hm i₃ i₄ (ht₃.2.le.trans ht₄.1.le))
        ((hm i₄ iL ht₄.2.le).trans (hw.trans (by linarith [hm i0 i₁ i₁.1]))) ht₁' ht₂' ht₃' ht₄'
    · push Not at hL
      obtain ⟨t₀, ht₀, ht₀'⟩ := hA.exists_pos n le_rfl h1 (h12.trans h2) (by linarith)
      have i₀ : t₀ ∈ Icc 0 L := I le_rfl (h12.trans h2) ht₀
      exact psi_four' n (hm i₀ i₁ (ht₀.2.le.trans ht₁.1.le)) a12 a23
        ((hm i₃ iL i₃.2).trans (hw.trans (by linarith [hm i0 i₀ i₀.1]))) ht₀' ht₁' ht₂' ht₃'
  · -- a second dip before `s₁`
    have hlt'' : ⟪Γ s'', n⟫ < M := lt_of_le_of_ne (hS s'' ⟨hs''.1, hs''.2.trans (h12.trans h2)⟩) hne''
    obtain ⟨t₀, ht₀, ht₀'⟩ := hA.exists_pos n hs''.1 hs''.2 (h12.trans h2) (by linarith)
    have i₀ : t₀ ∈ Icc 0 L := I hs''.1 (h12.trans h2) ht₀
    have a01 := hm i₀ i₁ (ht₀.2.le.trans ht₁.1.le)
    by_cases hL : ⟪Γ L, n⟫ < M
    · obtain ⟨t₃, ht₃, ht₃'⟩ := hA.exists_neg n (h1.trans h12) h2 le_rfl (by linarith)
      have i₃ : t₃ ∈ Icc 0 L := I (h1.trans h12) le_rfl ht₃
      exact psi_four' n a01 a12 (hm i₂ i₃ (ht₂.2.le.trans ht₃.1.le))
        ((hm i₃ iL i₃.2).trans (hw.trans (by linarith [hm i0 i₀ i₀.1]))) ht₀' ht₁' ht₂' ht₃'
    · push Not at hL
      obtain ⟨t, ht, ht'⟩ := hA.exists_neg n le_rfl hs''.1 (hs''.2.trans (h12.trans h2))
        (by linarith)
      have i : t ∈ Icc 0 L := I le_rfl (hs''.2.trans (h12.trans h2)) ht
      exact psi_four n (hm i i₀ (ht.2.le.trans ht₀.1.le)) a01 a12
        ((hm i₂ iL i₂.2).trans (hw.trans (by linarith [hm i0 i i.1]))) ht' ht₀' ht₁' ht₂'

/-- Two coordinates determine a point. -/
theorem eq_of_inner {x y n : ℝ²} (hn : n ≠ 0) (h₁ : ⟪x, n⟫ = ⟪y, n⟫)
    (h₂ : ⟪x, !₂[-(n 1), n 0]⟫ = ⟪y, !₂[-(n 1), n 0]⟫) : x = y := by
  rw [inner_eq, inner_eq] at h₁ h₂
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₂
  have hn' : n 0 ^ 2 + n 1 ^ 2 ≠ 0 := by
    intro h
    apply hn
    have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  have e0 : (x 0 - y 0) * (n 0 ^ 2 + n 1 ^ 2) = 0 := by linear_combination n 0 * h₁ - n 1 * h₂
  have e1 : (x 1 - y 1) * (n 0 ^ 2 + n 1 ^ 2) = 0 := by linear_combination n 1 * h₁ + n 0 * h₂
  have f0 := (mul_eq_zero.mp e0).resolve_right hn'
  have f1 := (mul_eq_zero.mp e1).resolve_right hn'
  ext i; fin_cases i
  · simpa using sub_eq_zero.mp f0
  · simpa using sub_eq_zero.mp f1

/-- **The boundary of the hull of a closed arc turning by at most `2π` is the arc.** -/
theorem frontier_convexHull_subset (hA : IsArc Γ α 0 L) (hcl : Γ 0 = Γ L)
    (hw : α L ≤ α 0 + 2 * π) (hint : (interior (convexHull ℝ (Γ '' Icc 0 L))).Nonempty) :
    frontier (convexHull ℝ (Γ '' Icc 0 L)) ⊆ Γ '' Icc 0 L := by
  intro z hz
  have hKc : Convex ℝ (convexHull ℝ (Γ '' Icc 0 L)) := convex_convexHull ℝ _
  have hScpt : IsCompact (Γ '' Icc 0 L) := isCompact_Icc.image_of_continuousOn hA.cont
  have hKcl : IsClosed (convexHull ℝ (Γ '' Icc 0 L)) :=
    (Teardrop.isCompact_convexHull hScpt).isClosed
  have hzK : z ∈ convexHull ℝ (Γ '' Icc 0 L) := hKcl.closure_subset hz.1
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hKc.interior isOpen_interior hz.2
  set n : ℝ² := (InnerProductSpace.toDual ℝ ℝ²).symm f with hn_def
  have hfn : ∀ w, f w = ⟪w, n⟫ := fun w => by
    rw [real_inner_comm, hn_def, InnerProductSpace.toDual_symm_apply]
  have hsupp : ∀ w ∈ convexHull ℝ (Γ '' Icc 0 L), ⟪w, n⟫ ≤ ⟪z, n⟫ := by
    intro w hw
    have hcl' : w ∈ closure (interior (convexHull ℝ (Γ '' Icc 0 L))) := by
      rw [hKc.closure_interior_eq_closure_of_nonempty_interior hint]; exact subset_closure hw
    have : closure (interior (convexHull ℝ (Γ '' Icc 0 L))) ⊆ {x | f x ≤ f z} :=
      closure_minimal (fun x hx => (hf x hx).le) (isClosed_le f.continuous continuous_const)
    have := this hcl'
    simp only [mem_ofPred_eq, hfn] at this
    exact this
  have hn : n ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := hint
    have := hf a ha
    rw [hfn, hfn, h0, inner_zero_right, inner_zero_right] at this
    exact lt_irrefl _ this
  set M := ⟪z, n⟫
  set Jn : ℝ² := !₂[-(n 1), n 0]
  have hS : ∀ s ∈ Icc 0 L, ⟪Γ s, n⟫ ≤ M := fun s hs =>
    hsupp _ (subset_convexHull ℝ _ ⟨s, hs, rfl⟩)
  have hφc : ContinuousOn (fun s => ⟪Γ s, n⟫) (Icc 0 L) :=
    (continuous_id.inner continuous_const).comp_continuousOn hA.cont
  have hγc : ContinuousOn (fun s => ⟪Γ s, Jn⟫) (Icc 0 L) :=
    (continuous_id.inner continuous_const).comp_continuousOn hA.cont
  set D := Icc 0 L ∩ (fun s => ⟪Γ s, n⟫) ⁻¹' {M}
  have hDc : IsCompact D :=
    isCompact_Icc.of_isClosed_subset (hφc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  have hDne : D.Nonempty := by
    obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hA.le) hφc
    refine ⟨s₀, hs₀, ?_⟩
    show ⟪Γ s₀, n⟫ = M
    refine le_antisymm (hS s₀ hs₀) ?_
    have := hull_le (S := Γ '' Icc 0 L) (n := n) (M := ⟪Γ s₀, n⟫)
      (by rintro _ ⟨s, hs, rfl⟩; exact hmax hs) z hzK
    exact this
  obtain ⟨sa, hsa, hmin⟩ := hDc.exists_isMinOn hDne (hγc.mono inter_subset_left)
  obtain ⟨sb, hsb, hmax⟩ := hDc.exists_isMaxOn hDne (hγc.mono inter_subset_left)
  -- the convex set `{n · w < M} ∪ {n · w = M, g(a) ≤ Jn · w ≤ g(b)}` contains the curve
  have hT : ∀ w ∈ convexHull ℝ (Γ '' Icc 0 L), ⟪w, n⟫ < M ∨
      (⟪w, n⟫ = M ∧ ⟪Γ sa, Jn⟫ ≤ ⟪w, Jn⟫ ∧ ⟪w, Jn⟫ ≤ ⟪Γ sb, Jn⟫) := by
    refine fun w hw => convexHull_min (t := {w : ℝ² | ⟪w, n⟫ < M ∨
      (⟪w, n⟫ = M ∧ ⟪Γ sa, Jn⟫ ≤ ⟪w, Jn⟫ ∧ ⟪w, Jn⟫ ≤ ⟪Γ sb, Jn⟫)}) ?_ ?_ hw
    · rintro _ ⟨s, hs, rfl⟩
      rcases (hS s hs).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hmin ⟨hs, h⟩, hmax ⟨hs, h⟩⟩
    · intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; subst hab; simpa using hy
      rcases hb.eq_or_lt with rfl | hb'
      · rw [add_zero] at hab; subst hab; simpa using hx
      have hM : M = a * M + b * M := by rw [← add_mul, hab, one_mul]
      rcases hx with hx | ⟨hx1, hx2, hx3⟩ <;> rcases hy with hy | ⟨hy1, hy2, hy3⟩
      · left; nlinarith [mul_lt_mul_of_pos_left hx ha', mul_lt_mul_of_pos_left hy hb']
      · left; rw [hy1]; nlinarith [mul_lt_mul_of_pos_left hx ha']
      · left; rw [hx1]; nlinarith [mul_lt_mul_of_pos_left hy hb']
      · right
        refine ⟨by rw [hx1, hy1]; linarith, ?_, ?_⟩
        · have hg : ⟪Γ sa, Jn⟫ = a * ⟪Γ sa, Jn⟫ + b * ⟪Γ sa, Jn⟫ := by rw [← add_mul, hab, one_mul]
          nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]
        · have hg : ⟪Γ sb, Jn⟫ = a * ⟪Γ sb, Jn⟫ + b * ⟪Γ sb, Jn⟫ := by rw [← add_mul, hab, one_mul]
          nlinarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb]
  have hzJ : ⟪Γ sa, Jn⟫ ≤ ⟪z, Jn⟫ ∧ ⟪z, Jn⟫ ≤ ⟪Γ sb, Jn⟫ := by
    rcases hT z hzK with h | h
    · exact absurd h (lt_irrefl _)
    · exact h.2
  have hzu : ⟪z, Jn⟫ ∈ uIcc ⟪Γ sa, Jn⟫ ⟪Γ sb, Jn⟫ := mem_uIcc.mpr (Or.inl hzJ)
  -- hitting `z` along an arc of the supporting line
  have hit : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → (∀ s ∈ Icc x y, ⟪Γ s, n⟫ = M) →
      ⟪z, Jn⟫ ∈ uIcc ⟪Γ x, Jn⟫ ⟪Γ y, Jn⟫ → z ∈ Γ '' Icc 0 L := by
    intro x y hx hxy hy hE hv
    have hsub : uIcc x y ⊆ Icc 0 L := by
      rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx hy
    obtain ⟨s, hs, hs'⟩ := intermediate_value_uIcc (hγc.mono hsub) hv
    rw [uIcc_of_le hxy] at hs
    refine ⟨s, ⟨hx.trans hs.1, hs.2.trans hy⟩, eq_of_inner hn ?_ hs'⟩
    exact hE s hs
  have i0L : (0 : ℝ) ≤ L := hA.le
  -- order the two parameters
  have key : ∀ x y, x ∈ D → y ∈ D → x ≤ y → ⟪z, Jn⟫ ∈ uIcc ⟪Γ x, Jn⟫ ⟪Γ y, Jn⟫ →
      z ∈ Γ '' Icc 0 L := by
    intro x y hx hy hxy hv
    rcases arc_or hA hcl hw n hS hx.1.1 hxy hy.1.2 hx.2 hy.2 with h | ⟨hR, hL⟩
    · exact hit x y hx.1.1 hxy hy.1.2 h hv
    · have hγ0 : ⟪Γ 0, Jn⟫ = ⟪Γ L, Jn⟫ := by rw [hcl]
      rw [uIcc_comm] at hv
      rcases uIcc_subset_uIcc_union_uIcc (b := ⟪Γ L, Jn⟫) hv with hv | hv
      · exact hit y L hy.1.1 hy.1.2 le_rfl hR hv
      · rw [← hγ0] at hv
        exact hit 0 x le_rfl hx.1.1 hx.1.2 hL hv
  rcases le_total sa sb with h | h
  · exact key sa sb hsa hsb h hzu
  · exact key sb sa hsb hsa h (by rw [uIcc_comm]; exact hzu)

end Loop


/-! ## Pieces -/

theorem le_of_deriv_nonneg_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u)
    {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) (hd : ∀ u ∈ Ioo x y, 0 ≤ f' u) :
    f x ≤ f y := by
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hax hyb
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc x y) (f := f)
    (fun u hu => ((hf u (hsub hu)).continuousWithinAt).mono hsub)
    (fun u hu => by
      rw [interior_Icc] at hu
      exact (hasDerivAt_of_mem_Ioo (hf u (hsub (Ioo_subset_Icc_self hu)))
        ⟨hax.trans_lt hu.1, hu.2.trans_le hyb⟩).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [interior_Icc] at hu
      rw [(hasDerivAt_of_mem_Ioo (hf u (hsub (Ioo_subset_Icc_self hu)))
        ⟨hax.trans_lt hu.1, hu.2.trans_le hyb⟩).deriv]
      exact hd u hu)
  exact hm ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- A segment from `x` to `y`, in a direction of angle `β`, on the parameter interval `[k, k + 1]`. -/
theorem isArc_seg (x y : ℝ²) {l β k k' : ℝ} (hk : k' = k + 1) (hl : 0 ≤ l)
    (hd : ∀ n, ⟪y - x, n⟫ = l * psi n β) :
    IsArc (fun s => x + (s - k) • (y - x)) (fun _ => β) k k' where
  le := by linarith
  cont := by fun_prop
  mono := monotoneOn_const
  ms := by
    intro n s₁ s₂ _ h₁₂ _ hd'
    rcases h₁₂.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hψ := hd' ((s₁ + s₂) / 2) ⟨by linarith, by linarith⟩
    simp only [inner_add_left, real_inner_smul_left, hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁₂) (mul_nonneg hl hψ)]

theorem image_seg (x y : ℝ²) {k k' : ℝ} (hk : k' = k + 1) :
    (fun s => x + (s - k) • (y - x)) '' Icc k k' = segment ℝ x y := by
  rw [segment_eq_image', hk]
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s - k, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + k, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp only [add_sub_cancel_right]⟩

/-- A differentiable arc `F` on `[0, κ]` whose tangent `F'` has angle `G`, reparametrized
on `[k, k + 1]`. -/
theorem isArc_piece (F F' : ℝ → ℝ²) (r G : ℝ → ℝ) {κ k k' : ℝ} (hκ : 0 < κ) (hk : k' = k + 1)
    (hF : ∀ u ∈ Icc 0 κ, HasDerivWithinAt F (F' u) (Icc 0 κ) u)
    (hr : ∀ u ∈ Icc 0 κ, 0 ≤ r u) (hG : MonotoneOn G (Icc 0 κ))
    (hF' : ∀ u ∈ Icc 0 κ, ∀ n, ⟪F' u, n⟫ = r u * psi n (G u)) :
    IsArc (fun s => F (κ * (s - k))) (fun s => G (κ * (s - k))) k k' := by
  have hmaps : ∀ s ∈ Icc k k', κ * (s - k) ∈ Icc 0 κ := fun s hs => by
    rw [hk] at hs
    exact ⟨mul_nonneg hκ.le (by linarith [hs.1]), by nlinarith [hs.2]⟩
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · exact ContinuousOn.comp (fun u hu => (hF u hu).continuousWithinAt)
      (by fun_prop : Continuous fun s : ℝ => κ * (s - k)).continuousOn hmaps
  · intro s hs t ht hst
    exact hG (hmaps s hs) (hmaps t ht) (by nlinarith)
  · intro n s₁ s₂ h1 h12 h2 hd
    refine le_of_deriv_nonneg_Ioo (f := fun u => ⟪F u, n⟫) (f' := fun u => r u * psi n (G u))
      (fun u hu => (hasDerivWithinAt_inner_const n (hF u hu)).congr_deriv (hF' u hu n))
      (hmaps s₁ ⟨h1, h12.trans h2⟩).1 (by nlinarith) (hmaps s₂ ⟨h1.trans h12, h2⟩).2
      (fun u hu => ?_)
    have hu' : u ∈ Icc 0 κ :=
      ⟨(hmaps s₁ ⟨h1, h12.trans h2⟩).1.trans hu.1.le, hu.2.le.trans (hmaps s₂ ⟨h1.trans h12, h2⟩).2⟩
    have hs : k + u / κ ∈ Ioo s₁ s₂ := by
      constructor
      · have : κ * (s₁ - k) < u := hu.1
        have : s₁ - k < u / κ := by rw [lt_div_iff₀ hκ]; linarith [mul_comm κ (s₁ - k)]
        linarith
      · have : u < κ * (s₂ - k) := hu.2
        have : u / κ < s₂ - k := by rw [div_lt_iff₀ hκ]; linarith [mul_comm κ (s₂ - k)]
        linarith
    have := hd _ hs
    rw [show κ * (k + u / κ - k) = u by field_simp; ring] at this
    exact mul_nonneg (hr u hu') this

theorem image_piece (F : ℝ → ℝ²) {κ k k' : ℝ} (hκ : 0 < κ) (hk : k' = k + 1) :
    (fun s => F (κ * (s - k))) '' Icc k k' = F '' Icc 0 κ := by
  rw [hk]
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨κ * (s - k), ⟨mul_nonneg hκ.le (by linarith [hs.1]), by nlinarith [hs.2]⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨k + u / κ, ⟨by linarith [div_nonneg hu.1 hκ.le], ?_⟩, by
      simp only; congr 1; field_simp; ring⟩
    have : u / κ ≤ 1 := by rw [div_le_one hκ]; exact hu.2
    linarith

/-! ## The loop of Lemma 14.2.4 -/

/-- The tangent angle of the corner path: `3π/2 + arctan(slope)`. -/
def angleQ (θ : ℝ) (ρA ρC : ℝ → ℝ) (u : ℝ) : ℝ := 3 * π / 2 + arctan (slope θ ρA ρC u)

/-- The closed curve of Lemma 14.2.4 as one loop on `[0, 7]`. -/
def loop (κ : ℝ) (A C q : ℝ → ℝ²) (Pm Pp : ℝ²) : ℝ → ℝ² :=
  cat (fun s => q (κ * (s - 0))) (cat (fun s => q κ + (s - 1) • (Pm - q κ))
    (cat (fun s => Pm + (s - 2) • (C 0 - Pm)) (cat (fun s => C (κ * (s - 3)))
      (cat (fun s => A (κ * (s - 4))) (cat (fun s => A κ + (s - 5) • (Pp - A κ))
        (fun s => Pp + (s - 6) • (q 0 - Pp)) 6) 5) 4) 3) 2) 1

/-- Its tangent angle. -/
def loopAngle (θ κ : ℝ) (ρA ρC : ℝ → ℝ) : ℝ → ℝ :=
  cat (fun s => angleQ θ ρA ρC (κ * (s - 0))) (cat (fun _ => θ + κ + π)
    (cat (fun _ => 2 * π) (cat (fun s => 2 * π + κ * (s - 3))
      (cat (fun s => 2 * π + θ + κ * (s - 4)) (cat (fun _ => 2 * π + θ + κ)
        (fun _ => 3 * π) 6) 5) 4) 3) 2) 1

namespace Hyp

variable {θ κ : ℝ} {ρA ρC dA dC : ℝ → ℝ} {A C q : ℝ → ℝ²} {Pm Pp : ℝ²} {l₁ μ₁ l₂ μ₂ : ℝ}
variable (H : Hyp θ κ ρA ρC dA dC A C q Pm Pp l₁ μ₁ l₂ μ₂)
include H

theorem angleQ_mono : MonotoneOn (angleQ θ ρA ρC) (Icc 0 κ) := fun x hx y hy hxy => by
  unfold angleQ
  linarith [arctan_mono (H.slope_mono hx hy hxy)]

/-- The tangent of the corner path at `q(κ)` turns, at most, to the direction `−v₁(κ)`. -/
theorem angleQ_κ_le : angleQ θ ρA ρC κ ≤ θ + κ + π := by
  unfold angleQ
  set σ := slope θ ρA ρC κ
  have hQ : Qx θ ρA ρC κ * sin (θ + κ) - Qy θ ρA ρC κ * cos (θ + κ) = -(ρC κ * sin θ) := by
    unfold Qx Qy
    rw [show sin θ = sin ((θ + κ) - κ) by ring_nf, sin_sub]; ring
  have hneg : σ * sin (θ + κ) + cos (θ + κ) ≤ 0 := by
    rw [H.Qx_eq H.memκ] at hQ
    have h1 := H.Qy_neg H.memκ
    have h2 := mul_pos (H.posC κ H.memκ) H.sin_pos
    by_contra hc; push Not at hc
    nlinarith [mul_pos (neg_pos.mpr h1) hc]
  by_contra hc
  push Not at hc
  have hx := arctan_lt_pi_div_two σ
  have hφ : θ + κ - π / 2 - arctan σ < 0 := by linarith
  have hφ' : -(π / 2) < θ + κ - π / 2 - arctan σ := by linarith [H.h0, H.κ_pos]
  have hs := sin_neg_of_neg_of_neg_pi_lt hφ (by linarith)
  rw [sin_sub, sin_sub_pi_div_two, cos_sub_pi_div_two, sin_arctan, cos_arctan] at hs
  have hsq : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have : (-cos (θ + κ) - sin (θ + κ) * σ) / √(1 + σ ^ 2) < 0 := by
    rw [sub_div]; field_simp at hs ⊢; linarith
  rw [div_neg_iff] at this
  rcases this with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · linarith

theorem arc_loop : IsArc (loop κ A C q Pm Pp) (loopAngle θ κ ρA ρC) 0 7 ∧
    loop κ A C q Pm Pp '' Icc 0 7 = curve κ A C q Pm Pp := by
  have hκ := H.κ_pos
  have hθκ : θ + κ ≤ π := by linarith [H.κ_le]
  -- the seven pieces
  have p0 := isArc_piece q (fun u => -(ρA u • v1 θ u) - ρC u • v2 u)
    (fun u => -Qy θ ρA ρC u * √(1 + slope θ ρA ρC u ^ 2)) (angleQ θ ρA ρC) hκ
    (k := 0) (k' := 1) (by norm_num) (fun u hu => H.arcq u hu)
    (fun u hu => mul_nonneg (by linarith [H.Qy_neg hu]) (Real.sqrt_nonneg _)) (angleQ_mono H)
    (fun u hu n => by
      rw [Qvec_inner, H.Qx_eq hu]
      unfold psi angleQ
      rw [show 3 * π / 2 + arctan (slope θ ρA ρC u) =
        (arctan (slope θ ρA ρC u) + π / 2) + π by ring, cos_add_pi, sin_add_pi,
        cos_add_pi_div_two, sin_add_pi_div_two, sin_arctan, cos_arctan]
      have hsq : 0 < √(1 + slope θ ρA ρC u ^ 2) := Real.sqrt_pos.mpr (by positivity)
      field_simp
      ring)
  have p1 := isArc_seg (q κ) Pm (k := 1) (k' := 2) (l := l₁) (β := θ + κ + π) (by norm_num)
    H.l₁_nonneg (fun n => by
      rw [H.segPm, add_sub_cancel_left, real_inner_smul_left, inner_neg_left, inner_v1_coords]
      unfold psi; rw [cos_add_pi, sin_add_pi]; ring)
  have p2 := isArc_seg Pm (C 0) (k := 2) (k' := 3) (l := μ₁) (β := 2 * π) (by norm_num)
    H.μ₁_nonneg (fun n => by
      rw [H.segC0, add_sub_cancel_left, real_inner_smul_left, inner_ex_coords]
      unfold psi; simp)
  have p3 := isArc_piece C (fun u => ρC u • v2 u) ρC (fun u => 2 * π + u) hκ
    (k := 3) (k' := 4) (by norm_num) (fun u hu => H.arcC u hu) (fun u hu => (H.posC u hu).le)
    (fun x _ y _ hxy => by linarith)
    (fun u _ n => by
      rw [real_inner_smul_left, inner_v2_coords]
      unfold psi; rw [add_comm (2 * π), cos_add_two_pi, sin_add_two_pi])
  have p4 := isArc_piece A (fun u => ρA u • v1 θ u) ρA (fun u => 2 * π + θ + u) hκ
    (k := 4) (k' := 5) (by norm_num) (fun u hu => H.arcA u hu) (fun u hu => (H.posA u hu).le)
    (fun x _ y _ hxy => by linarith)
    (fun u _ n => by
      rw [real_inner_smul_left, inner_v1_coords]
      unfold psi; rw [show 2 * π + θ + u = (θ + u) + 2 * π by ring, cos_add_two_pi,
        sin_add_two_pi])
  have p5 := isArc_seg (A κ) Pp (k := 5) (k' := 6) (l := l₂) (β := 2 * π + θ + κ) (by norm_num)
    H.l₂_nonneg (fun n => by
      rw [H.segPp, add_sub_cancel_left, real_inner_smul_left, inner_v1_coords]
      unfold psi; rw [show 2 * π + θ + κ = (θ + κ) + 2 * π by ring, cos_add_two_pi,
        sin_add_two_pi])
  have p6 := isArc_seg Pp (q 0) (k := 6) (k' := 7) (l := μ₂) (β := 3 * π) (by norm_num)
    H.μ₂_nonneg (fun n => by
      rw [H.segq0, add_sub_cancel_left, real_inner_smul_left, inner_neg_left, inner_ex_coords]
      unfold psi
      rw [show 3 * π = π + 2 * π by ring, cos_add_two_pi, sin_add_two_pi, cos_pi, sin_pi]; ring)
  -- gluing
  have j5 : (fun s : ℝ => A κ + (s - 5) • (Pp - A κ)) 6 = (fun s : ℝ => Pp + (s - 6) • (q 0 - Pp)) 6 := by
    norm_num
  have r5 := p5.cat p6 j5 (by linarith)
  have j4 : (fun s : ℝ => A (κ * (s - 4))) 5 = cat (fun s : ℝ => A κ + (s - 5) • (Pp - A κ))
      (fun s : ℝ => Pp + (s - 6) • (q 0 - Pp)) 6 5 := by norm_num [cat]
  have r4 := p4.cat r5 j4 (by norm_num [cat])
  have j3 : (fun s : ℝ => C (κ * (s - 3))) 4 = cat (fun s : ℝ => A (κ * (s - 4))) (cat (fun s : ℝ => A κ + (s - 5) • (Pp - A κ))
      (fun s : ℝ => Pp + (s - 6) • (q 0 - Pp)) 6) 5 4 := by norm_num [cat, H.close]
  have r3 := p3.cat r4 j3 (by norm_num [cat]; linarith [H.κ_le, H.h0])
  have j2 : (fun s : ℝ => Pm + (s - 2) • (C 0 - Pm)) 3 = cat (fun s : ℝ => C (κ * (s - 3))) (cat (fun s : ℝ => A (κ * (s - 4))) (cat (fun s : ℝ => A κ + (s - 5) • (Pp - A κ))
      (fun s : ℝ => Pp + (s - 6) • (q 0 - Pp)) 6) 5) 4 3 := by norm_num [cat]
  have r2 := p2.cat r3 j2 (by norm_num [cat])
  have j1 : (fun s : ℝ => q κ + (s - 1) • (Pm - q κ)) 2 = cat (fun s : ℝ => Pm + (s - 2) • (C 0 - Pm)) (cat (fun s : ℝ => C (κ * (s - 3))) (cat (fun s : ℝ => A (κ * (s - 4))) (cat (fun s : ℝ => A κ + (s - 5) • (Pp - A κ))
      (fun s : ℝ => Pp + (s - 6) • (q 0 - Pp)) 6) 5) 4) 3 2 := by norm_num [cat]
  have r1 := p1.cat r2 j1 (by norm_num [cat]; linarith)
  have j0 : (fun s : ℝ => q (κ * (s - 0))) 1 = cat (fun s : ℝ => q κ + (s - 1) • (Pm - q κ)) (cat (fun s : ℝ => Pm + (s - 2) • (C 0 - Pm)) (cat (fun s : ℝ => C (κ * (s - 3))) (cat (fun s : ℝ => A (κ * (s - 4))) (cat (fun s : ℝ => A κ + (s - 5) • (Pp - A κ))
      (fun s : ℝ => Pp + (s - 6) • (q 0 - Pp)) 6) 5) 4) 3) 2 1 := by norm_num [cat]
  have r0 := p0.cat r1 j0 (by norm_num [cat]; linarith [angleQ_κ_le H])
  refine ⟨r0, ?_⟩
  rw [loop, IsArc.image_cat p0 r1 j0, IsArc.image_cat p1 r2 j1, IsArc.image_cat p2 r3 j2,
    IsArc.image_cat p3 r4 j3, IsArc.image_cat p4 r5 j4, IsArc.image_cat p5 p6 j5,
    image_piece q hκ (by norm_num), image_seg _ _ (by norm_num), image_seg _ _ (by norm_num),
    image_piece C hκ (by norm_num), image_piece A hκ (by norm_num), image_seg _ _ (by norm_num),
    image_seg _ _ (by norm_num)]
  unfold curve
  simp only [union_assoc]

/-- **Lemma 14.2.4, the boundary.** Every boundary point of the body lies on the curve. -/
theorem frontier_body_subset : frontier (body κ A C q Pm Pp) ⊆ curve κ A C q Pm Pp := by
  obtain ⟨hA, himg⟩ := arc_loop H
  have hcl : loop κ A C q Pm Pp 0 = loop κ A C q Pm Pp 7 := by norm_num [loop, cat]
  have hw : loopAngle θ κ ρA ρC 7 ≤ loopAngle θ κ ρA ρC 0 + 2 * π := by
    norm_num [loopAngle, cat, angleQ]
    linarith [neg_pi_div_two_lt_arctan (slope θ ρA ρC 0)]
  have hint := H.interior_body_nonempty
  rw [body, ← himg] at hint ⊢
  exact frontier_convexHull_subset hA hcl hw hint

end Hyp

/-- **Lemma 14.2.4** (Convexity of the three contact arcs), full form. Under the printed
hypotheses `Hyp`, the closed curve `Γ : q → P⁻ → C → A → P⁺ → q` is exactly the boundary of
the convex body `K = conv Γ` (compact, convex, with nonempty interior): the curve bounds a
convex body. The outward normals `e₁(t)`, `e₂(t)`, `−(ϱ_A e₁ + ϱ_C e₂)(t)` support `K` at
`A(t)`, `C(t)`, `q(t)` for every `t ∈ [0, κ]`. -/
theorem lemma_14_2_4_full {θ κ : ℝ} {ρA ρC dA dC : ℝ → ℝ} {A C q : ℝ → ℝ²} {Pm Pp : ℝ²}
    {l₁ μ₁ l₂ μ₂ : ℝ} (H : Hyp θ κ ρA ρC dA dC A C q Pm Pp l₁ μ₁ l₂ μ₂) :
    frontier (body κ A C q Pm Pp) = curve κ A C q Pm Pp ∧
    IsCompact (body κ A C q Pm Pp) ∧ Convex ℝ (body κ A C q Pm Pp) ∧
    (interior (body κ A C q Pm Pp)).Nonempty ∧
    (∀ t ∈ Icc 0 κ, ∀ z ∈ body κ A C q Pm Pp, ⟪z - A t, e1 θ t⟫ ≤ 0) ∧
    (∀ t ∈ Icc 0 κ, ∀ z ∈ body κ A C q Pm Pp, ⟪z - C t, e2 t⟫ ≤ 0) ∧
    (∀ t ∈ Icc 0 κ, ∀ z ∈ body κ A C q Pm Pp,
      ⟪z - q t, -(ρA t • e1 θ t + ρC t • e2 t)⟫ ≤ 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lemma_14_2_4 H
  exact ⟨subset_antisymm (Hyp.frontier_body_subset H) h4, h1, h2, h3, h5, h6, h7⟩

end AngledSofa.Paper.L1424B
