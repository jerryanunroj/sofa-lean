import SofaProof.Paper.Ch13_T1345Sofa
import SofaProof.Paper.Ch13_L1336

/-!
# Theorem 13.4.5 (Three-phase validity), as printed

`theorem_13_4_5_full` proves Theorem 13.4.5 with exactly the printed hypotheses: `π/2 < θ < π`,
`t₁ ∈ (0, θ/2)` solving (13.11) (`ThreePhaseSpec θ t₁`), (T1), (T2) and (T3).  Unlike
`ThreeSofa.theorem_13_4_5` (`Ch13_T1345`) it does not assume `G(0) ≥ 0` (Remark 13.4.6).

* `ρ_β ≥ 0` in the form (13.13), and `0 ≤ ρ_β ≤ 1` off the breaks.
* `ℓ = ∫₀^θ ρ_β cos > 0` and the rectangle of (N1) come from Lemma 13.3.6 with `C = 1`
  (`Hyp.rect`): its hypotheses are `F, G > 0` on the open core (`Hyp.FF_pos`), `G ≥ F` on
  `[t₁, θ/2]`, `F(θ/2) < 1`, `1/2 ≤ ρ_β < 1` on `[0, ψ)`, `ρ_β ≤ 1`, and (T3).
* (N1): `Σ = E_D([0, ψ]) ∪ q([t₁, θ - t₁]) ∪ E_B([t₁, θ])` (`sigma`) is a simple arc.  It is
  the image of `[0, 2H]` under the continuous injective map `arc`, which runs up the left branch
  `x = Ln(y)` (the `D`-tail, then the reversed right half of the core) and down the right branch
  `x = 2x₀ - Ln(y)` (the left half of the core, then the `B`-tail) (`Hyp.image_ptL`,
  `Hyp.image_ptR`, `Hyp.image_arc`, `Hyp.arc_injOn`).  Injectivity uses that the height is
  strictly monotone on each branch and that `Ln(y) < x₀` for `y < H`.  The tails are disjoint
  (`Hyp.tails_disjoint`), and `Σ \ {E_D(0), E_B(θ)}` lies in `(x₀ - ℓ, x₀ + ℓ) × (0, 1)`
  (`Hyp.sigma_rect`).  The slice description `Hyp.sigma_slice` identifies the set
  `nicheOf` used for `N ∪ b°` in `Valid3.sofa` with the region between the two points of `Σ` at
  each height.
* (N2): `Σ` misses every open wedge `W(t)` for `0 ≤ t ≤ θ` (`Hyp.sigma_not_wedge`).
* `S = K \ (N ∪ b°)` (`Valid3.sofa`, from `Ch13_T1345Sofa`) is a pattern-I moving sofa of area
  `∫₀^θ ρ_β (1 + cos t) dt = threePhaseArea θ t₁` (`Hyp.integral_rhoBeta_area`).

**Departures.**  `N` is not defined as the interior of the Jordan curve `Σ ∪ b` (Mathlib has no
Jordan curve theorem); `N ∪ b°` is given height by height, as justified by `Hyp.sigma_slice`.
We prove `S ⊆ G_θ` but not `S = G_θ`; the theorem's conclusion is about `S`, as printed.  (N2) is
proved for all `t ∈ [0, θ]`, which includes the printed `0 < t < θ`.
-/

noncomputable section

namespace AngledSofa.ThreeSofa.Valid3

open Real Set Filter Topology MeasureTheory
open AngledSofa.FiveSofa (pt pt_zero pt_one continuous_pt)
open AngledSofa.ObtuseMono (rhoB)

set_option linter.unusedSectionVars false

/-! ## The arc `Σ` -/

/-- The tail point `E_D(t)`. -/
def edP (θ t₁ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt (FiveSofa.ED1 θ (threePhaseArm θ t₁) t) (FiveSofa.ED2 θ (threePhaseArm θ t₁) t)

/-- The inner corner `q(t)`. -/
def qP (θ t₁ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt (FiveSofa.Q1 θ (threePhaseArm θ t₁) t) (FiveSofa.Q2 θ (threePhaseArm θ t₁) t)

/-- The tail point `E_B(t)`. -/
def ebP (θ t₁ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt (FiveSofa.EB1 θ (threePhaseArm θ t₁) t) (FiveSofa.EB2 θ (threePhaseArm θ t₁) t)

/-- **The arc `Σ` of (N1)**: the `D`-tail `E_D([0, ψ])`, the core `q([t₁, θ - t₁])` and the
`B`-tail `E_B([t₁, θ])`, for the three-phase datum (`φ = t₁`, `ψ = χ = θ - t₁`). -/
def sigma (θ t₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  edP θ t₁ '' Icc 0 (θ - t₁) ∪ qP θ t₁ '' Icc t₁ (θ - t₁) ∪ ebP θ t₁ '' Icc t₁ θ

/-- The left branch of `Σ` at height `y`. -/
def ptL (θ t₁ y : ℝ) : EuclideanSpace ℝ (Fin 2) := pt (Ln θ t₁ y) y

/-- The right branch of `Σ` at height `y`. -/
def ptR (θ t₁ y : ℝ) : EuclideanSpace ℝ (Fin 2) := pt (2 * x0 θ t₁ - Ln θ t₁ y) y

/-- A parametrization of `Σ` by `[0, 2H]`: up the left branch by height, then down the right
branch. -/
def arc (θ t₁ s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if s ≤ Hn θ t₁ then pt (Lne θ t₁ s) s
  else pt (2 * x0 θ t₁ - Lne θ t₁ (2 * Hn θ t₁ - s)) (2 * Hn θ t₁ - s)

theorem pt_eq_pt {a b c d : ℝ} : pt a b = pt c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

namespace Hyp

variable {θ t₁ : ℝ} (H : ThreeSofa.Hyp θ t₁) (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1)
  (h2 : T2 θ t₁)
include H h1 h1' h2

omit h1 h1' h2 in
theorem ED1_eq {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ θ - t₁) :
    FiveSofa.ED1 θ (threePhaseArm θ t₁) t = ex θ t₁ t := by
  rw [ex, H.cx_eq h0 ht]; rfl

omit h1 h1' h2 in
theorem ED2_eq {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ θ - t₁) :
    FiveSofa.ED2 θ (threePhaseArm θ t₁) t = ey θ t₁ t := by
  rw [ey, H.cy_eq h0 ht]; rfl

omit h1 h1' h2 in
theorem edP_eq {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ θ - t₁) :
    edP θ t₁ t = pt (ex θ t₁ t) (ey θ t₁ t) := by
  rw [edP, ED1_eq H h0 ht, ED2_eq H h0 ht]

omit H h1 h1' h2 in
theorem qP_eq (t : ℝ) : qP θ t₁ t = pt (qx θ t₁ t) (qy θ t₁ t) := rfl

omit h1 h1' h2 in
theorem x0_eq : FiveSofa.Q1 θ (threePhaseArm θ t₁) (θ / 2) = x0 θ t₁ := H.qx_half

omit h1 h1' h2 in
theorem ebP_eq {s : ℝ} (h0 : t₁ ≤ s) (hs : s ≤ θ) :
    ebP θ t₁ s = pt (2 * x0 θ t₁ - ex θ t₁ (θ - s)) (ey θ t₁ (θ - s)) := by
  have he := (Ch13.lemma_13_2_4_e H.sin_ne H.continuous_arm).2.2.2.2.1 (θ - s)
  rw [sub_sub_cancel, x0_eq H] at he
  rw [ebP, ← he.1, ← he.2, ED1_eq H (by linarith) (by linarith),
    ED2_eq H (by linarith) (by linarith)]

theorem qy_psi_lt_Hn : qy θ t₁ (θ - t₁) < Hn θ t₁ :=
  (H.qy_strictAnti h1) ⟨le_rfl, by linarith [H.t1_lt]⟩ ⟨by linarith [H.t1_lt], le_rfl⟩
    (by linarith [H.t1_lt])

theorem Ln_of_tail {τ : ℝ} (hτ : τ ∈ Icc 0 (θ - t₁)) : Ln θ t₁ (ey θ t₁ τ) = ex θ t₁ τ := by
  have hy : ey θ t₁ τ ∈ Icc 0 (qy θ t₁ (θ - t₁)) := by
    rw [← H.image_ey h1 h1' h2]; exact mem_image_of_mem _ hτ
  obtain ⟨τ', hτ', he, hL⟩ := H.Ln_tail h1 h1' h2 hy
  rw [hL, (H.ey_strictMono h1 h1' h2).injOn hτ' hτ he]

theorem Ln_of_core {κ : ℝ} (hκ : κ ∈ Icc (θ / 2) (θ - t₁)) :
    Ln θ t₁ (qy θ t₁ κ) = qx θ t₁ κ := by
  have hψ : θ - t₁ ∈ Icc 0 (θ - t₁) := ⟨H.psi_pos.le, le_rfl⟩
  rcases eq_or_lt_of_le hκ.2 with e | hlt
  · rw [e, H.qy_psi, Ln_of_tail H h1 h1' h2 hψ, H.qx_psi]
  have hy : qy θ t₁ κ ∈ Ioc (qy θ t₁ (θ - t₁)) (Hn θ t₁) :=
    ⟨(H.qy_strictAnti h1) hκ ⟨by linarith [H.t1_lt], le_rfl⟩ hlt,
      (H.qy_strictAnti h1).antitoneOn ⟨le_rfl, by linarith [H.t1_lt]⟩ hκ hκ.1⟩
  obtain ⟨κ', hκ', he, hL⟩ := H.Ln_core h1 h1' h2 hy
  rw [hL, (H.qy_strictAnti h1).injOn hκ' hκ he]

theorem ey_mem {τ : ℝ} (hτ : τ ∈ Icc 0 (θ - t₁)) : ey θ t₁ τ ∈ Icc 0 (Hn θ t₁) := by
  have hy : ey θ t₁ τ ∈ Icc 0 (qy θ t₁ (θ - t₁)) := by
    rw [← H.image_ey h1 h1' h2]; exact mem_image_of_mem _ hτ
  exact ⟨hy.1, hy.2.trans (H.qy_psi_le_Hn h1 h1' h2)⟩

theorem qy_mem {κ : ℝ} (hκ : κ ∈ Icc (θ / 2) (θ - t₁)) : qy θ t₁ κ ∈ Icc 0 (Hn θ t₁) :=
  ⟨(qy_core_pos H h1 ⟨by linarith [H.t1_lt, hκ.1], hκ.2⟩).le,
    (H.qy_strictAnti h1).antitoneOn ⟨le_rfl, by linarith [H.t1_lt]⟩ hκ hκ.1⟩

/-- **The left branch of `Σ`**: the `D`-tail and the right half `q([θ/2, θ - t₁])` of the
core are the graph `x = Ln(y)`, `0 ≤ y ≤ H`. -/
theorem image_ptL : ptL θ t₁ '' Icc 0 (Hn θ t₁) =
    edP θ t₁ '' Icc 0 (θ - t₁) ∪ qP θ t₁ '' Icc (θ / 2) (θ - t₁) := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases le_or_gt y (qy θ t₁ (θ - t₁)) with h | h
    · obtain ⟨τ, hτ, he, hL⟩ := H.Ln_tail h1 h1' h2 ⟨hy.1, h⟩
      exact Or.inl ⟨τ, hτ, by rw [edP_eq H hτ.1 hτ.2, ptL, hL, he]⟩
    · obtain ⟨κ, hκ, he, hL⟩ := H.Ln_core h1 h1' h2 ⟨h, hy.2⟩
      exact Or.inr ⟨κ, hκ, by rw [qP_eq, ptL, hL, he]⟩
  · rintro (⟨τ, hτ, rfl⟩ | ⟨κ, hκ, rfl⟩)
    · exact ⟨_, ey_mem H h1 h1' h2 hτ, by
        rw [edP_eq H hτ.1 hτ.2, ptL, Ln_of_tail H h1 h1' h2 hτ]⟩
    · exact ⟨_, qy_mem H h1 h1' h2 hκ, by rw [qP_eq, ptL, Ln_of_core H h1 h1' h2 hκ]⟩

/-- **The right branch of `Σ`**: the `B`-tail and the left half `q([t₁, θ/2])` of the core
are the graph `x = 2x₀ - Ln(y)`, `0 ≤ y ≤ H`. -/
theorem image_ptR : ptR θ t₁ '' Icc 0 (Hn θ t₁) =
    ebP θ t₁ '' Icc t₁ θ ∪ qP θ t₁ '' Icc t₁ (θ / 2) := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases le_or_gt y (qy θ t₁ (θ - t₁)) with h | h
    · obtain ⟨τ, hτ, he, hL⟩ := H.Ln_tail h1 h1' h2 ⟨hy.1, h⟩
      refine Or.inl ⟨θ - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, ?_⟩
      rw [ebP_eq H (by linarith [hτ.2]) (by linarith [hτ.1]), sub_sub_cancel, ptR, hL, he]
    · obtain ⟨κ, hκ, he, hL⟩ := H.Ln_core h1 h1' h2 ⟨h, hy.2⟩
      refine Or.inr ⟨θ - κ, ⟨by linarith [hκ.2], by linarith [hκ.1]⟩, ?_⟩
      rw [qP_eq, ptR, hL, ← he, H.qx_sym, H.qy_sym]
  · rintro (⟨s, hs, rfl⟩ | ⟨κ, hκ, rfl⟩)
    · have hτ : θ - s ∈ Icc 0 (θ - t₁) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact ⟨_, ey_mem H h1 h1' h2 hτ, by
        rw [ebP_eq H hs.1 hs.2, ptR, Ln_of_tail H h1 h1' h2 hτ]⟩
    · have hκ' : θ - κ ∈ Icc (θ / 2) (θ - t₁) := ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
      refine ⟨_, qy_mem H h1 h1' h2 hκ', ?_⟩
      have e1 := H.qx_sym (θ - κ)
      have e2 := H.qy_sym (θ - κ)
      rw [sub_sub_cancel] at e1 e2
      rw [qP_eq, ptR, Ln_of_core H h1 h1' h2 hκ', e1, e2]

/-- `Σ` is the union of its two branches. -/
theorem sigma_eq : sigma θ t₁ = ptL θ t₁ '' Icc 0 (Hn θ t₁) ∪ ptR θ t₁ '' Icc 0 (Hn θ t₁) := by
  have hsplit : Icc t₁ (θ - t₁) = Icc t₁ (θ / 2) ∪ Icc (θ / 2) (θ - t₁) :=
    (Icc_union_Icc_eq_Icc (by linarith [H.t1_lt]) (by linarith [H.t1_lt])).symm
  rw [image_ptL H h1 h1' h2, image_ptR H h1 h1' h2, sigma, hsplit, image_union]
  ext p
  simp only [mem_union]
  tauto

/-- **The slices of `Σ`** (the description of `N ∪ b°` used in `Valid3.sofa`): a point lies on
`Σ` iff its height `y` is in `[0, H]` and it is one of `(Ln(y), y)`, `(2x₀ - Ln(y), y)`. -/
theorem sigma_slice (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ sigma θ t₁ ↔ (0 ≤ p 1 ∧ p 1 ≤ Hn θ t₁) ∧
      (p 0 = Ln θ t₁ (p 1) ∨ p 0 = 2 * x0 θ t₁ - Ln θ t₁ (p 1)) := by
  rw [sigma_eq H h1 h1' h2]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨by simpa [ptL] using hy, Or.inl (by simp [ptL])⟩
    · exact ⟨by simpa [ptR] using hy, Or.inr (by simp [ptR])⟩
  · rintro ⟨hy, h | h⟩
    · refine Or.inl ⟨p 1, hy, ?_⟩
      rw [ptL, ← h]; exact (eq_vec2 p).symm
    · refine Or.inr ⟨p 1, hy, ?_⟩
      rw [ptR, ← h]; exact (eq_vec2 p).symm

theorem continuous_arc : Continuous (arc θ t₁) := by
  have hL := continuous_Lne H h1 h1' h2
  refine Continuous.if_le (continuous_pt hL continuous_id)
    (continuous_pt (continuous_const.sub (hL.comp (continuous_const.sub continuous_id)))
      (continuous_const.sub continuous_id)) continuous_id continuous_const fun s hs => ?_
  have hH : Lne θ t₁ (Hn θ t₁) = x0 θ t₁ := by
    rw [Lne_eq H ⟨(Hn_pos H h1 h1' h2).le, le_rfl⟩, H.Ln_top h1 h1' h2]
  rw [hs, show 2 * Hn θ t₁ - Hn θ t₁ = Hn θ t₁ by ring, hH]
  congr 1; ring

theorem arc_injOn : InjOn (arc θ t₁) (Icc 0 (2 * Hn θ t₁)) := by
  intro s hs s' hs' h
  have key : ∀ a b, a ∈ Icc 0 (2 * Hn θ t₁) → b ∈ Icc 0 (2 * Hn θ t₁) → a ≤ Hn θ t₁ →
      Hn θ t₁ < b → arc θ t₁ a ≠ arc θ t₁ b := fun a b ha hb hab hbb e => by
    rw [arc, arc, if_pos hab, if_neg (not_le.2 hbb), pt_eq_pt] at e
    have hy : a ∈ Ico 0 (Hn θ t₁) := ⟨ha.1, by linarith [e.2]⟩
    rw [← e.2, Lne_eq H ⟨hy.1, hy.2.le⟩] at e
    have := Ln_lt_x0 H h1 h1' h2 hy
    linarith [e.1]
  rcases le_or_gt s (Hn θ t₁) with h₁ | h₁ <;> rcases le_or_gt s' (Hn θ t₁) with h₂ | h₂
  · rw [arc, arc, if_pos h₁, if_pos h₂, pt_eq_pt] at h; exact h.2
  · exact absurd h (key s s' hs hs' h₁ h₂)
  · exact absurd h.symm (key s' s hs' hs h₂ h₁)
  · rw [arc, arc, if_neg (not_le.2 h₁), if_neg (not_le.2 h₂), pt_eq_pt] at h; linarith [h.2]

theorem image_arc : arc θ t₁ '' Icc 0 (2 * Hn θ t₁) = sigma θ t₁ := by
  have hHp := Hn_pos H h1 h1' h2
  rw [sigma_eq H h1 h1' h2]
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases le_or_gt s (Hn θ t₁) with h | h
    · refine Or.inl ⟨s, ⟨hs.1, h⟩, ?_⟩
      rw [arc, if_pos h, Lne_eq H ⟨hs.1, h⟩, ptL]
    · have hy : 2 * Hn θ t₁ - s ∈ Icc 0 (Hn θ t₁) := ⟨by linarith [hs.2], by linarith⟩
      exact Or.inr ⟨_, hy, by rw [arc, if_neg (not_le.2 h), Lne_eq H hy, ptR]⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨y, ⟨hy.1, by linarith [hy.2]⟩, by rw [arc, if_pos hy.2, Lne_eq H hy, ptL]⟩
    · refine ⟨2 * Hn θ t₁ - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
      rcases eq_or_lt_of_le hy.2 with e | hlt
      · subst e
        have hH : Lne θ t₁ (Hn θ t₁) = x0 θ t₁ := by
          rw [Lne_eq H ⟨hHp.le, le_rfl⟩, H.Ln_top h1 h1' h2]
        rw [arc, if_pos (by linarith), show 2 * Hn θ t₁ - Hn θ t₁ = Hn θ t₁ by ring, hH, ptR,
          H.Ln_top h1 h1' h2]
        congr 1; ring
      · rw [arc, if_neg (by linarith), sub_sub_cancel, Lne_eq H hy, ptR]

theorem arc_zero : arc θ t₁ 0 = edP θ t₁ 0 := by
  have hHp := Hn_pos H h1 h1' h2
  rw [arc, if_pos hHp.le, Lne_eq H ⟨le_rfl, hHp.le⟩, Ln_zero H h1 h1' h2,
    edP_eq H le_rfl H.psi_pos.le, ex, sin_zero, add_zero, H.ey_zero]

theorem arc_end : arc θ t₁ (2 * Hn θ t₁) = ebP θ t₁ θ := by
  have hHp := Hn_pos H h1 h1' h2
  rw [arc, if_neg (by linarith), sub_self, Lne_eq H ⟨le_rfl, hHp.le⟩, Ln_zero H h1 h1' h2,
    ebP_eq H (by linarith [H.t1_lt, H.θ_pos]) le_rfl, sub_self, ex, sin_zero,
    add_zero, H.ey_zero]

/-! ## The tails are disjoint -/

theorem ey_le {τ : ℝ} (hτ : τ ∈ Icc 0 (θ - t₁)) : ey θ t₁ τ ≤ qy θ t₁ (θ - t₁) := by
  have hy : ey θ t₁ τ ∈ Icc 0 (qy θ t₁ (θ - t₁)) := by
    rw [← H.image_ey h1 h1' h2]; exact mem_image_of_mem _ hτ
  exact hy.2

theorem ex_lt_x0 {τ : ℝ} (hτ : τ ∈ Icc 0 (θ - t₁)) : ex θ t₁ τ < x0 θ t₁ := by
  rw [← Ln_of_tail H h1 h1' h2 hτ]
  exact Ln_lt_x0 H h1 h1' h2 ⟨(ey_mem H h1 h1' h2 hτ).1,
    (ey_le H h1 h1' h2 hτ).trans_lt (qy_psi_lt_Hn H h1 h1' h2)⟩

/-- **The two tails are disjoint** ((N1)): the `D`-tail lies strictly left of `x₀`, the
`B`-tail strictly right. -/
theorem tails_disjoint : Disjoint (edP θ t₁ '' Icc 0 (θ - t₁)) (ebP θ t₁ '' Icc t₁ θ) := by
  rw [Set.disjoint_left]
  rintro p ⟨τ, hτ, rfl⟩ ⟨s, hs, e⟩
  have hτ' : θ - s ∈ Icc 0 (θ - t₁) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [edP_eq H hτ.1 hτ.2, ebP_eq H hs.1 hs.2, pt_eq_pt] at e
  have := ex_lt_x0 H h1 h1' h2 hτ
  have := ex_lt_x0 H h1 h1' h2 hτ'
  linarith [e.1]

/-! ## The hypotheses of Lemma 13.3.6 with `C = 1` -/

omit h1' h2 in
/-- `F > 0` on the open core (13.4.5, proof, "Signs and radii"). -/
theorem FF_pos {t : ℝ} (ht : t ∈ Ioo t₁ (θ - t₁)) : 0 < FF θ t₁ t := by
  rcases le_total (θ / 2) t with hm | hm
  · exact H.FF_right_pos h1 hm ht.2.le
  rw [H.FF_mid ht.1.le ht.2.le]
  set k := -(cos θ / sin θ)
  have hd : ∀ x, HasDerivAt (fun x => exp (k * x) * Fm θ t₁ x)
      (exp (k * x) * ((1 + Gm θ t₁ x) / (2 * sin θ))) x := by
    intro x
    have := ((((hasDerivAt_id x).const_mul k).exp).mul (H.hasDerivAt_Fm x))
    refine this.congr_deriv ?_
    simp only [id, mul_one, k]
    field_simp [H.sin_ne]
    ring
  have hmono := strictMonoOn_of_hasDerivAt hd (a := -hh θ t₁) (b := 0) fun x hx => by
    have := H.Gm_ge_half h1 hx.1.le hx.2.le
    have : 0 < 1 + Gm θ t₁ x := by linarith
    have := H.sin_pos
    positivity
  have hξ : -hh θ t₁ < t - θ / 2 := by unfold hh; linarith [ht.1]
  have := hmono ⟨le_rfl, by linarith [H.hh_pos]⟩ ⟨hξ.le, by linarith⟩ hξ
  have e0 : Fm θ t₁ (-hh θ t₁) = 0 := by rw [Fm, H.Am_neg_h, sub_self, zero_div]
  simp only [e0, mul_zero] at this
  exact pos_of_mul_pos_right this (exp_pos _).le

omit h1 h1' h2 in
/-- The table (13.3) for the three-phase datum agrees with the continuous radius `rho` on
`[0, ψ]`. -/
theorem rhoB_eq_rho {t : ℝ} (ht : t ∈ Icc 0 (θ - t₁)) :
    rhoB θ t₁ (θ - t₁) (threePhaseArm θ t₁) t = rho θ t₁ t := by
  unfold rhoB rho
  rcases lt_or_ge t t₁ with h | h
  · rw [if_pos h, if_pos h.le]
  · rw [if_neg (not_lt.2 h), if_pos ht.2]
    rcases eq_or_lt_of_le h with e | h'
    · rw [← e, if_pos le_rfl]
      change (1 + FF θ t₁ t₁) / 2 = 1 / 2
      rw [H.FF_t1]; norm_num
    · rw [if_neg (not_le.2 h')]; rfl

/-- **Lemma 13.3.6 for the three-phase datum, with `C = 1`.** -/
theorem rect (hT3 : T3 θ t₁) :
    let x₀ := FiveSofa.Q1 θ (threePhaseArm θ t₁) (θ / 2)
    let ℓ := ∫ t in (0 : ℝ)..θ, Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t * cos t
    0 < ℓ ∧
      (∀ t ∈ Icc t₁ (θ - t₁), FiveSofa.Q1 θ (threePhaseArm θ t₁) t ∈ Ioo (x₀ - ℓ) (x₀ + ℓ) ∧
        FiveSofa.Q2 θ (threePhaseArm θ t₁) t ∈ Ioo 0 1) ∧
      StrictMonoOn (FiveSofa.ED2 θ (threePhaseArm θ t₁)) (Icc 0 (θ - t₁)) ∧
      (∀ t ∈ Ioc 0 (θ - t₁), FiveSofa.ED1 θ (threePhaseArm θ t₁) t ∈ Ioo (x₀ - ℓ) x₀ ∧
        FiveSofa.ED2 θ (threePhaseArm θ t₁) t ∈ Ioo 0 1) ∧
      (∀ t, FiveSofa.EB1 θ (threePhaseArm θ t₁) (θ - t) =
          2 * x₀ - FiveSofa.ED1 θ (threePhaseArm θ t₁) t ∧
        FiveSofa.EB2 θ (threePhaseArm θ t₁) (θ - t) = FiveSofa.ED2 θ (threePhaseArm θ t₁) t) := by
  have hψ := H.t1_lt_sub
  refine H.balancedDatum.lemma_13_3_6 (C := 1) (fun t ht => ⟨FF_pos H h1 ht,
    FF_pos H h1 (t := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩) (fun t ht => ?_)
    (H.FF_lt_one h1 h1' h2 (by linarith [H.t1_lt]) (by linarith [H.t1_lt]))
    (Eventually.of_forall fun t ht => ?_) (Eventually.of_forall fun t ht => ?_)
    (by rw [one_mul]; exact hT3)
  · have := H.GG_le_FF h1 (t := θ - t) (by linarith [ht.2]) (by linarith [ht.1])
    rw [GG, sub_sub_cancel] at this
    exact this
  · rw [max_eq_left (by linarith [H.t1_lt])] at ht
    rw [rhoB_eq_rho H ⟨ht.1.le, ht.2.le⟩]
    exact ⟨H.rho_ge_half h1 h1' h2 ht.2.le, H.rho_lt_one h1 h1' h2 ht.2⟩
  · rw [rhoB_eq_rho H ⟨ht.1.le, ht.2.le⟩]
    exact H.rho_le_one h1 h1' h2 ht.2.le

/-! ## The rectangle clause of (N1) -/

/-- **`Σ` minus its ends lies in `(x₀ - ℓ, x₀ + ℓ) × (0, 1)`**, given the core and tail bounds
of Lemma 13.3.6. -/
theorem sigma_rect {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hcore : ∀ t ∈ Icc t₁ (θ - t₁), qx θ t₁ t ∈ Ioo (x0 θ t₁ - ℓ) (x0 θ t₁ + ℓ))
    (htail : ∀ t ∈ Ioc 0 (θ - t₁), ex θ t₁ t ∈ Ioo (x0 θ t₁ - ℓ) (x0 θ t₁)) :
    ∀ p ∈ sigma θ t₁, p ≠ edP θ t₁ 0 → p ≠ ebP θ t₁ θ →
      p 0 ∈ Ioo (x0 θ t₁ - ℓ) (x0 θ t₁ + ℓ) ∧ p 1 ∈ Ioo 0 1 := by
  have hLn : ∀ y ∈ Ioc 0 (Hn θ t₁), Ln θ t₁ y ∈ Ioo (x0 θ t₁ - ℓ) (x0 θ t₁ + ℓ) := by
    intro y hy
    rcases le_or_gt y (qy θ t₁ (θ - t₁)) with h | h
    · obtain ⟨τ, hτ, he, hL⟩ := H.Ln_tail h1 h1' h2 ⟨hy.1.le, h⟩
      have hτ0 : τ ≠ 0 := by rintro rfl; rw [H.ey_zero] at he; linarith [hy.1]
      have := htail τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτ0), hτ.2⟩
      rw [hL]; exact ⟨this.1, by linarith [this.2]⟩
    · obtain ⟨κ, hκ, he, hL⟩ := H.Ln_core h1 h1' h2 ⟨h, hy.2⟩
      rw [hL]; exact hcore κ ⟨by linarith [hκ.1, H.t1_lt], hκ.2⟩
  have hH1 := H.Hn_lt_one h1 h1' h2
  rw [← image_arc H h1 h1' h2]
  rintro p ⟨s, hs, rfl⟩ hp0 hpe
  have hs0 : s ≠ 0 := by rintro rfl; exact hp0 (arc_zero H h1 h1' h2)
  have hs2 : s ≠ 2 * Hn θ t₁ := by rintro rfl; exact hpe (arc_end H h1 h1' h2)
  rcases le_or_gt s (Hn θ t₁) with h | h
  · have hy : s ∈ Ioc 0 (Hn θ t₁) := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), h⟩
    rw [arc, if_pos h, Lne_eq H ⟨hy.1.le, h⟩, pt_zero, pt_one]
    exact ⟨hLn s hy, hy.1, by linarith⟩
  · have hlt := lt_of_le_of_ne hs.2 hs2
    have hy : 2 * Hn θ t₁ - s ∈ Ioc 0 (Hn θ t₁) := ⟨by linarith, by linarith⟩
    rw [arc, if_neg (not_le.2 h), Lne_eq H ⟨hy.1.le, hy.2⟩, pt_zero, pt_one]
    have := hLn _ hy
    exact ⟨⟨by linarith [this.2], by linarith [this.1]⟩, hy.1, by linarith [hy.2]⟩

/-! ## (N2) on `Σ` -/

omit h1 h1' h2 in
/-- The mirror `σ(x, y) = (2x₀ - x, y)` of a point that misses every open wedge also misses
every open wedge. -/
theorem not_wedge_refl {x y : ℝ}
    (h : ∀ t ∈ Icc 0 θ, ¬ FiveSofa.InWedge θ (threePhaseArm θ t₁) t x y) :
    ∀ t ∈ Icc 0 θ, ¬ FiveSofa.InWedge θ (threePhaseArm θ t₁) t (2 * x0 θ t₁ - x) y := by
  intro t ht hw
  have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  apply h (θ - t) ht'
  have ea := aW_reflect H.continuous_arm (θ := θ) (θ - t) x y
  have eb := bW_reflect H.continuous_arm (θ := θ) (θ - t) x y
  rw [sub_sub_cancel] at ea eb
  change aW θ (threePhaseArm θ t₁) t (2 * mid θ (threePhaseArm θ t₁) - x) y < -1 ∧
    bW θ (threePhaseArm θ t₁) t (2 * mid θ (threePhaseArm θ t₁) - x) y < -1 at hw
  rw [ea, eb] at hw
  exact ⟨hw.2, hw.1⟩

/-- **(N2)**: `Σ` misses every open wedge `W(t)`, `0 ≤ t ≤ θ`. -/
theorem sigma_not_wedge : ∀ p ∈ sigma θ t₁, ∀ t ∈ Icc 0 θ,
    ¬ FiveSofa.InWedge θ (threePhaseArm θ t₁) t (p 0) (p 1) := by
  rintro p ((⟨τ, hτ, rfl⟩ | ⟨κ, hκ, rfl⟩) | ⟨s, hs, rfl⟩) t ht
  · rw [edP_eq H hτ.1 hτ.2, pt_zero, pt_one]; exact H.not_wedge_ED h1 h1' h2 hτ ht
  · rw [qP_eq, pt_zero, pt_one]; exact H.not_wedge_q h1 h1' h2 hκ ht
  · have hτ : θ - s ∈ Icc 0 (θ - t₁) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [ebP_eq H hs.1 hs.2, pt_zero, pt_one]
    exact not_wedge_refl H (fun t ht => H.not_wedge_ED h1 h1' h2 hτ ht) t ht

/-! ## The area in the form `∫₀^θ ρ_β (1 + cos t) dt` -/

theorem integral_rhoBeta_area :
    ∫ t in (0 : ℝ)..θ, Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t * (1 + cos t) =
      ∫ t in (0 : ℝ)..(θ - t₁), rho θ t₁ t * (1 + cos t) := by
  have D := H.balancedDatum
  have hw : Continuous fun t : ℝ => 1 + cos t := by fun_prop
  have hψ0 := H.psi_pos.le
  have hψθ : θ - t₁ ≤ θ := by linarith [H.t1_pos]
  rw [D.integral_rhoBeta_mul, ← intervalIntegral.integral_add_adjacent_intervals (b := θ - t₁)
    (D.intervalIntegrable_rhoB_mul' hw ⟨le_rfl, H.θ_pos.le⟩ ⟨hψ0, hψθ⟩)
    (D.intervalIntegrable_rhoB_mul' hw ⟨hψ0, hψθ⟩ ⟨H.θ_pos.le, le_rfl⟩),
    D.integral_rhoB_tail, add_zero]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hψ0] at ht
  simp only [rhoB_eq_rho H ht]

end Hyp
/-! ## Theorem 13.4.5 -/

/-- **Theorem 13.4.5 (Three-phase validity)**, as printed. Let `π/2 < θ < π` and let
`t₁ ∈ (0, θ/2)` solve (13.11) (`ThreePhaseSpec θ t₁`). Assume (T1), (T2), (T3). Write
`f = threePhaseArm θ t₁`, `ψ = θ - t₁`, `ρ_β` for the radius of Definition 13.2.3
(`Ch13.rhoBeta`), `x₀ = q₁(θ/2)` and `ℓ = ∫₀^θ ρ_β cos`. Then:

1. `ρ_β ≥ 0`: in the form (13.13), `g' + (f + c g)/s ∈ [0, 1]` off the breaks `t₁`, `ψ`, and
   `0 ≤ ρ_β ≤ 1` there;
2. `ℓ > 0`;
3. (N1): `Σ = E_D([0, ψ]) ∪ q([t₁, θ - t₁]) ∪ E_B([t₁, θ])` is a simple arc from `E_D(0)` to
   `E_B(θ)` (a continuous injective image of an interval, traversing the `D`-tail, the reversed
   core and the `B`-tail), the tails are disjoint, and
   `Σ \ {E_D(0), E_B(θ)} ⊂ (x₀ - ℓ, x₀ + ℓ) × (0, 1)`;
4. (N2): `Σ` misses every open wedge `W(t)`, `0 ≤ t ≤ θ`;
5. the set `S = K \ (N ∪ b°)` of Definition 13.3.4 (`Valid3.sofa`) is a pattern-I moving sofa
   (compact, connected, in the strip, inside every hallway position `L_t(y(t))` with
   `y₂(0) = y₂(θ) = 1`, and a moving sofa of the specification along `pathOfArm θ f`), of area
   `∫₀^θ ρ_β (1 + cos t) dt`, which is the specification's `threePhaseArea θ t₁`.

No sign of `G(0)` is assumed. -/
theorem theorem_13_4_5_full {θ t₁ : ℝ} (hθ : π / 2 < θ) (hθ' : θ < π)
    (hs : ThreePhaseSpec θ t₁) (hT1 : T1 θ t₁) (hT2 : T2 θ t₁) (hT3 : T3 θ t₁) :
    -- `ρ_β ≥ 0`, in the form (13.13)
    (∀ r ∈ Ioo 0 θ, r ≠ t₁ → r ≠ θ - t₁ →
      ∃ g', HasDerivAt (fun t => threePhaseArm θ t₁ (θ - t)) g' r ∧
        0 ≤ g' + (threePhaseArm θ t₁ r + cos θ * threePhaseArm θ t₁ (θ - r)) / sin θ ∧
        g' + (threePhaseArm θ t₁ r + cos θ * threePhaseArm θ t₁ (θ - r)) / sin θ ≤ 1) ∧
    (∀ r ∈ Ioo 0 θ, r ≠ t₁ → r ≠ θ - t₁ →
      0 ≤ Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) r ∧
        Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) r ≤ 1) ∧
    -- `ℓ > 0`
    0 < ∫ t in (0 : ℝ)..θ, Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t * cos t ∧
    -- (N1): `Σ` is a simple arc from `E_D(0)` to `E_B(θ)`
    (∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ∃ L : ℝ, 0 < L ∧ ContinuousOn γ (Icc 0 L) ∧
      InjOn γ (Icc 0 L) ∧ γ '' Icc 0 L = sigma θ t₁ ∧ γ 0 = edP θ t₁ 0 ∧ γ L = ebP θ t₁ θ) ∧
    -- (N1): the tails are disjoint
    Disjoint (edP θ t₁ '' Icc 0 (θ - t₁)) (ebP θ t₁ '' Icc t₁ θ) ∧
    -- (N1): the rectangle
    (∀ p ∈ sigma θ t₁, p ≠ edP θ t₁ 0 → p ≠ ebP θ t₁ θ →
      p 0 ∈ Ioo (FiveSofa.Q1 θ (threePhaseArm θ t₁) (θ / 2) -
          ∫ t in (0 : ℝ)..θ, Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t * cos t)
        (FiveSofa.Q1 θ (threePhaseArm θ t₁) (θ / 2) +
          ∫ t in (0 : ℝ)..θ, Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t * cos t) ∧
      p 1 ∈ Ioo 0 1) ∧
    -- (N2)
    (∀ p ∈ sigma θ t₁, ∀ t ∈ Icc 0 θ,
      ¬ FiveSofa.InWedge θ (threePhaseArm θ t₁) t (p 0) (p 1)) ∧
    -- `S` is a pattern-I moving sofa
    ((sofa θ t₁).Nonempty ∧ IsCompact (sofa θ t₁) ∧ IsConnected (sofa θ t₁) ∧
      sofa θ t₁ ⊆ Sofa.Hstrip ∧
      ContinuousOn (outerCorner θ (threePhaseArm θ t₁)) (Icc 0 θ) ∧
      outerCorner θ (threePhaseArm θ t₁) 0 1 = 1 ∧ outerCorner θ (threePhaseArm θ t₁) θ 1 = 1 ∧
      (∀ t ∈ Icc 0 θ, sofa θ t₁ ⊆ Acute.hallAt θ t (outerCorner θ (threePhaseArm θ t₁) t)) ∧
      IsMovingSofa θ (sofa θ t₁) fun t =>
        (rotateTranslate ↑((t : ℝ) * θ : ℝ)
          (pathOfArm θ (threePhaseArm θ t₁) ((t : ℝ) * θ))).symm) ∧
    -- its area
    volume (sofa θ t₁) = ENNReal.ofReal
      (∫ t in (0 : ℝ)..θ, Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t * (1 + cos t)) ∧
    ∫ t in (0 : ℝ)..θ, Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t * (1 + cos t) =
      threePhaseArea θ t₁ := by
  have H : ThreeSofa.Hyp θ t₁ := ⟨hθ, hθ', hs⟩
  obtain ⟨h1, h1'⟩ := hT1
  have hW := H.one_sub_sin_psi_le_of_T3 h1 hT3
  obtain ⟨hℓ, hcore, -, htail, -⟩ := Hyp.rect H h1 h1' hT2 hT3
  have hx0 := Hyp.x0_eq H
  have hHp := Hyp.Hn_pos H h1 h1' hT2
  have harea := Hyp.integral_rhoBeta_area H h1 h1' hT2
  refine ⟨?_, ?_, hℓ, ⟨arc θ t₁, 2 * Hn θ t₁, by linarith, (Hyp.continuous_arc H h1 h1' hT2).continuousOn,
    Hyp.arc_injOn H h1 h1' hT2, Hyp.image_arc H h1 h1' hT2, Hyp.arc_zero H h1 h1' hT2,
    Hyp.arc_end H h1 h1' hT2⟩, Hyp.tails_disjoint H h1 h1' hT2, ?_,
    Hyp.sigma_not_wedge H h1 h1' hT2, Hyp.patternI H h1 h1' hT2 hW, ?_, ?_⟩
  · intro r hr hr1 hr2
    rcases lt_or_gt_of_ne hr1 with hlt | hgt
    · obtain ⟨g', hg, he⟩ := H.rhoβ_I hlt
      exact ⟨g', hg, by rw [he]; norm_num, by rw [he]; norm_num⟩
    rcases lt_or_gt_of_ne hr2 with hlt' | hgt'
    · obtain ⟨g', hg, he⟩ := H.rhoβ_mid hgt hlt'
      have hm := H.rho_mem h1 h1' hT2 hlt'.le
      exact ⟨g', hg, by rw [he]; linarith [hm.1], by rw [he]; exact hm.2⟩
    · obtain ⟨g', hg, he⟩ := H.rhoβ_V hgt'
      exact ⟨g', hg, by rw [he], by rw [he]; norm_num⟩
  · intro r hr hr1 hr2
    rw [H.rhoBeta_eq hr hr1 hr2]
    rcases le_or_gt r (θ - t₁) with h | h
    · rw [Hyp.rhoB_eq_rho H ⟨hr.1.le, h⟩]
      have hm := H.rho_mem h1 h1' hT2 h
      exact ⟨by linarith [hm.1], hm.2⟩
    · rw [H.balancedDatum.rhoB_V h]; norm_num
  · rw [hx0]
    refine Hyp.sigma_rect H h1 h1' hT2 hℓ (fun t ht => ?_) (fun t ht => ?_)
    · have := (hcore t ht).1
      rw [hx0] at this
      exact this
    · have := (htail t ht).1
      rw [hx0, Hyp.ED1_eq H ht.1.le ht.2] at this
      exact this
  · rw [harea]; exact Hyp.volume_sofa H h1 h1' hT2 hW
  · rw [harea, H.threePhaseArea_eq]

end AngledSofa.ThreeSofa.Valid3
