import SofaProof.Obtuse.PartialII.Extend
import SofaProof.Obtuse.PartialII.Result
import SofaProof.Teardrop.Contact

/-!
# Lemma 18.2.2(c): extending a partial turn until four sides are touched

`lem1822c_of (h1700 : Thm1700) : Lem1822c`. The proof follows the paper, in the frame of `S_ω`
(Lemma 18.2.2(a) is not needed).

Let `S ∈ S_ω` be nonempty, `θ − π < ω < 0`. At the two ends of the turn `[ω, 0]` the widths in
the directions `u_β(0)` (the strip `P`) and `u_α(ω)` (the exit strip) are at most one. By
Lemma 3.3.2 (`lem332_widths`) and the strip lemma, `S` fits the hallway at every time of an
extended turn `[ω − d₁, d₀]` of length at most `γ`, and either the length is `γ` or both new end
widths equal one. The rigid motion `g = rotateTranslate (−d₀) p₀` turns `[ω − d₁, d₀]` into
`[ω', 0]`, `ω' = ω − d₀ − d₁`, and `p₀` moves the image into `P`.

* If `ω' > θ − π`, then `g(S)` is a full set of `S_{ω'}`.
* If `ω' = θ − π`, then `g(S) ∈ S_II`, so `|S| ≤ T(θ)` by Theorem 17.0.1. In the case of
  equality `g(S)` is a translate of the teardrop, whose horizontal edges give points with
  differences `(ℓ, ±1)`, `ℓ > 0` (`teardrop_pairs`). One extension has positive length, and the
  width bound it carries, in a direction `(sin δ, ±cos δ)` with small `δ > 0`, contradicts
  `ℓ sin δ + cos δ > 1`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

/-- The teardrop has points with differences `(ℓ, 1)` and `(ℓ, −1)`, `ℓ = s ϱ_A(0) > 0`: the ends
of its horizontal edges, `A(γ) − q(γ)` and `C(0) − q(0)` (Lemmas 14.1.7 and 14.2.3). -/
theorem teardrop_pairs {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) :
    ∃ ℓ > 0, ∃ P ∈ teardrop θ, ∃ Q ∈ teardrop θ, ∃ P' ∈ teardrop θ, ∃ Q' ∈ teardrop θ,
      P - Q = !₂[ℓ, 1] ∧ P' - Q' = !₂[ℓ, -1] := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hγ : π - θ ∈ Icc 0 (π - θ) := ⟨by linarith, le_rfl⟩
  have h0' : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, by linarith⟩
  refine ⟨sin θ * Teardrop.ρA θ 0, h.edge_length.2.2,
    Teardrop.A θ (π - θ), subset_convexHull ℝ _ (Or.inl (Or.inl ⟨_, hγ, rfl⟩)),
    Teardrop.q θ (π - θ), subset_convexHull ℝ _ (Or.inr ⟨_, hγ, rfl⟩),
    Teardrop.C θ 0, subset_convexHull ℝ _ (Or.inl (Or.inr ⟨_, h0', rfl⟩)),
    Teardrop.q θ 0, subset_convexHull ℝ _ (Or.inr ⟨_, h0', rfl⟩), ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [Teardrop.A_eq, Teardrop.q_eq, h.Ax_end, h.qx_end]
    · simp [Teardrop.A_eq, Teardrop.q_eq, h.Ay_end, h.qy_end]; norm_num
  · ext i
    fin_cases i
    · simp [Teardrop.C_eq, Teardrop.q_eq, h.Cx_zero, Teardrop.qx_zero]
    · simp [Teardrop.C_eq, Teardrop.q_eq, h.Cy_zero, Teardrop.qy_zero]; norm_num

/-- A small angle `δ ∈ (0, d]` with `ℓ sin δ + cos δ > 1`. -/
theorem exists_small_angle {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) :
    ∃ δ, 0 < δ ∧ δ ≤ d ∧ 1 < ℓ * sin δ + cos δ := by
  have hpi := pi_gt_three
  set δ := min d (min ℓ 1) / 2 with hδ
  have hm : 0 < min d (min ℓ 1) := lt_min hd (lt_min hℓ one_pos)
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδd : δ ≤ d := by rw [hδ]; linarith [min_le_left d (min ℓ 1)]
  have hδℓ : δ ≤ ℓ / 2 := by
    rw [hδ]; linarith [min_le_right d (min ℓ 1), min_le_left ℓ 1]
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ]; linarith [min_le_right d (min ℓ 1), min_le_right ℓ 1]
  refine ⟨δ, hδ0, hδd, ?_⟩
  have hs := mul_le_sin hδ0.le (by linarith)
  have hc := one_sub_sq_div_two_le_cos (x := δ)
  have h2 : 2 / π * δ * ℓ ≤ sin δ * ℓ := mul_le_mul_of_nonneg_right hs hℓ.le
  have h3 : δ ^ 2 / 2 < 2 / π * δ * ℓ := by
    have e : 2 / π * δ * ℓ = δ * (2 * ℓ / π) := by ring
    rw [e, show δ ^ 2 / 2 = δ * (δ / 2) by ring]
    apply mul_lt_mul_of_pos_left _ hδ0
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [pi_le_four]
  nlinarith

/-- `⟪(ℓ, 1), u_β(−δ)⟫ = ℓ sin δ + cos δ`. -/
theorem inner_pair_be (ℓ δ : ℝ) : ⟪(!₂[ℓ, 1] : ℝ²), u (be (-δ))⟫ = ℓ * sin δ + cos δ := by
  rw [inner_eq, be, show -δ + π / 2 = π / 2 - δ by ring]
  simp [cos_pi_div_two_sub, sin_pi_div_two_sub]

/-- `⟪(ℓ, −1), u(δ − π/2)⟫ = ℓ sin δ + cos δ`. -/
theorem inner_pair_al (ℓ δ : ℝ) :
    ⟪(!₂[ℓ, -1] : ℝ²), u (δ - π / 2)⟫ = ℓ * sin δ + cos δ := by
  rw [inner_eq]
  simp [cos_sub_pi_div_two, sin_sub_pi_div_two]

/-- **Lemma 18.2.2(c)** (extending a turn until four sides are touched), from Theorem 17.0.1. -/
theorem lem1822c_of (h1700 : Thm1700) : Lem1822c := by
  intro θ h0 h1 ω hω0 hω1 S hS hne
  obtain ⟨⟨hSc, hSP, hfit⟩, h, hh⟩ := hS
  have hpi := pi_pos
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) h1).ne'
  rw [uIcc_of_ge hω1.le] at hfit
  -- the widths at the two ends of the turn
  have hw0 : width S (be 0) ≤ 1 := by
    rw [width_le_one_iff hSc hne]
    intro p hp q hq
    rw [show be 0 = π / 2 by simp [be], inner_u_pi_div_two]
    have h1' := hSP hp
    have h2' := hSP hq
    simp only [Hstrip, mem_ofPred_eq] at h1' h2'
    simp only [PiLp.sub_apply]
    linarith
  have hw1 : width S (al θ ω) ≤ 1 := by
    rw [width_le_one_iff hSc hne]
    intro p hp q hq
    have h1' := hh hp
    have h2' := hh hq
    simp only [exitStrip, mem_ofPred_eq] at h1' h2'
    rw [inner_sub_left]
    linarith
  have hcw := continuous_width hSc hne
  obtain ⟨d₀, d₁, hd₀, hd₁, hlen, hext₀, hext₁, hcase⟩ :=
    lem332_widths (w₀ := fun t => width S (be t)) (w₁ := fun t => width S (al θ t))
      (hcw.comp (continuous_id.add continuous_const))
      (hcw.comp (continuous_id.add continuous_const)) (a := ω) (b := 0) (L := π - θ)
      (by linarith) hw0 hw1
  simp only [zero_add, zero_sub] at hext₀ hlen hcase
  -- `S` fits the hallway at every time of `[ω − d₁, d₀]`
  have hfit' : ∀ t ∈ Icc (ω - d₁) d₀, ∃ y, S ⊆ hallAt θ t y := by
    intro t ht
    by_cases ht1 : t < ω
    · exact ⟨_, subset_hallAt_of_width_al hsθ hSc hne (hext₁ t ⟨ht.1, ht1.le⟩)⟩
    by_cases ht2 : 0 < t
    · exact ⟨_, subset_hallAt_of_width_be hsθ hSc hne (hext₀ t ⟨ht2.le, ht.2⟩)⟩
    · exact hfit t ⟨not_lt.1 ht1, not_lt.1 ht2⟩
  -- the rigid motion
  set M := supportFn S (be d₀) with hM
  set p₀ : ℝ² := (1 - M) • u (be d₀) with hp₀d
  set g : E(2) := rotateTranslate ((-d₀ : ℝ) : Real.Angle) p₀ with hg
  have hgu : ∀ x φ, ⟪g x, u φ⟫ = ⟪x, u (φ + d₀)⟫ + ⟪p₀, u (φ + d₀)⟫ := by
    intro x φ; rw [hg, inner_rotateTranslate_u, inner_add_left, sub_neg_eq_add]
  have hgsub : ∀ x z φ, ⟪g x - g z, u φ⟫ = ⟪x - z, u (φ + d₀)⟫ := by
    intro x z φ; rw [hg, inner_rotateTranslate_sub, sub_neg_eq_add]
  have hp₀ : ⟪p₀, u (be d₀)⟫ = 1 - M := by
    rw [hp₀d, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_u]; ring
  have hg1 : ∀ x, (g x) 1 = ⟪x, u (be d₀)⟫ + (1 - M) := by
    intro x
    rw [← inner_u_pi_div_two, hgu, show π / 2 + d₀ = be d₀ by simp [be]; ring, hp₀]
  have hwd₀ : width S (be d₀) ≤ 1 := hext₀ d₀ ⟨hd₀, le_rfl⟩
  have hgP : g '' S ⊆ Hstrip := by
    rintro _ ⟨x, hx, rfl⟩
    have e1 := le_supportFn hSc hx (be d₀)
    have e2 := sub_le_of_width_le hSc hne hwd₀ hx
    simp only [Hstrip, mem_ofPred_eq, hg1]
    constructor <;> linarith
  have hgfit : ∀ τ ∈ Icc (ω - d₀ - d₁) 0, ∃ y, g '' S ⊆ hallAt θ τ y := by
    intro τ hτ
    obtain ⟨y, hy⟩ := hfit' (τ + d₀) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    refine ⟨g y, ?_⟩
    have := image_mono (f := g) hy
    rw [hg, rotateTranslate_image_hallAt, show τ + d₀ + -d₀ = τ by ring] at this
    exact this
  have hgc : IsCompact (g '' S) := hSc.image g.continuous
  have hD : 0 < ω - (θ - π) := by linarith
  by_cases hT : -ω + d₀ + d₁ = π - θ
  · -- the extended turn is a full pattern-II turn
    left
    have hII : g '' S ∈ classII θ := by
      refine ⟨hgc, hgP, fun τ hτ => hgfit τ ⟨by linarith [hτ.1], hτ.2⟩⟩
    obtain ⟨-, hbound⟩ := h1700 θ h0 h1
    obtain ⟨hle, heq⟩ := hbound _ hII
    rw [← volume_image_E2 g S]
    refine lt_of_le_of_ne hle fun he => ?_
    obtain ⟨x₀, hx₀⟩ := heq he
    obtain ⟨ℓ, hℓ, P, hP, Q, hQ, P', hP', Q', hQ', hPQ, hPQ'⟩ := teardrop_pairs h0 h1
    have hmem : ∀ Z ∈ teardrop θ, ∃ z ∈ S, g z = Z + !₂[x₀, 1 / 2] := by
      intro Z hZ
      have : Z + !₂[x₀, 1 / 2] ∈ g '' S := by rw [hx₀]; exact ⟨Z, hZ, rfl⟩
      obtain ⟨z, hz, hz'⟩ := this
      exact ⟨z, hz, hz'⟩
    obtain ⟨p, hp, hpg⟩ := hmem P hP
    obtain ⟨q, hq, hqg⟩ := hmem Q hQ
    obtain ⟨p', hp', hpg'⟩ := hmem P' hP'
    obtain ⟨q', hq', hqg'⟩ := hmem Q' hQ'
    rcases (lt_or_eq_of_le hd₀) with hd₀p | hd₀z
    · -- the extension past time `0` has positive length
      obtain ⟨δ, hδ0, hδd, hδ⟩ := exists_small_angle hℓ hd₀p
      have hw := (width_le_one_iff hSc hne _).1 (hext₀ (d₀ - δ) ⟨by linarith, by linarith⟩)
        p hp q hq
      have e := hgsub p q (be (-δ))
      rw [hpg, hqg, show P + !₂[x₀, 1 / 2] - (Q + !₂[x₀, 1 / 2]) = P - Q by abel, hPQ,
        inner_pair_be, show be (-δ) + d₀ = be (d₀ - δ) by simp only [be]; ring] at e
      linarith
    · -- the extension before time `ω` has positive length
      have hd₁p : 0 < d₁ := by rw [← hd₀z] at hT; linarith
      obtain ⟨δ, hδ0, hδd, hδ⟩ := exists_small_angle hℓ hd₁p
      have hw := (width_le_one_iff hSc hne _).1
        (hext₁ (ω - d₁ + δ) ⟨by linarith, by linarith⟩) p' hp' q' hq'
      have e := hgsub p' q' (δ - π / 2)
      rw [hpg', hqg', show P' + !₂[x₀, 1 / 2] - (Q' + !₂[x₀, 1 / 2]) = P' - Q' by abel, hPQ',
        inner_pair_al, show δ - π / 2 + d₀ = al θ (ω - d₁ + δ) by simp only [al]; linarith]
        at e
      linarith
  · -- both new end widths equal one: a full set of `S_{ω'}`
    right
    obtain ⟨hW₀, hW₁⟩ := hcase.resolve_left hT
    have hω' : θ - π < ω - d₀ - d₁ := by
      rcases hlen.lt_or_eq with h' | h'
      · linarith
      · exact absurd h' hT
    refine ⟨ω - d₀ - d₁, hω', by linarith, g, ?_, ?_⟩
    · refine ⟨⟨hgc, hgP, ?_⟩, ?_⟩
      · rw [uIcc_of_ge (by linarith)]
        exact hgfit
      · refine ⟨supportFn S (al θ (ω - d₁)) + ⟪p₀, u (al θ (ω - d₁))⟫, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have e1 := le_supportFn hSc hx (al θ (ω - d₁))
        have e2 := sub_le_of_width_le hSc hne (le_of_eq hW₁) hx
        simp only [exitStrip, mem_ofPred_eq]
        rw [hgu, show al θ (ω - d₀ - d₁) + d₀ = al θ (ω - d₁) by simp only [al]; ring]
        constructor <;> linarith
    · refine ⟨?_, ?_, supportFn S (al θ (ω - d₁)) + ⟪p₀, u (al θ (ω - d₁))⟫, ?_, ?_, ?_⟩
      · obtain ⟨x, hx, hx'⟩ := exists_eq_sub_one_of_width_eq hSc hne hW₀
        exact ⟨g x, ⟨x, hx, rfl⟩, by rw [hg1, hx']; ring⟩
      · obtain ⟨x, hx, hx'⟩ := exists_supportFn_eq hSc hne (be d₀)
        exact ⟨g x, ⟨x, hx, rfl⟩, by rw [hg1, hx']; ring⟩
      · rintro _ ⟨x, hx, rfl⟩
        have e1 := le_supportFn hSc hx (al θ (ω - d₁))
        have e2 := sub_le_of_width_le hSc hne (le_of_eq hW₁) hx
        simp only [exitStrip, mem_ofPred_eq]
        rw [hgu, show al θ (ω - d₀ - d₁) + d₀ = al θ (ω - d₁) by simp only [al]; ring]
        constructor <;> linarith
      · obtain ⟨x, hx, hx'⟩ := exists_supportFn_eq hSc hne (al θ (ω - d₁))
        refine ⟨g x, ⟨x, hx, rfl⟩, ?_⟩
        rw [hgu, show al θ (ω - d₀ - d₁) + d₀ = al θ (ω - d₁) by simp only [al]; ring, hx']
      · obtain ⟨x, hx, hx'⟩ := exists_eq_sub_one_of_width_eq hSc hne hW₁
        refine ⟨g x, ⟨x, hx, rfl⟩, ?_⟩
        rw [hgu, show al θ (ω - d₀ - d₁) + d₀ = al θ (ω - d₁) by simp only [al]; ring, hx']
        ring

end AngledSofa.Obtuse
