import SofaProof.Obtuse.PartialII.Lem1822
import SofaProof.Obtuse.PartialII.KappaCap
import SofaProof.Paper.Ch17_T1701

/-!
# Lemma 18.2.2 (Reduction), parts (b) and (c) as printed

Printed:
"(a) Let `θ − π < ω < 0`, `ε = ω − θ + π` and `κ = γ − ε`. A compact set `S` belongs to `S_ω`
if and only if `ϱ S − (0, 1/2) ∈ U_κ`.
(b) If a compact set has width at most 1 in the direction `e₁(t)` or in the direction `e₂(t)`,
it lies in `L(t, q)` for some `q`.
(c) Let `0 < κ < γ` and let `S ∈ U_κ` be nonempty. Then there are a `κ′ ∈ [κ, γ]` and a
congruent copy `S′` of `S` with `S′ ∈ U_κ′`, such that either `κ′ < γ` and `S′` is full, or
`κ′ = γ`. In the second case `|S| < T(θ)`."

(a) is `mem_classOmega_iff` (with `isFullOmega_iff` for fullness), `KappaCap.lean`.

Here:

* `lem1822b_printed`: (b) in the frame of Chapter 18 (the hallway `L(t, q)` = `LII θ t q`, the
  directions `e₁(t) = u(π/2 − γ + t)` and `e₂(t) = u(t − π/2)`), for every compact set (no
  nonemptiness hypothesis), for `0 < θ < π`.
* `lem1822c_omega_strong`: Lemma 18.2.2(c) in the frame of `S_ω`, as `lem1822c_of`, but with the
  congruent copy in `S_II` kept in the case where the extended turn is a full pattern-II turn.
  The proof is that of `lem1822c_of` (repeated, since the copy is internal to it), with
  Theorem 17.0.1 supplied by `thm1700_proved`.
* `mem_classII_iff_redE`: `S ∈ S_II` iff `ϱ(S − (0, 1/2)) ∈ U_γ` (the remark after
  Definition 18.2.1: `U_γ` consists of the sets of pattern II).
* `lem1822c_printed`: (c) as printed, in the frame `U_κ` (Definition 18.2.1, `classU`,
  `IsFullU`), for `π/2 < θ < π`, with the congruent copy `g '' S`, `g ∈ E(2)`, in both cases.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

namespace L1822P

/-- **Lemma 18.2.2(b)**, as printed, in the frame of Chapter 18 (`0 < θ < π`): a compact set
`S` of width at most one in the direction `e₁(t) = u(π/2 − γ + t)` or in the direction
`e₂(t) = u(t − π/2)` lies in `L(t, q)` for some `q`. -/
theorem lem1822b_printed {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) (t : ℝ) {S : Set ℝ²}
    (hS : IsCompact S)
    (hw : width S (π / 2 - (π - θ) + t) ≤ 1 ∨ width S (t - π / 2) ≤ 1) :
    ∃ q, S ⊆ LII θ t q := by
  rcases S.eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, by rw [hemp]; exact empty_subset _⟩
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hc : 1 + cos θ ≠ 0 := (one_add_cos_pos h0.le h1).ne'
  have hb1 := bddAbove_inner_of_isCompact hS (e1 θ t)
  have hb2 := bddAbove_inner_of_isCompact hS (e2 t)
  refine ⟨qII S θ t, fun z hz => ?_⟩
  rw [mem_LII_iff, inner_sub_left, inner_sub_left, inner_qII_e1 hs hc, inner_qII_e2 hs hc]
  have hA := le_dataA hb1 hz
  have hB := le_dataB hb2 hz
  rcases hw with hw | hw
  · have hw' := (width_le_one_iff hS hne _).1 hw
    have hlo : dataA S θ t ≤ ⟪z, e1 θ t⟫ + 1 := by
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨w, hw2, rfl⟩
      have := hw' w hw2 z hz
      rw [inner_sub_left] at this
      simp only [e1] at this ⊢
      linarith
    refine ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · have hw' := (width_le_one_iff hS hne _).1 hw
    have hlo : dataB S t ≤ ⟪z, e2 t⟫ + 1 := by
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨w, hw2, rfl⟩
      have := hw' w hw2 z hz
      rw [inner_sub_left] at this
      simp only [e2] at this ⊢
      linarith
    refine ⟨by linarith, by linarith, Or.inr (by linarith)⟩

/-- **Lemma 18.2.2(c)** in the frame of `S_ω` (`π/2 < θ < π`, `θ − π < ω < 0`), keeping the
congruent copy in both cases: for nonempty `S ∈ S_ω`, either a congruent copy `g(S)` lies in
`S_II` (the extended turn is a full pattern-II turn) and `|S| < T(θ)`, or a congruent copy of
`S` is a full set of `S_ω'` for some `θ − π < ω' ≤ ω`. -/
theorem lem1822c_omega_strong : ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ω : ℝ, θ - π < ω → ω < 0 →
    ∀ S ∈ classOmega θ ω, S.Nonempty →
      (∃ g : E(2), g '' S ∈ classII θ ∧ volume S < ENNReal.ofReal (Tarea θ)) ∨
      ∃ ω' : ℝ, θ - π < ω' ∧ ω' ≤ ω ∧
        ∃ g : E(2), g '' S ∈ classOmega θ ω' ∧ IsFullOmega θ ω' (g '' S) := by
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
    refine ⟨g, hII, ?_⟩
    obtain ⟨-, hbound⟩ := thm1700_proved θ h0 h1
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

/-- `S ∈ S_II` iff `ϱ(S − (0, 1/2)) ∈ U_γ` (`0 ≤ θ < π`; the remark after Definition 18.2.1,
with Lemma 18.2.2(a) at `ω = θ − π`: for `κ = γ` the strip condition is implied by `S ⊆ H`). -/
theorem mem_classII_iff_redE {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π) (S : Set ℝ²) :
    S ∈ classII θ ↔ redE '' S ∈ classU θ (π - θ) := by
  have hω : θ - π < 0 := by linarith
  rw [show π - θ = -(θ - π) by ring, ← mem_classOmega_iff h0 h1 hω]
  have hal : al θ (θ - π) = -(π / 2) := by simp only [al]; ring
  have hu : ∀ p : ℝ², ⟪p, u (al θ (θ - π))⟫ = -p 1 := by
    intro p; rw [hal, inner_eq]; simp [cos_neg, sin_neg]
  simp only [classII, classOmega, uIcc_of_ge hω.le]
  constructor
  · intro hS
    refine ⟨hS, 0, fun p hp => ?_⟩
    have := hS.2.1 hp
    simp only [Hstrip, mem_ofPred_eq] at this
    simp only [exitStrip, mem_ofPred_eq, hu]
    constructor <;> linarith
  · exact fun h => h.1

/-- **Lemma 18.2.2(c) (Reduction)**, as printed, in the frame of Definition 18.2.1
(`π/2 < θ < π`): let `0 < κ < γ` and let `S ∈ U_κ` be nonempty. Then there are a
`κ′ ∈ [κ, γ]` and a congruent copy `S′ = g(S)` (`g ∈ E(2)`) with `S′ ∈ U_κ′`, such that either
`κ′ < γ` and `S′` is full, or `κ′ = γ`; in the second case `|S| < T(θ)`. -/
theorem lem1822c_printed {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ1 : κ < π - θ) {S : Set ℝ²} (hS : S ∈ classU θ κ) (hne : S.Nonempty) :
    ∃ κ' ∈ Icc κ (π - θ), ∃ g : E(2), g '' S ∈ classU θ κ' ∧
      ((κ' < π - θ ∧ IsFullU θ κ' (g '' S)) ∨
        (κ' = π - θ ∧ volume S < ENNReal.ofReal (Tarea θ))) := by
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  set S₀ := redE.symm '' S with hS₀
  have hback : redE '' S₀ = S := by
    rw [hS₀, ← image_comp]
    simp
  have hS₀Ω : S₀ ∈ classOmega θ (-κ) := by
    rw [mem_classOmega_iff hθ0 h1 (by linarith), neg_neg, hback]; exact hS
  have hne₀ : S₀.Nonempty := hne.image _
  have hvol : volume S₀ = volume S := volume_image_E2 _ _
  -- the congruence `x ↦ ϱ(g(ϱ⁻¹ x))`, conjugated by the reduction
  have hconj : ∀ g : E(2), redE '' (g '' S₀) = (redE.symm.trans (g.trans redE)) '' S := by
    intro g
    rw [hS₀, ← image_comp, ← image_comp]
    rfl
  rcases lem1822c_omega_strong θ h0 h1 (-κ) (by linarith) (by linarith) S₀ hS₀Ω hne₀ with
    ⟨g, hII, hlt⟩ | ⟨ω', hω'0, hω'1, g, hgΩ, hgF⟩
  · refine ⟨π - θ, ⟨hκ1.le, le_rfl⟩, redE.symm.trans (g.trans redE), ?_, Or.inr ⟨rfl, ?_⟩⟩
    · rw [← hconj]; exact (mem_classII_iff_redE hθ0 h1 _).1 hII
    · rwa [← hvol]
  · refine ⟨-ω', ⟨by linarith, by linarith⟩, redE.symm.trans (g.trans redE), ?_,
      Or.inl ⟨by linarith, ?_⟩⟩
    · rw [← hconj]; exact (mem_classOmega_iff hθ0 h1 (by linarith) _).1 hgΩ
    · rw [← hconj]; exact (isFullOmega_iff θ ω' _).1 hgF

end L1822P

end AngledSofa.Obtuse
