import SofaProof.Paper.Ch06_L623
import SofaProof.Acute.CapMirror
import Sofa.QMax
import Sofa.VertexOrder

/-!
# Lemma 5.3.2, as printed

**Lemma 5.3.2.** Let `K` be an ω-cap.
(a) `K` is closed downward inside `Υ`: if `p ∈ K`, `λ ≥ 0` and `p − (0, λ) ∈ Υ`, then
    `p − (0, λ) ∈ K`. In particular `h_K(3π/2) = 0`.
(b) If `ω < θ`, then `C ∈ K` and `O ∈ K`. The edge `e_K(3π/2)` contains `[O, (tan(ε/2), 0)]`
    and the edge on `ℓ_ε` contains `[O, R(tan(ε/2), 0)]`; in particular `h_K(3π/2 − ε) = 0`.
(c) `σ_K` is concentrated on `N = J ∪ {3π/2} ∪ {3π/2 − ε}` (just `J ∪ {3π/2}` if `ω = θ`).
(d) Let `V_R = v⁺_K(3π/2)` and `V_L = v⁻_K(3π/2 − ε)`. These are the right and left ends of the
    lower boundary, on the same floor for a full turn and on different floors for a partial
    turn. Then `V_R = v⁻_K(α(0)) = c⁻_α(0)`, `V_L = v⁺_K(β(ω)) = c⁺_β(ω)`.

## Conventions

* The standing range of Chapter 5: `Setup θ ω` (`0 < ω ≤ θ ≤ π/2`); `ε = θ − ω`. An ω-cap is
  `IsCapθ θ ω K` (Definition 5.3.1; `isCapθ_iff` shows it is the printed definition).
* `Υ = fanθ θ ω`, `C = topC θ ω = (tan(ε/2), 1)`, `O = 0`, `R = mirrorθ θ ω`, `e_K(φ) = edge K φ`.
  The line `ℓ_ε = ℓ(π/2 − ε, 0)` carries the edge with outer normal `u_{3π/2 − ε} = −n_ε`, so
  "the edge on `ℓ_ε`" is `edge K (3π/2 − ε)`.
* `N` is `capN θ ω = J ∪ {α(ω) + π, 3π/2}`, with `α(ω) + π = 3π/2 − ε`. On the circle it is the
  `2π`-periodic set `lem623_per (capN θ ω)`; `σ_K` is sofa-formal's `sigmaK K` (the periodic lift
  of the surface area measure, Proposition 2.3.2), and "concentrated on `N`" reads
  `sigmaK K Nᶜ = 0`.
* `v⁺_K = vtxP K`, `v⁻_K = vtxM K`, and `c^±_α(t) = v^±_K(α(t))`, `c^±_β(t) = v^±_K(β(t))` by
  definition (Definition 5.3.1), so the last equalities of (d) are notation.
* In (d) we also identify `V_R` with the corner `cornerR θ K = (a(0)/sin θ, 0)` of
  `Acute/CapNiche.lean`. The descriptive sentence about the floors is not formalized beyond
  this: `V_R` is on the floor `y = 0` (`lem532d`).

## Main statements

`lem532a`, `lem532b`, `lem532c`, `lem532d`, and `lem532_full`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²}

theorem lem532_inner_vec_u (x y φ : ℝ) : ⟪(!₂[x, y] : ℝ²), u φ⟫ = x * cos φ + y * sin φ := by
  rw [inner_eq]; simp

/-- A linear functional constant at the two ends of a segment is constant on it. -/
theorem lem532_inner_segment {a b w p : ℝ²} {c : ℝ} (ha : ⟪a, w⟫ = c) (hb : ⟪b, w⟫ = c)
    (hp : p ∈ segment ℝ a b) : ⟪p, w⟫ = c := by
  obtain ⟨s, r, -, -, hsr, rfl⟩ := hp
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ha, hb, ← add_mul, hsr,
    one_mul]

/-! ## (a) -/

/-- **Lemma 5.3.2(a)**: an ω-cap is closed downward inside `Υ`; and `h_K(3π/2) = 0`. -/
theorem lem532a (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    (∀ p ∈ K, ∀ l : ℝ, 0 ≤ l → p - !₂[0, l] ∈ fanθ θ ω → p - !₂[0, l] ∈ K) ∧
      supportFn K (3 * π / 2) = 0 := by
  refine ⟨fun p hp l hl hΥ => ?_, hK.supp_floor⟩
  obtain ⟨-, hKc, -, hsub, -, -, heq⟩ := (isCapθ_iff hs).1 hK
  have hcε : 0 ≤ cos (θ - ω) := cos_nonneg_of_mem_Icc
    ⟨by linarith [hs.ω_le, pi_pos], by linarith [hs.ω_pos, hs.θ_le]⟩
  have hpP := hsub hp
  rw [mem_Pθ_iff] at hpP
  obtain ⟨h1, h2⟩ := hΥ
  have e1 : (p - !₂[0, l]) 1 = p 1 - l := by simp
  have e2 : ∀ φ, ⟪p - !₂[0, l], u φ⟫ = ⟪p, u φ⟫ - l * sin φ := fun φ => by
    rw [inner_sub_left, lem532_inner_vec_u]; ring
  rw [heq]
  refine ⟨?_, mem_iInter₂.2 fun φ hφ => ?_⟩
  · rw [mem_Pθ_iff, e1, e2, sin_al]
    rw [e1] at h1
    rw [e2, sin_al] at h2
    refine ⟨⟨h1, by linarith [hpP.1.2]⟩, h2, ?_⟩
    nlinarith [hpP.2.2]
  · simp only [hpLe, mem_ofPred_eq, e2]
    nlinarith [le_supportFn hKc hp φ, hs.sin_nonneg_of_mem_capJ hφ]

/-! ## (b) -/

/-- `(tan(ε/2), 0)` lies in every ω-cap when `ω < θ`: drop `C` by one (Lemma 5.3.2(a)). -/
theorem lem532_floor_point_mem (hs : Setup θ ω) (hK : IsCapθ θ ω K) (hlt : ω < θ) :
    (!₂[tan ((θ - ω) / 2), 0] : ℝ²) ∈ K := by
  have hC := topC_mem hs hK hlt
  have htan : 0 ≤ tan ((θ - ω) / 2) :=
    tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith [hs.θ_le, hs.ω_pos])
  have e : topC θ ω - !₂[0, 1] = !₂[tan ((θ - ω) / 2), 0] := by
    rw [topC]; ext i; fin_cases i <;> simp
  rw [← e]
  refine (lem532a hs hK).1 _ hC 1 zero_le_one ?_
  rw [e]
  refine ⟨by simp, ?_⟩
  rw [lem532_inner_vec_u, cos_al]
  have := sin_nonneg_of_nonneg_of_le_pi (x := θ - ω) (by linarith)
    (by linarith [pi_pos, hs.θ_le, hs.ω_pos])
  nlinarith

/-- **Lemma 5.3.2(b)**: if `ω < θ`, then `C ∈ K`, `O ∈ K`, `[O, (tan(ε/2), 0)] ⊆ e_K(3π/2)`,
`[O, R(tan(ε/2), 0)] ⊆ e_K(3π/2 − ε)` (the edge on `ℓ_ε`), and `h_K(3π/2 − ε) = 0`. -/
theorem lem532b (hs : Setup θ ω) (hK : IsCapθ θ ω K) (hlt : ω < θ) :
    topC θ ω ∈ K ∧ (0 : ℝ²) ∈ K ∧
    segment ℝ 0 !₂[tan ((θ - ω) / 2), 0] ⊆ edge K (3 * π / 2) ∧
    segment ℝ 0 (mirrorθ θ ω !₂[tan ((θ - ω) / 2), 0]) ⊆ edge K (3 * π / 2 - (θ - ω)) ∧
    supportFn K (3 * π / 2 - (θ - ω)) = 0 := by
  obtain ⟨-, hKc, hne, hsub, htop, hend, heq⟩ := (isCapθ_iff hs).1 hK
  have hO : (0 : ℝ²) ∈ K := zero_mem_of_partial hs hKc hne hsub htop hend heq hlt
  have hX := lem532_floor_point_mem hs hK hlt
  have hRX : mirrorθ θ ω !₂[tan ((θ - ω) / 2), 0] ∈ K :=
    mem_mirrorθ_image.1 (lem532_floor_point_mem hs hK.image_mirrorθ hlt)
  have he : 3 * π / 2 - (θ - ω) = al θ ω + π := by simp only [al]; ring
  have hsupp : supportFn K (3 * π / 2 - (θ - ω)) = 0 := by rw [he]; exact hK.supp_end_pi
  refine ⟨topC_mem hs hK hlt, hO, fun p hp => ⟨hK.convex.segment_subset hO hX hp, ?_⟩,
    fun p hp => ⟨hK.convex.segment_subset hO hRX hp, ?_⟩, hsupp⟩
  · show ⟪p, u (3 * π / 2)⟫ = supportFn K (3 * π / 2)
    rw [hK.supp_floor]
    refine lem532_inner_segment (by simp) ?_ hp
    rw [lem532_inner_vec_u, show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, sin_add_pi,
      cos_pi_div_two]
    ring
  · show ⟪p, u (3 * π / 2 - (θ - ω))⟫ = supportFn K (3 * π / 2 - (θ - ω))
    rw [hsupp]
    refine lem532_inner_segment (by simp) ?_ hp
    rw [he, inner_mirrorθ_u', show al θ ω + π / 2 - (al θ ω + π) = -(π / 2) by ring,
      lem532_inner_vec_u, cos_neg, cos_pi_div_two]
    ring

/-! ## (c) -/

theorem lem532_capN_subset (hs : Setup θ ω) : capN θ ω ⊆ Icc (π / 2 - θ) (3 * π / 2) := by
  have hpi := pi_pos
  have := hs.θ_le
  have := hs.ω_le
  have := hs.ω_pos
  rintro φ ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hφ)
  · simp only [al]; constructor <;> linarith [ht.1, ht.2]
  · simp only [be]; constructor <;> linarith [ht.1, ht.2]
  · rcases hφ with rfl | hφ
    · simp only [al]; constructor <;> linarith
    · rw [mem_singleton_iff] at hφ; subst hφ; constructor <;> linarith

theorem lem532_isCompact_capN (θ ω : ℝ) : IsCompact (capN θ ω) := by
  refine ((isCompact_Icc.image ?_).union (isCompact_Icc.image ?_)).union ?_
  · exact continuous_id.add continuous_const
  · exact continuous_id.add continuous_const
  · exact (finite_singleton _).insert _ |>.isCompact

/-- The `2π`-periodic extension of a compact set of angles is closed. -/
theorem lem532_per_isClosed {A : Set ℝ} (hA : IsCompact A) : IsClosed (lem623_per A) := by
  set q : ℝ → AddCircle (2 * π) := QuotientAddGroup.mk
  have hq : Continuous q := continuous_quotient_mk'
  have e : lem623_per A = q ⁻¹' (q '' A) := by
    ext x
    simp only [lem623_per, mem_ofPred_eq, mem_preimage, mem_image]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨_, hk, ?_⟩
      rw [QuotientAddGroup.eq_iff_sub_mem, show x + k * (2 * π) - x = k • (2 * π) by
        rw [zsmul_eq_mul]; ring]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    · rintro ⟨a, ha, hqa⟩
      rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at hqa
      obtain ⟨k, hk⟩ := hqa
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul] at hk
      rwa [show x + k * (2 * π) = a by linarith]
  rw [e]
  exact (hA.image hq).isClosed.preimage hq

theorem lem532_shift_mem {A : Set ℝ} {p : ℝ} (hp : p ∈ A) (k : ℤ) :
    p + k * (2 * π) ∈ lem623_per A :=
  ⟨-k, by push_cast; rwa [show p + k * (2 * π) + -(k : ℝ) * (2 * π) = p by ring]⟩

/-- Every gap of the periodic extension of `N` is shorter than `π`: the normals
`α(0) < π/2 ≤ β(ω) < 3π/2 < α(0) + 2π` lie in `N`, with consecutive differences
`θ, ω, π − ω, π − θ`, all below `π`. -/
theorem lem532_gap (hs : Setup θ ω) {a b : ℝ} (hg : IsGap (lem623_per (capN θ ω)) a b) :
    b - a < π := by
  have hpi := pi_pos
  have := hs.θ_le
  have := hs.ω_le
  have := hs.ω_pos
  have := hs.θ_pos
  have hA0 : al θ 0 ∈ capN θ ω := Or.inl (Or.inl ⟨0, ⟨le_rfl, hs.ω_pos.le⟩, rfl⟩)
  have hA1 : be 0 ∈ capN θ ω := Or.inl (Or.inr ⟨0, ⟨le_rfl, hs.ω_pos.le⟩, rfl⟩)
  have hA2 : be ω ∈ capN θ ω := Or.inl (Or.inr ⟨ω, ⟨hs.ω_pos.le, le_rfl⟩, rfl⟩)
  have hA3 : 3 * π / 2 ∈ capN θ ω := Or.inr (Or.inr rfl)
  have hal : al θ 0 = π / 2 - θ := by simp [al]
  have hb0 : be 0 = π / 2 := by simp [be]
  have hbe : be ω = ω + π / 2 := rfl
  by_contra hcon
  push Not at hcon
  have hfree : ∀ e ∈ lem623_per (capN θ ω), a < e → e < a + π → False :=
    fun e he h1 h2 => hg.2.2.2 e ⟨h1, by linarith⟩ he
  set k := ⌊(a - al θ 0) / (2 * π)⌋ with hk
  have hk1 : (k : ℝ) * (2 * π) ≤ a - al θ 0 := by
    have := Int.floor_le ((a - al θ 0) / (2 * π))
    rwa [le_div_iff₀ (by positivity)] at this
  have hk2 : a - al θ 0 < (k : ℝ) * (2 * π) + 2 * π := by
    have := Int.lt_floor_add_one ((a - al θ 0) / (2 * π))
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  rw [hal] at hk1 hk2
  by_cases c1 : a - k * (2 * π) < π / 2
  · exact hfree _ (lem532_shift_mem hA1 k) (by rw [hb0]; linarith) (by rw [hb0]; linarith)
  by_cases c2 : a - k * (2 * π) < be ω
  · exact hfree _ (lem532_shift_mem hA2 k) (by linarith) (by rw [hbe] at c2 ⊢; linarith)
  rw [hbe] at c2
  by_cases c3 : a - k * (2 * π) < 3 * π / 2
  · exact hfree _ (lem532_shift_mem hA3 k) (by linarith) (by linarith)
  refine hfree _ (lem532_shift_mem hA0 (k + 1)) ?_ ?_ <;> rw [hal] <;> push_cast <;> linarith

theorem lem532_iInter (hK : IsCapθ θ ω K) :
    K = ⋂ ψ ∈ lem623_per (capN θ ω), hpLe ψ (supportFn K ψ) := by
  rw [lem623_iInter_per]; exact hK.eq_iInter

theorem lem532_tfae (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    sigmaK K (lem623_per (capN θ ω))ᶜ = 0 ∧
      ∀ a b, IsGap (lem623_per (capN θ ω)) a b → vtxP K a = vtxM K b := by
  have hA0 : al θ 0 ∈ capN θ ω := Or.inl (Or.inl ⟨0, ⟨le_rfl, hs.ω_pos.le⟩, rfl⟩)
  have h := lem234 hK.isCompact hK.convex hK.nonempty
    (lem532_per_isClosed (lem532_isCompact_capN θ ω)) ⟨_, lem623_subset_per _ hA0⟩
    (lem623_per_periodic _) (fun a b hg => lem532_gap hs hg)
  exact ⟨(h.out 0 1).1 (lem532_iInter hK), (h.out 0 2).1 (lem532_iInter hK)⟩

/-- **Lemma 5.3.2(c)**: `σ_K` is concentrated on `N = J ∪ {3π/2 − ε, 3π/2}` (mod `2π`). -/
theorem lem532c (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    sigmaK K (lem623_per (capN θ ω))ᶜ = 0 :=
  (lem532_tfae hs hK).1

/-! ## (d) -/

theorem vtxM_add_two_pi' (K : Set ℝ²) (t : ℝ) : vtxM K (t + 2 * π) = vtxM K t := by
  rw [vtxM, vtxM, supportFn_add_two_pi, edgeMin_add_two_pi, u_add_two_pi, v_add_two_pi]

theorem lem532_not_mem_per (hs : Setup θ ω) {x : ℝ}
    (h : ∀ k : ℤ, x + k * (2 * π) ∈ Icc (π / 2 - θ) (3 * π / 2) →
      x + k * (2 * π) ∉ capN θ ω) : x ∉ lem623_per (capN θ ω) := by
  rintro ⟨k, hk⟩
  exact h k (lem532_capN_subset hs hk) hk

/-- `(3π/2, α(0) + 2π)` is a gap of `N`. -/
theorem lem532_gap_R (hs : Setup θ ω) :
    IsGap (lem623_per (capN θ ω)) (3 * π / 2) (al θ 0 + 2 * π) := by
  have hpi := pi_pos
  have := hs.θ_le
  have := hs.θ_pos
  have hA0 : al θ 0 ∈ capN θ ω := Or.inl (Or.inl ⟨0, ⟨le_rfl, hs.ω_pos.le⟩, rfl⟩)
  have hal : al θ 0 = π / 2 - θ := by simp [al]
  refine ⟨by rw [hal]; linarith, lem623_subset_per _ (Or.inr (Or.inr rfl)), ?_,
    fun x hx => lem532_not_mem_per hs fun k hk _ => ?_⟩
  · have := lem532_shift_mem hA0 1
    simpa using this
  · rw [hal] at hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hk1, hk2⟩ := hk
    rcases lt_trichotomy k 0 with hneg | rfl | hpos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith
    · simp at hk2; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      nlinarith

/-- `(β(ω), α(ω) + π) = (β(ω), 3π/2 − ε)` is a gap of `N`. -/
theorem lem532_gap_L (hs : Setup θ ω) :
    IsGap (lem623_per (capN θ ω)) (be ω) (al θ ω + π) := by
  have hpi := pi_pos
  have := hs.θ_le
  have := hs.θ_pos
  have := hs.ω_le
  have := hs.ω_pos
  refine ⟨by simp only [be, al]; linarith,
    lem623_subset_per _ (Or.inl (Or.inr ⟨ω, ⟨hs.ω_pos.le, le_rfl⟩, rfl⟩)),
    lem623_subset_per _ (Or.inr (Or.inl rfl)), fun x hx => lem532_not_mem_per hs fun k hk hN => ?_⟩
  obtain ⟨hx1, hx2⟩ := hx
  simp only [be, al] at hx1 hx2
  obtain ⟨hk1, hk2⟩ := hk
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith
  · simp only [Int.cast_zero, zero_mul, add_zero] at hN
    rcases hN with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hφ)
    · simp only [al] at hx1; linarith [ht.2]
    · simp only [be] at hx1; linarith [ht.2]
    · rcases hφ with h | h
      · simp only [al] at h; linarith
      · rw [mem_singleton_iff] at h; linarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
    nlinarith

/-- **Lemma 5.3.2(d)**: `V_R = v⁺_K(3π/2) = v⁻_K(α(0))` and `V_L = v⁻_K(3π/2 − ε) = v⁺_K(β(ω))`.
Moreover `V_R` is the corner `(a(0)/sin θ, 0)` on the floor (`cornerR θ K`). -/
theorem lem532d (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    vtxP K (3 * π / 2) = vtxM K (al θ 0) ∧
    vtxM K (3 * π / 2 - (θ - ω)) = vtxP K (be ω) ∧
    vtxP K (3 * π / 2) = cornerR θ K := by
  have h3 := (lem532_tfae hs hK).2
  have hR : vtxP K (3 * π / 2) = vtxM K (al θ 0) := by
    rw [h3 _ _ (lem532_gap_R hs), vtxM_add_two_pi']
  refine ⟨hR, ?_, ?_⟩
  · rw [show 3 * π / 2 - (θ - ω) = al θ ω + π by simp only [al]; ring]
    exact (h3 _ _ (lem532_gap_L hs)).symm
  · have hs0 := hs.sin_pos
    have e1 : ⟪vtxP K (3 * π / 2), u (3 * π / 2)⟫ = 0 := by
      rw [inner_vtxP_u, hK.supp_floor]
    have e2 : ⟪vtxP K (3 * π / 2), u (al θ 0)⟫ = supportFn K (al θ 0) := by
      rw [hR, inner_vtxM_u]
    rw [inner_u_three_pi_div_two] at e1
    rw [inner_eq, u_al_zero, u_al_one, sub_zero] at e2
    have hy : vtxP K (3 * π / 2) 1 = 0 := by linarith
    rw [hy, zero_mul, add_zero] at e2
    refine ext_two ?_ ?_
    · rw [cornerR]; simp only [Matrix.cons_val_zero]
      field_simp; linarith
    · rw [cornerR, hy]; simp

/-! ## Lemma 5.3.2 -/

/-- **Lemma 5.3.2**, as printed, for an ω-cap `K` with `0 < ω ≤ θ ≤ π/2`: parts (a)–(d). -/
theorem lem532_full (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    ((∀ p ∈ K, ∀ l : ℝ, 0 ≤ l → p - !₂[0, l] ∈ fanθ θ ω → p - !₂[0, l] ∈ K) ∧
      supportFn K (3 * π / 2) = 0) ∧
    (ω < θ → topC θ ω ∈ K ∧ (0 : ℝ²) ∈ K ∧
      segment ℝ 0 !₂[tan ((θ - ω) / 2), 0] ⊆ edge K (3 * π / 2) ∧
      segment ℝ 0 (mirrorθ θ ω !₂[tan ((θ - ω) / 2), 0]) ⊆ edge K (3 * π / 2 - (θ - ω)) ∧
      supportFn K (3 * π / 2 - (θ - ω)) = 0) ∧
    sigmaK K (lem623_per (capN θ ω))ᶜ = 0 ∧
    (vtxP K (3 * π / 2) = vtxM K (al θ 0) ∧
      vtxM K (3 * π / 2 - (θ - ω)) = vtxP K (be ω) ∧
      vtxP K (3 * π / 2) = cornerR θ K) :=
  ⟨lem532a hs hK, lem532b hs hK, lem532c hs hK, lem532d hs hK⟩

end AngledSofa.Paper
