import SofaProof.Obtuse.PatternI.S1961Defs
import SofaProof.Acute.Conc96Cap

/-!
# The side gaps of a grounded obtuse cap

For `π/2 < θ < π` the normals of a cap `K` (Definition 4.1.2) lie in
`J = [π/2 − θ, π/2 + θ]` and at the floor normal `3π/2`. Between the floor normal and the
ends of `J` there are two gaps, `[−π/2, α(0)]` and `[β(θ), 3π/2]`, each of length `π − θ`.
For a grounded cap, each gap is supported by a single floor point: the lower ends of the two
end faces lie on the floor (`capI_cornerR`, `capI_cornerL`). Hence `h_K = X cos` on each gap
(`capI_gapR`, `capI_gapL`), which is what the support formula of Proposition 9.6.1 needs
there ("the support formula of Proposition 9.6.1 applies, including the side coefficient
`½ cot θ = −|c|/(2s)`", Section 19.2).

Proof of `capI_cornerR`: let `p = v⁻_K(α(0))` be the lowest point of the end face. If `p₂ > 0`,
then either `p` is also supported by a normal `ψ ∈ [3π/2 − θ, π/2 + θ]`, and then the floor
normal lies in the cone of the two supporting normals, so `K` lies above `p` and is not
grounded, or no such constraint is active at `p`, and then `p` can be moved down along the
face, contradicting minimality.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

theorem inner_u_coords (x : ℝ²) (ψ : ℝ) : ⟪x, u ψ⟫ = x 0 * cos ψ + x 1 * sin ψ := by
  rw [inner_eq, u_coord_zero, u_coord_one]

theorem inner_v_coords (x : ℝ²) (ψ : ℝ) : ⟪x, v ψ⟫ = -(x 0 * sin ψ) + x 1 * cos ψ := by
  rw [inner_eq, v_coord_zero, v_coord_one]; ring

theorem inner_v_self (ψ : ℝ) : ⟪v ψ, v ψ⟫ = 1 := by
  rw [inner_v_coords, v_coord_zero, v_coord_one]
  nlinarith [sin_sq_add_cos_sq ψ]

/-- A grounded cap has floor support `h_K(3π/2) = 0`. -/
theorem capI_supp_floor (hK : IsCapI θ K) (hg : IsGrounded K) :
    supportFn K (3 * π / 2) = 0 := by
  obtain ⟨z, hz, hz1⟩ := hg
  refine le_antisymm ?_ ?_
  · rw [supportFn_le_iff hK.isCompact hK.nonempty]
    intro x hx
    rw [inner_u_three_pi_div_two]
    linarith [(hK.subset hx).1]
  · have := le_supportFn hK.isCompact hz (3 * π / 2)
    rw [inner_u_three_pi_div_two, hz1, neg_zero] at this
    exact this

theorem capI_mem_of (hK : IsCapI θ K) {x : ℝ²} (h0 : 0 ≤ x 1) (h1 : x 1 ≤ 1)
    (hJ : ∀ ψ ∈ Jθ θ, ⟪x, u ψ⟫ ≤ supportFn K ψ) : x ∈ K := by
  rw [hK.eq_iInter]
  exact ⟨⟨h0, h1⟩, mem_iInter₂.2 fun ψ hψ => hJ ψ hψ⟩

theorem mem_edge_of {x : ℝ²} (hx : x ∈ K) {t : ℝ} (h : ⟪x, u t⟫ = supportFn K t) :
    x ∈ edge K t := ⟨hx, h⟩

section Corners

variable (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
include hθ1 hθ2 hK hg

/-- The lower end of the right end face of a grounded cap lies on the floor. -/
theorem capI_cornerR :
    ∃ p ∈ K, ⟪p, u (al θ 0)⟫ = supportFn K (al θ 0) ∧ p 1 = 0 := by
  have hpi := pi_pos
  have hc := hK.isCompact
  have hne := hK.nonempty
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ2
  set a := al θ 0 with ha
  have ca : cos a = sin θ := by simp only [ha, al, zero_add, cos_pi_div_two_sub]
  have sa : sin a = cos θ := by simp only [ha, al, zero_add, sin_pi_div_two_sub]
  set p := vtxM K a with hpdef
  have hp : p ∈ K := vtxM_mem hc hne a
  have hpu : ⟪p, u a⟫ = supportFn K a := inner_vtxM_u K a
  have hpv : ⟪p, v a⟫ = edgeMin K a := inner_vtxM_v K a
  -- the face points lie above `p`
  have hface : ∀ x ∈ K, ⟪x, u a⟫ = supportFn K a → p 1 ≤ x 1 := by
    intro x hx hxu
    have h1 := edgeMin_le_inner_v hc (mem_edge_of hx hxu)
    rw [← hpv] at h1
    rw [← hpu, inner_u_coords, inner_u_coords, ca, sa] at hxu
    rw [inner_v_coords, inner_v_coords, ca, sa] at h1
    have e : x 1 - p 1 = cos θ * ((x 0 - p 0) * sin θ + (x 1 - p 1) * cos θ) +
        sin θ * (-((x 0 - p 0) * cos θ) + (x 1 - p 1) * sin θ) := by
      linear_combination (-(x 1 - p 1)) * sin_sq_add_cos_sq θ
    have h2 : (x 0 - p 0) * sin θ + (x 1 - p 1) * cos θ = 0 := by linarith
    have h3 : 0 ≤ -((x 0 - p 0) * cos θ) + (x 1 - p 1) * sin θ := by linarith
    have := mul_nonneg hs.le h3
    rw [h2, mul_zero, zero_add] at e
    linarith
  refine ⟨p, hp, hpu, ?_⟩
  have hp0 : 0 ≤ p 1 := (hK.subset hp).1
  by_contra hp1
  have hp1 : 0 < p 1 := lt_of_le_of_ne hp0 (Ne.symm hp1)
  obtain ⟨z, hz, hz1⟩ := hg
  by_cases hA : ∃ ψ ∈ Icc (3 * π / 2 - θ) (π / 2 + θ), ⟪p, u ψ⟫ = supportFn K ψ
  · obtain ⟨ψ, hψ, hpψ⟩ := hA
    have hzψ := le_supportFn hc hz ψ
    have hza := le_supportFn hc hz a
    rw [← hpψ] at hzψ
    rw [← hpu] at hza
    rcases hψ.1.lt_or_eq with hlt | heq
    · -- the floor normal is in the cone of `u_a` and `u_ψ`
      have hcψ : cos ψ < 0 :=
        cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [hψ.2])
      have hcs : 0 < cos (θ + ψ) := by
        rw [← cos_sub_two_pi]
        exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hψ.2]⟩
      rw [inner_u_coords, inner_u_coords] at hzψ
      rw [inner_u_coords, inner_u_coords, ca, sa] at hza
      have key : -cos ψ * ((z 0 - p 0) * sin θ + (z 1 - p 1) * cos θ) +
          sin θ * ((z 0 - p 0) * cos ψ + (z 1 - p 1) * sin ψ) = -((z 1 - p 1) * cos (θ + ψ)) := by
        rw [cos_add]; ring
      have A : (z 0 - p 0) * sin θ + (z 1 - p 1) * cos θ ≤ 0 := by linarith
      have B : (z 0 - p 0) * cos ψ + (z 1 - p 1) * sin ψ ≤ 0 := by linarith
      have : (z 1 - p 1) * cos (θ + ψ) ≥ 0 := by nlinarith
      have : z 1 - p 1 ≥ 0 := by
        by_contra hneg
        push Not at hneg
        nlinarith
      linarith
    · -- `u_ψ = −u_a`: `K` lies on the line of the end face
      have hψa : ∀ x : ℝ², ⟪x, u ψ⟫ = -⟪x, u a⟫ := fun x => by
        rw [inner_u_coords, inner_u_coords, ← heq, ca, sa,
          show 3 * π / 2 - θ = (π / 2 - θ) + π by ring, cos_add_pi, sin_add_pi,
          cos_pi_div_two_sub, sin_pi_div_two_sub]
        ring
      rw [hψa, hψa] at hzψ
      have hzu : ⟪z, u a⟫ = supportFn K a := le_antisymm (le_supportFn hc hz a) (by linarith)
      have := hface z hz hzu
      linarith
  · push Not at hA
    have hlt : ∀ ψ ∈ Icc (3 * π / 2 - θ) (π / 2 + θ), ⟪p, u ψ⟫ < supportFn K ψ := fun ψ hψ =>
      lt_of_le_of_ne (le_supportFn hc hp ψ) (hA ψ hψ)
    have hcont : ContinuousOn (fun ψ => supportFn K ψ - ⟪p, u ψ⟫)
        (Icc (3 * π / 2 - θ) (π / 2 + θ)) := by
      refine ((continuous_supportFn hc hne).sub ?_).continuousOn
      have : (fun ψ => ⟪p, u ψ⟫) = fun ψ => p 0 * cos ψ + p 1 * sin ψ :=
        funext fun ψ => inner_u_coords p ψ
      rw [this]; fun_prop
    obtain ⟨ψ0, hψ0, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (by linarith)) hcont
    set δ := supportFn K ψ0 - ⟪p, u ψ0⟫ with hδ
    have hδ0 : 0 < δ := by have := hlt ψ0 hψ0; simp only [hδ]; linarith
    set s := min δ (p 1 / sin θ) with hsdef
    have hs0 : 0 < s := lt_min hδ0 (div_pos hp1 hs)
    have hs1 : s ≤ δ := min_le_left _ _
    have hs2 : s * sin θ ≤ p 1 := by
      have := min_le_right δ (p 1 / sin θ)
      rw [le_div_iff₀ hs] at this; exact this
    set q := p - s • v a with hq
    have hqu : ∀ ψ, ⟪q, u ψ⟫ = ⟪p, u ψ⟫ - s * sin (ψ - a) := fun ψ => by
      rw [hq, inner_sub_left, real_inner_smul_left, Conc96.inner_v_u']
    have hq1 : q 1 = p 1 - s * sin θ := by
      simp only [hq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v_coord_one, ca]
    have hqK : q ∈ K := by
      have hp2 := (hK.subset hp).2
      have hss := mul_pos hs0 hs
      refine capI_mem_of hK (by rw [hq1]; linarith) (by rw [hq1]; linarith) fun ψ hψ => ?_
      rw [hqu]
      obtain ⟨hψ1, hψ2⟩ := hψ
      rcases lt_or_ge ψ (3 * π / 2 - θ) with h | h
      · have : 0 ≤ sin (ψ - a) :=
          sin_nonneg_of_nonneg_of_le_pi (by simp only [ha, al]; linarith)
            (by simp only [ha, al]; linarith)
        have := le_supportFn hc hp ψ
        nlinarith
      · have hm := hmin ⟨h, hψ2⟩
        simp only [mem_ofPred_eq] at hm
        have := neg_one_le_sin (ψ - a)
        nlinarith
    have hqa : ⟪q, u a⟫ = supportFn K a := by rw [hqu, sub_self, sin_zero, mul_zero, sub_zero, hpu]
    have h1 := edgeMin_le_inner_v hc (mem_edge_of hqK hqa)
    rw [hq, inner_sub_left, real_inner_smul_left, inner_v_self, hpv] at h1
    linarith

/-- The lower end of the left end face of a grounded cap lies on the floor. -/
theorem capI_cornerL :
    ∃ p ∈ K, ⟪p, u (be θ)⟫ = supportFn K (be θ) ∧ p 1 = 0 := by
  have hpi := pi_pos
  have hc := hK.isCompact
  have hne := hK.nonempty
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ2
  set b := be θ with hb
  have cb : cos b = -sin θ := by simp only [hb, be, cos_add_pi_div_two]
  have sb : sin b = cos θ := by simp only [hb, be, sin_add_pi_div_two]
  set p := vtxP K b with hpdef
  have hp : p ∈ K := vtxP_mem hc hne b
  have hpu : ⟪p, u b⟫ = supportFn K b := inner_vtxP_u K b
  have hpv : ⟪p, v b⟫ = edgeMax K b := inner_vtxP_v K b
  have hface : ∀ x ∈ K, ⟪x, u b⟫ = supportFn K b → p 1 ≤ x 1 := by
    intro x hx hxu
    have h1 := inner_v_le_edgeMax hc (mem_edge_of hx hxu)
    rw [← hpv] at h1
    rw [← hpu, inner_u_coords, inner_u_coords, cb, sb] at hxu
    rw [inner_v_coords, inner_v_coords, cb, sb] at h1
    have e : x 1 - p 1 = cos θ * ((x 0 - p 0) * -sin θ + (x 1 - p 1) * cos θ) -
        sin θ * (-((x 0 - p 0) * cos θ) + (x 1 - p 1) * -sin θ) := by
      linear_combination (-(x 1 - p 1)) * sin_sq_add_cos_sq θ
    have h2 : (x 0 - p 0) * -sin θ + (x 1 - p 1) * cos θ = 0 := by linarith
    have h3 : -((x 0 - p 0) * cos θ) + (x 1 - p 1) * -sin θ ≤ 0 := by linarith
    have := mul_nonneg hs.le (neg_nonneg.2 h3)
    rw [h2, mul_zero, zero_sub] at e
    linarith
  refine ⟨p, hp, hpu, ?_⟩
  have hp0 : 0 ≤ p 1 := (hK.subset hp).1
  by_contra hp1
  have hp1 : 0 < p 1 := lt_of_le_of_ne hp0 (Ne.symm hp1)
  obtain ⟨z, hz, hz1⟩ := hg
  by_cases hA : ∃ ψ ∈ Icc (π / 2 - θ) (θ - π / 2), ⟪p, u ψ⟫ = supportFn K ψ
  · obtain ⟨ψ, hψ, hpψ⟩ := hA
    have hzψ := le_supportFn hc hz ψ
    have hzb := le_supportFn hc hz b
    rw [← hpψ] at hzψ
    rw [← hpu] at hzb
    rcases hψ.2.lt_or_eq with hlt | heq
    · have hcψ : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [hψ.1], by linarith⟩
      have hcs : cos (θ - ψ) < 0 :=
        cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [hψ.1])
      rw [inner_u_coords, inner_u_coords] at hzψ
      rw [inner_u_coords, inner_u_coords, cb, sb] at hzb
      have key : cos ψ * ((z 0 - p 0) * -sin θ + (z 1 - p 1) * cos θ) +
          sin θ * ((z 0 - p 0) * cos ψ + (z 1 - p 1) * sin ψ) = (z 1 - p 1) * cos (θ - ψ) := by
        rw [cos_sub]; ring
      have A : (z 0 - p 0) * -sin θ + (z 1 - p 1) * cos θ ≤ 0 := by linarith
      have B : (z 0 - p 0) * cos ψ + (z 1 - p 1) * sin ψ ≤ 0 := by linarith
      have : (z 1 - p 1) * cos (θ - ψ) ≤ 0 := by nlinarith
      have : z 1 - p 1 ≥ 0 := by
        by_contra hneg
        push Not at hneg
        nlinarith
      linarith
    · have hψb : ∀ x : ℝ², ⟪x, u ψ⟫ = -⟪x, u b⟫ := fun x => by
        rw [inner_u_coords, inner_u_coords, heq, cb, sb,
          show θ - π / 2 = -(π / 2 - θ) by ring, cos_neg, sin_neg,
          cos_pi_div_two_sub, sin_pi_div_two_sub]
        ring
      rw [hψb, hψb] at hzψ
      have hzu : ⟪z, u b⟫ = supportFn K b := le_antisymm (le_supportFn hc hz b) (by linarith)
      have := hface z hz hzu
      linarith
  · push Not at hA
    have hlt : ∀ ψ ∈ Icc (π / 2 - θ) (θ - π / 2), ⟪p, u ψ⟫ < supportFn K ψ := fun ψ hψ =>
      lt_of_le_of_ne (le_supportFn hc hp ψ) (hA ψ hψ)
    have hcont : ContinuousOn (fun ψ => supportFn K ψ - ⟪p, u ψ⟫)
        (Icc (π / 2 - θ) (θ - π / 2)) := by
      refine ((continuous_supportFn hc hne).sub ?_).continuousOn
      have : (fun ψ => ⟪p, u ψ⟫) = fun ψ => p 0 * cos ψ + p 1 * sin ψ :=
        funext fun ψ => inner_u_coords p ψ
      rw [this]; fun_prop
    obtain ⟨ψ0, hψ0, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (by linarith)) hcont
    set δ := supportFn K ψ0 - ⟪p, u ψ0⟫ with hδ
    have hδ0 : 0 < δ := by have := hlt ψ0 hψ0; simp only [hδ]; linarith
    set s := min δ (p 1 / sin θ) with hsdef
    have hs0 : 0 < s := lt_min hδ0 (div_pos hp1 hs)
    have hs1 : s ≤ δ := min_le_left _ _
    have hs2 : s * sin θ ≤ p 1 := by
      have := min_le_right δ (p 1 / sin θ)
      rw [le_div_iff₀ hs] at this; exact this
    set q := p + s • v b with hq
    have hqu : ∀ ψ, ⟪q, u ψ⟫ = ⟪p, u ψ⟫ + s * sin (ψ - b) := fun ψ => by
      rw [hq, inner_add_left, real_inner_smul_left, Conc96.inner_v_u']
    have hq1 : q 1 = p 1 - s * sin θ := by
      simp only [hq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_coord_one, cb]; ring
    have hqK : q ∈ K := by
      have hp2 := (hK.subset hp).2
      have hss := mul_pos hs0 hs
      refine capI_mem_of hK (by rw [hq1]; linarith) (by rw [hq1]; linarith) fun ψ hψ => ?_
      rw [hqu]
      obtain ⟨hψ1, hψ2⟩ := hψ
      rcases le_or_gt ψ (θ - π / 2) with h | h
      · have hm := hmin ⟨hψ1, h⟩
        simp only [mem_ofPred_eq] at hm
        have := sin_le_one (ψ - b)
        nlinarith
      · have : sin (ψ - b) ≤ 0 :=
          sin_nonpos_of_nonpos_of_neg_pi_le (by simp only [hb, be]; linarith)
            (by simp only [hb, be]; linarith)
        have := le_supportFn hc hp ψ
        nlinarith
    have hqb : ⟪q, u b⟫ = supportFn K b := by
      rw [hqu, sub_self, sin_zero, mul_zero, add_zero, hpu]
    have h1 := inner_v_le_edgeMax hc (mem_edge_of hqK hqb)
    rw [hq, inner_add_left, real_inner_smul_left, inner_v_self, hpv] at h1
    linarith

/-- On the right side gap `[−π/2, α(0)]` of a grounded cap, `h_K = X cos`. -/
theorem capI_gapR : ∃ X : ℝ, ∀ ψ ∈ Icc (-(π / 2)) (al θ 0), supportFn K ψ = X * cos ψ := by
  have hpi := pi_pos
  obtain ⟨p, hp, hpa, hp1⟩ := capI_cornerR hθ1 hθ2 hK hg
  have ha : ⟪p, u (-(π / 2))⟫ = supportFn K (-(π / 2)) := by
    have h2 := supportFn_add_two_pi K (-(π / 2))
    rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring, capI_supp_floor hK hg] at h2
    rw [← h2, inner_u_coords, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two, hp1]
    ring
  refine ⟨p 0, fun ψ hψ => ?_⟩
  rw [Conc96.supportFn_eq_of_wedge hK.isCompact hK.nonempty hp (by simp only [al]; linarith)
    (by simp only [al]; linarith) ha hpa hψ, inner_u_coords, hp1]
  ring

/-- On the left side gap `[β(θ), 3π/2]` of a grounded cap, `h_K = X cos`. -/
theorem capI_gapL : ∃ X : ℝ, ∀ ψ ∈ Icc (be θ) (3 * π / 2), supportFn K ψ = X * cos ψ := by
  have hpi := pi_pos
  obtain ⟨p, hp, hpb, hp1⟩ := capI_cornerL hθ1 hθ2 hK hg
  have hb : ⟪p, u (3 * π / 2)⟫ = supportFn K (3 * π / 2) := by
    rw [capI_supp_floor hK hg, inner_u_three_pi_div_two, hp1, neg_zero]
  refine ⟨p 0, fun ψ hψ => ?_⟩
  rw [Conc96.supportFn_eq_of_wedge hK.isCompact hK.nonempty hp (by simp only [be]; linarith)
    (by simp only [be]; linarith) hpb hb hψ, inner_u_coords, hp1]
  ring

end Corners

end AngledSofa.Obtuse.PatternI
