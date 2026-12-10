import SofaProof.Obtuse.PatternI.C2076Props
import SofaProof.Obtuse.PatternI.C2071
import SofaProof.Obtuse.PatternI.C2077Contact
import SofaProof.Obtuse.PatternI.C2076Lem2021Geo

/-!
# Lemma 20.7.3: geometric tools

Tools for the proof of Lemma 20.7.3 (`C2073.lean`).

* `inner_u_le`, `supportFn_le_add`: inner products with `u_ψ` and support functions move by at
  most a constant times the change of angle.
* `lt_cornerH_of_mem_wedgeS`: the open wedge `W_K(t)` lies strictly below the inner corner,
  `z₂ < q₂(t)`.
* `floor_beta`, `floor_alpha`: a surviving floor point `(x, 0)` with `x > T_{L,1}` has
  `A_{(x,0)}(0) ≥ 0`, and one with `x < T_{R,1}` has `B_{(x,0)}(θ) ≥ 0`. This is the sentence
  "Otherwise `(T_L − (x, 0)) · u_β(t) > 1` for small positive `t`, so the floor point must survive
  by its `α`-alternative. Passing to zero gives `A_{(x,0)}(0) = s(x − q₁(0)) ≥ 0`" of the proof
  of Lemma 20.7.3, and its reflection.
* `floor_near`: compactness of `S_K`. Points of `S_K` close to the floor lie above a point of
  `S_K ∩ {z₂ = 0}`, up to a small horizontal error.
* `topR_mem`: the right end `T_R` of the top edge lies in `K`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace L2073

open C2071 (inner_u_al_coord inner_u_be_coord cornerH_mul_sin)

variable {θ : ℝ} {K : Set ℝ²}

theorem pt_zero (x y : ℝ) : (!₂[x, y] : ℝ²) 0 = x := by simp

theorem pt_one (x y : ℝ) : (!₂[x, y] : ℝ²) 1 = y := by simp

theorem eq_pt (z : ℝ²) : z = !₂[z 0, z 1] := by ext i; fin_cases i <;> simp

theorem inner_pt_al (θ t x y : ℝ) :
    ⟪(!₂[x, y] : ℝ²), u (al θ t)⟫ = x * sin (θ - t) + y * cos (θ - t) := by
  rw [inner_u_al_coord, pt_zero, pt_one]

theorem inner_pt_be (t x y : ℝ) :
    ⟪(!₂[x, y] : ℝ²), u (be t)⟫ = -(x * sin t) + y * cos t := by
  rw [inner_u_be_coord, pt_zero, pt_one]

/-! ## Moving the angle -/

theorem inner_u_le (w : ℝ²) (ψ ψ' : ℝ) :
    ⟪w, u ψ⟫ ≤ ⟪w, u ψ'⟫ + (|w 0| + |w 1|) * |ψ - ψ'| := by
  rw [inner_eq, inner_eq, u_coord_zero, u_coord_one, u_coord_zero, u_coord_one]
  have e1 : w 0 * cos ψ - w 0 * cos ψ' ≤ |w 0| * |ψ - ψ'| := by
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le ψ ψ') (abs_nonneg _)
  have e2 : w 1 * sin ψ - w 1 * sin ψ' ≤ |w 1| * |ψ - ψ'| := by
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le ψ ψ') (abs_nonneg _)
  nlinarith [e1, e2]

theorem supportFn_le_add (hK : IsCompact K) (hne : K.Nonempty) {M : ℝ}
    (hM : ∀ k ∈ K, |k 0| + |k 1| ≤ M) (ψ ψ' : ℝ) :
    supportFn K ψ ≤ supportFn K ψ' + M * |ψ - ψ'| := by
  rw [supportFn_le_iff hK hne]
  intro p hp
  have h1 := inner_u_le p ψ ψ'
  have h2 := le_supportFn hK hp ψ'
  have h3 : (|p 0| + |p 1|) * |ψ - ψ'| ≤ M * |ψ - ψ'| :=
    mul_le_mul_of_nonneg_right (hM p hp) (abs_nonneg _)
  linarith

theorem inner_pt_le (x y ψ ψ' : ℝ) :
    ⟪(!₂[x, y] : ℝ²), u ψ⟫ ≤ ⟪(!₂[x, y] : ℝ²), u ψ'⟫ + (|x| + |y|) * |ψ - ψ'| := by
  have := inner_u_le (!₂[x, y] : ℝ²) ψ ψ'
  rwa [pt_zero, pt_one] at this

theorem abs_al_sub (θ t : ℝ) : |al θ t - al θ 0| = |t| := by
  unfold al; congr 1; ring

theorem abs_be_sub (θ t : ℝ) : |be t - be θ| = |θ - t| := by
  unfold be; rw [abs_sub_comm]; congr 1; ring

/-! ## The wedge lies below the corner -/

theorem lt_cornerH_of_mem_wedgeS (hs : 0 < sin θ) (hc : 1 + cos θ ≠ 0) (hθπ : θ < π)
    {t : ℝ} (ht : t ∈ Icc 0 θ) {z : ℝ²} (hz : z ∈ wedgeS θ K t) : z 1 < cornerH θ K t := by
  have e := cornerH_mul_sin hs.ne' hc K t
  obtain ⟨hA, hB⟩ := hz
  change ⟪z, u (al θ t)⟫ < _ at hA
  change ⟪z, u (be t)⟫ < _ at hB
  have key : z 1 * sin θ = ⟪z, u (al θ t)⟫ * sin t + ⟪z, u (be t)⟫ * sin (θ - t) := by
    rw [inner_u_al_coord, inner_u_be_coord, C2071.sin_eq_split θ t]; ring
  have hsT : 0 ≤ sin (θ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
  have hlt : z 1 * sin θ < cornerH θ K t * sin θ := by
    rw [key, e]
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      simp only [sin_zero, mul_zero, zero_add, sub_zero]
      exact mul_lt_mul_of_pos_right hB hs
    · have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 (by linarith [ht.2])
      nlinarith [mul_lt_mul_of_pos_right hA hst, mul_le_mul_of_nonneg_right hB.le hsT]
  exact lt_of_mul_lt_mul_right hlt hs.le

/-! ## The top edge -/

theorem topR_mem (hK : IsCapI θ K) : (!₂[topR K, 1] : ℝ²) ∈ K := by
  have hKc := hK.isCompact
  obtain ⟨z, hz, hze⟩ := exists_supportFn_eq hKc hK.nonempty (π / 2)
  rw [inner_u_pi_div_two, hK.supp_top] at hze
  have hne : (sliceX K 1).Nonempty := ⟨z 0, by
    show (!₂[z 0, 1] : ℝ²) ∈ K
    have e : z = !₂[z 0, 1] := by ext i; fin_cases i <;> simp [hze]
    rw [← e]; exact hz⟩
  exact (P2052.isCompact_sliceX hKc 1).sSup_mem hne

/-! ## Surviving floor points -/

/-- A point of `S_K` on the floor to the right of `T_L` survives the wedges near `t = 0` by its
`α`-alternative, so `A_{(x,0)}(0) ≥ 0`, i.e. `a(0) − 1 ≤ x s`. -/
theorem floor_beta (hθ0 : 0 < θ) (hθπ : θ < π) (hK : IsCapI θ K) {R : ℝ}
    (hR : ∀ k ∈ K, |k 0| ≤ R) {x : ℝ} (hx : (!₂[x, 0] : ℝ²) ∈ K \ nicheI θ K)
    (hxT : topL K < x) : supportFn K (al θ 0) - 1 ≤ x * sin θ := by
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR _ hx.1)
  have hM : ∀ k ∈ K, |k 0| + |k 1| ≤ R + 1 := by
    intro k hk
    have h1 := hK.subset hk
    have : |k 1| ≤ 1 := abs_le.2 ⟨by linarith [h1.1], h1.2⟩
    linarith [hR k hk]
  by_contra hlt
  push Not at hlt
  set g := supportFn K (al θ 0) - 1 - x * sin θ with hg_def
  have hg : 0 < g := by linarith
  set M := |x| + (R + 1) with hM_def
  have hMpos : 0 < M := by positivity
  set d := x - topL K with hd_def
  have hd : 0 < d := by linarith
  set t := min (min (g / M) d) (min θ (π / 2)) / 2 with ht_def
  have hm0 : 0 < min (min (g / M) d) (min θ (π / 2)) :=
    lt_min (lt_min (div_pos hg hMpos) hd) (lt_min hθ0 (by linarith [pi_pos]))
  have ht0 : 0 < t := by positivity
  have htm : t < min (min (g / M) d) (min θ (π / 2)) := by linarith
  have htg : t < g / M := htm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htd : t ≤ d / 2 := by
    have : min (min (g / M) d) (min θ (π / 2)) ≤ d := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have htθ : t ≤ θ := (htm.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have htπ : t ≤ π / 2 := (htm.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  apply hx.2
  refine mem_iUnion₂.2 ⟨t, ⟨ht0.le, htθ⟩, ?_, ?_⟩
  · -- the `α`-alternative fails
    show ⟪(!₂[x, 0] : ℝ²), u (al θ t)⟫ < supportFn K (al θ t) - 1
    have h1 := inner_pt_le x 0 (al θ t) (al θ 0)
    have h2 := supportFn_le_add hKc hne hM (al θ 0) (al θ t)
    rw [abs_al_sub, abs_of_pos ht0, abs_zero, add_zero] at h1
    rw [abs_sub_comm, abs_al_sub, abs_of_pos ht0] at h2
    rw [inner_pt_al θ t, inner_pt_al θ 0, sub_zero] at h1
    rw [inner_pt_al θ t]
    have hMt : M * t < g := by rw [lt_div_iff₀ hMpos] at htg; linarith
    have hMe : M * t = |x| * t + (R + 1) * t := by rw [hM_def]; ring
    linarith
  · -- the `β`-alternative fails
    show ⟪(!₂[x, 0] : ℝ²), u (be t)⟫ < supportFn K (be t) - 1
    have hT := le_supportFn hKc (Ct2075.topL_mem hK) (be t)
    rw [inner_pt_be] at hT ⊢
    have hc := one_sub_sq_div_two_le_cos (x := t)
    have hs := mul_le_sin ht0.le htπ
    have hπ4 := pi_le_four
    have hs2 : t / 2 ≤ sin t := by
      refine le_trans ?_ hs
      rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
      nlinarith
    have : t * t ≤ d * sin t := by nlinarith
    nlinarith

/-- The reflection of `floor_beta`: a point of `S_K` on the floor to the left of `T_R` has
`B_{(x,0)}(θ) ≥ 0`, i.e. `b(θ) − 1 ≤ −x s`. -/
theorem floor_alpha (hθ0 : 0 < θ) (hθπ : θ < π) (hK : IsCapI θ K) {R : ℝ}
    (hR : ∀ k ∈ K, |k 0| ≤ R) {x : ℝ} (hx : (!₂[x, 0] : ℝ²) ∈ K \ nicheI θ K)
    (hxT : x < topR K) : supportFn K (be θ) - 1 ≤ -(x * sin θ) := by
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR _ hx.1)
  have hM : ∀ k ∈ K, |k 0| + |k 1| ≤ R + 1 := by
    intro k hk
    have h1 := hK.subset hk
    have : |k 1| ≤ 1 := abs_le.2 ⟨by linarith [h1.1], h1.2⟩
    linarith [hR k hk]
  by_contra hlt
  push Not at hlt
  set g := supportFn K (be θ) - 1 + x * sin θ with hg_def
  have hg : 0 < g := by linarith
  set M := |x| + (R + 1) with hM_def
  have hMpos : 0 < M := by positivity
  set d := topR K - x with hd_def
  have hd : 0 < d := by linarith
  set τ := min (min (g / M) d) (min θ (π / 2)) / 2 with hτ_def
  have hm0 : 0 < min (min (g / M) d) (min θ (π / 2)) :=
    lt_min (lt_min (div_pos hg hMpos) hd) (lt_min hθ0 (by linarith [pi_pos]))
  have hτ0 : 0 < τ := by positivity
  have hτm : τ < min (min (g / M) d) (min θ (π / 2)) := by linarith
  have hτg : τ < g / M := hτm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτd : τ ≤ d / 2 := by
    have : min (min (g / M) d) (min θ (π / 2)) ≤ d := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hτθ : τ ≤ θ := (hτm.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hτπ : τ ≤ π / 2 := (hτm.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  apply hx.2
  refine mem_iUnion₂.2 ⟨θ - τ, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · -- the `α`-alternative fails
    show ⟪(!₂[x, 0] : ℝ²), u (al θ (θ - τ))⟫ < supportFn K (al θ (θ - τ)) - 1
    have hT := le_supportFn hKc (topR_mem hK) (al θ (θ - τ))
    rw [inner_pt_al, sub_sub_cancel] at hT ⊢
    have hc := one_sub_sq_div_two_le_cos (x := τ)
    have hs := mul_le_sin hτ0.le hτπ
    have hπ4 := pi_le_four
    have hs2 : τ / 2 ≤ sin τ := by
      refine le_trans ?_ hs
      rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
      nlinarith
    have : τ * τ ≤ d * sin τ := by nlinarith
    nlinarith
  · -- the `β`-alternative fails
    show ⟪(!₂[x, 0] : ℝ²), u (be (θ - τ))⟫ < supportFn K (be (θ - τ)) - 1
    have h1 := inner_pt_le x 0 (be (θ - τ)) (be θ)
    have h2 := supportFn_le_add hKc hne hM (be θ) (be (θ - τ))
    rw [abs_be_sub, show θ - (θ - τ) = τ by ring, abs_of_pos hτ0, abs_zero, add_zero] at h1
    rw [abs_sub_comm, abs_be_sub, show θ - (θ - τ) = τ by ring, abs_of_pos hτ0] at h2
    rw [inner_pt_be (θ - τ), inner_pt_be θ] at h1
    rw [inner_pt_be (θ - τ)]
    have hMt : M * τ < g := by rw [lt_div_iff₀ hMpos] at hτg; linarith
    have hMe : M * τ = |x| * τ + (R + 1) * τ := by rw [hM_def]; ring
    linarith

/-! ## Compactness near the floor -/

/-- For every `δ > 0` there is `c > 0` such that every point of `S` below height `c` lies within
horizontal distance `δ` of a point of `S ∩ {z₂ = 0}`. -/
theorem floor_near {S : Set ℝ²} (hS : IsCompact S) (hS1 : ∀ z ∈ S, 0 ≤ z 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ c > 0, ∀ z ∈ S, z 1 < c → ∃ x, (!₂[x, 0] : ℝ²) ∈ S ∧ |z 0 - x| < δ := by
  set G := S ∩ {z : ℝ² | ∀ x, (!₂[x, 0] : ℝ²) ∈ S → δ ≤ |z 0 - x|} with hG_def
  have hcl : IsClosed {z : ℝ² | ∀ x, (!₂[x, 0] : ℝ²) ∈ S → δ ≤ |z 0 - x|} := by
    have e : {z : ℝ² | ∀ x, (!₂[x, 0] : ℝ²) ∈ S → δ ≤ |z 0 - x|} =
        ⋂ x ∈ {x : ℝ | (!₂[x, 0] : ℝ²) ∈ S}, {z : ℝ² | δ ≤ |z 0 - x|} := by
      ext z; simp
    rw [e]
    exact isClosed_biInter fun x _ => isClosed_le continuous_const (by fun_prop)
  have hGc : IsCompact G := hS.inter_right hcl
  rcases G.eq_empty_or_nonempty with hG | hG
  · refine ⟨1, one_pos, fun z hz _ => ?_⟩
    by_contra h
    push Not at h
    have : z ∈ G := ⟨hz, fun x hx => h x hx⟩
    rw [hG] at this
    exact this
  · obtain ⟨g, hg, hmin⟩ :=
      hGc.exists_isMinOn hG (show Continuous fun z : ℝ² => z 1 by fun_prop).continuousOn
    refine ⟨g 1, ?_, fun z hz hz1 => ?_⟩
    · rcases (hS1 g hg.1).eq_or_lt with h | h
      · exfalso
        have hg0 : (!₂[g 0, 0] : ℝ²) ∈ S := by
          have e : g = !₂[g 0, 0] := by rw [eq_pt g, ← h]; simp
          rw [← e]; exact hg.1
        have := hg.2 (g 0) hg0
        simp at this
        linarith
      · exact h
    · by_contra h
      push Not at h
      have := hmin ⟨hz, fun x hx => h x hx⟩
      simp only [mem_ofPred_eq] at this
      linarith

end L2073

end AngledSofa.Obtuse.PatternI.C2076
