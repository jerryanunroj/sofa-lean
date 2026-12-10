import SofaProof.Obtuse.PatternI.S1948Mono
import SofaProof.Obtuse.PatternI.S1948Area

/-!
# Theorem 19.4.8: the pointwise count

This file proves the counting inequality behind the proof of **Theorem 19.4.8** (defect
bound), point by point, away from a null set. It replaces the winding-number count of
Lemmas 19.4.3–19.4.5 by a direct case analysis along the corner path: each point is followed
to its first (or last) crossing of a wall, and the crossing is classified as an entry into a
wedge, a passage counted by `n_B` or `n_D` (Lemma 19.4.4), or a passage through one of the
fans `Φ`, `Ψ` of (19.10).

## Sets

* `tailB θ φ K = conv({X_α(φ)} ∪ B_K) ∖ B_K` and `tailD θ χ K`: the tail regions `R_B`, `R_D` of
  Lemma 19.2.2 (formed by the tangent-cap construction).
* `tailB' θ K a`, `tailD' θ K b`: the tail regions `R_{B'}`, `R_{D'}` at the adapted cuts, in
  the form given by Lemma 19.4.2.
* `lowB`, `lowD`: the lower fans `Φ(t, μ)` with `φ < t < a`, `μ₀(t) < μ < 0`, and
  `Ψ(t, λ)` with `b < t < χ`, `0 < λ < λ₀(t)`, between the corner path and the floor.
* `upA`, `upB`: the upper fans over `[a, b]` up to height `Y`.
* `penB`, `penD`: the passages counted by `n_B` and `n_D` in Lemma 19.4.4.
* `triW θ K t = W(t) ∩ {p₂ > 0}`, `boxS X Y`, `halfA θ K t = {A_z(t) > 0}`, `halfB θ K t`.
* `excS`: the exceptional null set (the lines of the cuts, the floor, the corner path and the
  two envelopes, as in Section 19.4).

## Main results

* `tailB_cases`, `tailD_cases`: the counting step of Lemma 19.4.4 and its reflection.
* `coreA`, `coreB`, `mixA`, `mixB`, `coreD`: the count on the core, from Lemma 19.4.5,
  Lemma 19.4.7 and the exclusion of upper overlap under (O) (proof of Theorem 19.4.8).
* `point_ineq` (in `S1948Count.lean`): the combined inequality of counting functions.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## The hypotheses of Theorem 19.4.8 -/

/-- The hypotheses of **Theorem 19.4.8** used in the count, at fixed cuts `φ < χ` and adapted
cuts `a < b`, together with Lemma 19.1.1 and the sign conditions defining the adapted cuts. -/
structure Hyp1948 (θ : ℝ) (K : Set ℝ²) (φ χ a b : ℝ) : Prop where
  hθ1 : π / 2 < θ
  hθπ : θ < π
  tight : IsTight θ K
  reg : IsRegularCapI θ K
  h11 : Lem1911 θ
  hφ : 0 < φ
  hφa : φ ≤ a
  hab : a < b
  hbχ : b ≤ χ
  hχ : χ < θ
  admA : AdmAl θ φ K
  admB : AdmBe θ χ K
  floor : ∀ t ∈ Icc φ χ, 0 ≤ cornerH θ K t
  top : ∀ t ∈ Icc a b, cornerH θ K t ≤ 1
  M : TwoTimeM θ K a b
  V : CondVI θ K a b
  O : CondOI θ K a b
  Fneg : ∀ t ∈ Ico φ a, armF θ K t < 0
  Gneg : ∀ t ∈ Ioc b χ, armG θ K t < 0

/-! ## The sets of the count -/

/-- The tail region `R_B = conv({X_α(φ)} ∪ B_K) ∖ B_K`. -/
def tailB (θ φ : ℝ) (K : Set ℝ²) : Set ℝ² :=
  convexHull ℝ (insert (footAl θ K φ) (Bcut θ φ K)) \ Bcut θ φ K

/-- The tail region `R_D = conv({X_β(χ)} ∪ D_K) ∖ D_K`. -/
def tailD (θ χ : ℝ) (K : Set ℝ²) : Set ℝ² :=
  convexHull ℝ (insert (footBe θ K χ) (DcutI χ K)) \ DcutI χ K

/-- `R_{B'}` at the adapted cut `a`, in the form of Lemma 19.4.2. -/
def tailB' (θ : ℝ) (K : Set ℝ²) (a : ℝ) : Set ℝ² :=
  {z | z ∈ K ∧ 0 < z 1 ∧ 0 < wallAz θ K z a ∧ ∃ t ∈ Ioo a θ, wallAz θ K z t < 0}

/-- `R_{D'}` at the adapted cut `b`, in the form of Lemma 19.4.2. -/
def tailD' (θ : ℝ) (K : Set ℝ²) (b : ℝ) : Set ℝ² :=
  {z | z ∈ K ∧ 0 < z 1 ∧ 0 < wallBz θ K z b ∧ ∃ t ∈ Ioo 0 b, wallBz θ K z t < 0}

/-- The lower `α`-fan over `(φ, a)`, between the corner path and the floor. -/
def lowB (θ : ℝ) (K : Set ℝ²) (φ a : ℝ) : Set ℝ² :=
  fanA θ K '' slab (Ioo φ a) (fun t => -(cornerH θ K t / sin (θ - t))) (fun _ => 0)

/-- The upper `α`-fan over `[a, b]`, up to the height `Y`. -/
def upA (θ : ℝ) (K : Set ℝ²) (a b Y : ℝ) : Set ℝ² :=
  fanA θ K '' slab (Icc a b) (fun _ => 0) (fun t => (Y - cornerH θ K t) / sin (θ - t))

/-- The passages `Φ(t, μ)`, `φ < t < θ`, `0 < μ < −sF(t)` counted by `n_B` (Lemma 19.4.4). -/
def penB (θ : ℝ) (K : Set ℝ²) (φ : ℝ) : Set ℝ² :=
  fanA θ K '' slab (Ioo φ θ) (fun _ => 0) (fun t => -(sin θ * armFc θ K t))

/-- The lower `β`-fan over `(b, χ)`, between the corner path and the floor. -/
def lowD (θ : ℝ) (K : Set ℝ²) (b χ : ℝ) : Set ℝ² :=
  fanB θ K '' slab (Ioo b χ) (fun _ => 0) (fun t => cornerH θ K t / sin t)

/-- The upper `β`-fan over `[a, b]`, up to the height `Y`. -/
def upB (θ : ℝ) (K : Set ℝ²) (a b Y : ℝ) : Set ℝ² :=
  fanB θ K '' slab (Icc a b) (fun t => (cornerH θ K t - Y) / sin t) (fun _ => 0)

/-- The passages `Ψ(t, λ)`, `0 < t < χ`, `sG(t) < λ < 0` counted by `n_D`. -/
def penD (θ : ℝ) (K : Set ℝ²) (χ : ℝ) : Set ℝ² :=
  fanB θ K '' slab (Ioo 0 χ) (fun t => sin θ * armGc θ K t) (fun _ => 0)

/-- The part `W(t) ∩ {p₂ > 0}` of the wedge above the floor. -/
def triW (θ : ℝ) (K : Set ℝ²) (t : ℝ) : Set ℝ² := wedgeS θ K t ∩ {z | 0 < z 1}

/-- The box `(−X, X) × (0, Y)`. -/
def boxS (X Y : ℝ) : Set ℝ² := {z | -X < z 0 ∧ z 0 < X ∧ 0 < z 1 ∧ z 1 < Y}

/-- The open half-plane `{A_z(t) > 0}`. -/
def halfA (θ : ℝ) (K : Set ℝ²) (t : ℝ) : Set ℝ² := {z | 0 < wallAz θ K z t}

/-- The open half-plane `{B_z(t) > 0}`. -/
def halfB (θ : ℝ) (K : Set ℝ²) (t : ℝ) : Set ℝ² := {z | 0 < wallBz θ K z t}

/-- The exceptional null set: the floor, the lines of the cuts, the corner path and the two
envelopes `μ = −sF`, `λ = sG` (Section 19.4). -/
def excS (θ : ℝ) (K : Set ℝ²) (φ χ a b : ℝ) : Set ℝ² :=
  {z | z 1 = 0} ∪ {z | wallAz θ K z φ = 0} ∪ {z | wallAz θ K z a = 0} ∪
    {z | wallAz θ K z b = 0} ∪ {z | wallBz θ K z a = 0} ∪ {z | wallBz θ K z b = 0} ∪
    {z | wallBz θ K z χ = 0} ∪ fanA θ K '' {p | p 0 ∈ Ioo 0 θ ∧ p 1 = 0} ∪
    fanA θ K '' {p | p 0 ∈ Ioo 0 θ ∧ p 1 = -(sin θ * armFc θ K (p 0))} ∪
    fanB θ K '' {p | p 0 ∈ Ioo 0 θ ∧ p 1 = sin θ * armGc θ K (p 0)}

/-- The facts carried by a point outside the exceptional set. -/
structure Gen (θ : ℝ) (K : Set ℝ²) (φ χ a b : ℝ) (z : ℝ²) : Prop where
  z1 : z 1 ≠ 0
  Aφ : wallAz θ K z φ ≠ 0
  Aa : wallAz θ K z a ≠ 0
  Ab : wallAz θ K z b ≠ 0
  Ba : wallBz θ K z a ≠ 0
  Bb : wallBz θ K z b ≠ 0
  Bχ : wallBz θ K z χ ≠ 0
  corner : ∀ t ∈ Ioo 0 θ, z ≠ innerC θ K t
  envA : ∀ t ∈ Ioo 0 θ, z ≠ innerC θ K t + (-(sin θ * armF θ K t)) • v (al θ t)
  envB : ∀ t ∈ Ioo 0 θ, z ≠ innerC θ K t + (sin θ * armG θ K t) • v (be t)

theorem gen_of_not_mem {φ χ a b : ℝ} {z : ℝ²} (hz : z ∉ excS θ K φ χ a b) :
    Gen θ K φ χ a b z := by
  simp only [excS, mem_union, mem_setOf_eq, not_or] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hz
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_⟩
  · intro t ht he
    exact h8 ⟨!₂[t, 0], by simp [ht.1, ht.2], by simp [he]⟩
  · intro t ht he
    refine h9 ⟨!₂[t, -(sin θ * armF θ K t)], ?_, by simp [he]⟩
    simp [ht.1, ht.2, armFc_eq (Ioo_subset_Icc_self ht)]
  · intro t ht he
    refine h10 ⟨!₂[t, sin θ * armG θ K t], ?_, by simp [he]⟩
    simp [ht.1, ht.2, armGc_eq (Ioo_subset_Icc_self ht)]

theorem mem_fanA_slab {I : Set ℝ} {lo hi : ℝ → ℝ} {t μ : ℝ} (ht : t ∈ I) (h1 : lo t < μ)
    (h2 : μ < hi t) : innerC θ K t + μ • v (al θ t) ∈ fanA θ K '' slab I lo hi :=
  ⟨!₂[t, μ], by simp [slab, ht, h1, h2], by simp⟩

theorem mem_fanB_slab {I : Set ℝ} {lo hi : ℝ → ℝ} {t μ : ℝ} (ht : t ∈ I) (h1 : lo t < μ)
    (h2 : μ < hi t) : innerC θ K t + μ • v (be t) ∈ fanB θ K '' slab I lo hi :=
  ⟨!₂[t, μ], by simp [slab, ht, h1, h2], by simp⟩

/-! ## The tails -/

theorem convex_ge_inner (w : ℝ²) (c : ℝ) : Convex ℝ {p : ℝ² | c ≤ ⟪p, w⟫} := by
  intro x hx y hy a b ha hb hab
  have hx' : c ≤ ⟪x, w⟫ := hx
  have hy' : c ≤ ⟪y, w⟫ := hy
  show c ≤ ⟪a • x + b • y, w⟫
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]

theorem convex_floor' : Convex ℝ {p : ℝ² | 0 ≤ p 1} := by
  have h := convex_ge_inner (u (π / 2)) 0
  simpa only [inner_u_pi_div_two] using h

theorem wallAz_top (hK : IsCapI θ K) (hθ1 : π / 2 < θ) (hθπ : θ < π) (z : ℝ²) :
    wallAz θ K z θ = z 1 := by
  rw [wallAz_eq hθ1 hθπ, al_self, hK.supp_top, inner_u_pi_div_two]; ring

theorem wallBz_zero (hK : IsCapI θ K) (hθ1 : π / 2 < θ) (hθπ : θ < π) (z : ℝ²) :
    wallBz θ K z 0 = z 1 := by
  rw [wallBz_eq hθ1 hθπ, be_zero, hK.supp_top, inner_u_pi_div_two]; ring

theorem mem_hpB_iff (hθ1 : π / 2 < θ) (hθπ : θ < π) (z : ℝ²) (t : ℝ) :
    z ∈ hpB θ K t ↔ 0 ≤ wallAz θ K z t := by
  simp only [hpB, mem_setOf_eq, wallAz_eq hθ1 hθπ]; constructor <;> intro h <;> linarith

theorem mem_hpD_iff (hθ1 : π / 2 < θ) (hθπ : θ < π) (z : ℝ²) (t : ℝ) :
    z ∈ hpD K t ↔ 0 ≤ wallBz θ K z t := by
  simp only [hpD, mem_setOf_eq, wallBz_eq hθ1 hθπ]; constructor <;> intro h <;> linarith

theorem wallAz_footAl (θ : ℝ) (K : Set ℝ²) (t : ℝ) : wallAz θ K (footAl θ K t) t = 0 := by
  simp [wallAz, footAl, inner_smul_left, inner_v_u]

theorem wallBz_footBe (θ : ℝ) (K : Set ℝ²) (t : ℝ) : wallBz θ K (footBe θ K t) t = 0 := by
  simp [wallBz, footBe, inner_smul_left, inner_v_u]

theorem footAl_one {t : ℝ} (h : sin (θ - t) ≠ 0) : footAl θ K t 1 = 0 := by
  simp only [footAl, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v_coord_one, cos_al]
  unfold cornerH; field_simp; ring

theorem footBe_one {t : ℝ} (h : sin t ≠ 0) : footBe θ K t 1 = 0 := by
  simp only [footBe, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_coord_one, cos_be]
  unfold cornerH; field_simp; ring

/-- Points of `R_B`: they lie in `K`, above the floor, on the nonnegative side of the cut line
`Π_α`, and on the negative side of some inner wall `A(t) < 0` with `φ < t < θ`
(Lemma 19.4.2). -/
theorem tailB_sub {φ : ℝ} (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) (hφ0 : 0 < φ)
    (hφθ : φ < θ) (hadm : AdmAl θ φ K) {z : ℝ²} (hz : z ∈ tailB θ φ K) :
    z ∈ K ∧ 0 ≤ z 1 ∧ 0 ≤ wallAz θ K z φ ∧ ∃ t ∈ Ioo φ θ, wallAz θ K z t < 0 := by
  have hs : sin (θ - φ) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  set T : Set ℝ² := K ∩ {p | 0 ≤ wallAz θ K p φ} ∩ {p | 0 ≤ p 1}
  have hTc : Convex ℝ T := by
    refine (hK.convex.inter ?_).inter ?_
    · have : {p : ℝ² | 0 ≤ wallAz θ K p φ} = hpB θ K φ := by
        ext p; exact (mem_hpB_iff hθ1 hθπ p φ).symm
      rw [this]; exact convex_ge_inner _ _
    · exact convex_floor'
  have hsub : insert (footAl θ K φ) (Bcut θ φ K) ⊆ T := by
    refine insert_subset ⟨⟨hadm.foot, ?_⟩, ?_⟩ ?_
    · show 0 ≤ wallAz θ K (footAl θ K φ) φ; rw [wallAz_footAl]
    · show 0 ≤ footAl θ K φ 1; rw [footAl_one hs]
    · intro p hp
      have hp' := mem_iInter₂.1 hp.2
      refine ⟨⟨hp.1, (mem_hpB_iff hθ1 hθπ p φ).1 (hp' φ ⟨le_rfl, hφθ.le⟩)⟩, ?_⟩
      have := (mem_hpB_iff hθ1 hθπ p θ).1 (hp' θ ⟨hφθ.le, le_rfl⟩)
      rw [wallAz_top hK hθ1 hθπ] at this
      exact this
  obtain ⟨⟨hzK, hzφ⟩, hz1⟩ := convexHull_min hsub hTc hz.1
  refine ⟨hzK, hz1, hzφ, ?_⟩
  have : ¬ ∀ t ∈ Icc φ θ, z ∈ hpB θ K t := fun h => hz.2 ⟨hzK, mem_iInter₂.2 h⟩
  push Not at this
  obtain ⟨t, ht, hzt⟩ := this
  rw [mem_hpB_iff hθ1 hθπ, not_le] at hzt
  refine ⟨t, ⟨?_, ?_⟩, hzt⟩
  · rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h] at hzt; exact absurd hzφ (not_le.2 hzt)
    · exact h
  · rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, wallAz_top hK hθ1 hθπ] at hzt; exact absurd hz1 (not_le.2 hzt)
    · exact h

/-- Points of `R_D` (the reflection of `tailB_sub`). -/
theorem tailD_sub {χ : ℝ} (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) (hχ0 : 0 < χ)
    (hχθ : χ < θ) (hadm : AdmBe θ χ K) {z : ℝ²} (hz : z ∈ tailD θ χ K) :
    z ∈ K ∧ 0 ≤ z 1 ∧ 0 ≤ wallBz θ K z χ ∧ ∃ t ∈ Ioo 0 χ, wallBz θ K z t < 0 := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hχ0 (by linarith)).ne'
  set T : Set ℝ² := K ∩ {p | 0 ≤ wallBz θ K p χ} ∩ {p | 0 ≤ p 1}
  have hTc : Convex ℝ T := by
    refine (hK.convex.inter ?_).inter ?_
    · have : {p : ℝ² | 0 ≤ wallBz θ K p χ} = hpD K χ := by
        ext p; exact (mem_hpD_iff hθ1 hθπ p χ).symm
      rw [this]; exact convex_ge_inner _ _
    · exact convex_floor'
  have hsub : insert (footBe θ K χ) (DcutI χ K) ⊆ T := by
    refine insert_subset ⟨⟨hadm.foot, ?_⟩, ?_⟩ ?_
    · show 0 ≤ wallBz θ K (footBe θ K χ) χ; rw [wallBz_footBe]
    · show 0 ≤ footBe θ K χ 1; rw [footBe_one hs]
    · intro p hp
      have hp' := mem_iInter₂.1 hp.2
      refine ⟨⟨hp.1, (mem_hpD_iff hθ1 hθπ p χ).1 (hp' χ ⟨hχ0.le, le_rfl⟩)⟩, ?_⟩
      have := (mem_hpD_iff hθ1 hθπ p 0).1 (hp' 0 ⟨le_rfl, hχ0.le⟩)
      rw [wallBz_zero hK hθ1 hθπ] at this
      exact this
  obtain ⟨⟨hzK, hzχ⟩, hz1⟩ := convexHull_min hsub hTc hz.1
  refine ⟨hzK, hz1, hzχ, ?_⟩
  have : ¬ ∀ t ∈ Icc 0 χ, z ∈ hpD K t := fun h => hz.2 ⟨hzK, mem_iInter₂.2 h⟩
  push Not at this
  obtain ⟨t, ht, hzt⟩ := this
  rw [mem_hpD_iff hθ1 hθπ, not_le] at hzt
  refine ⟨t, ⟨?_, ?_⟩, hzt⟩
  · rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, wallBz_zero hK hθ1 hθπ] at hzt; exact absurd hz1 (not_le.2 hzt)
    · exact h
  · rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h] at hzt; exact absurd hzχ (not_le.2 hzt)
    · exact h

/-- **The count of Lemma 19.4.4** (moving a cut). A point of `R_B` outside the exceptional set
lies in the lower fan between `φ` and `a` (an entry into a wedge before the new cut), or in
`R_{B'} ∩ N(K)` (an entry after the new cut), or is a passage counted by `n_B`. The point is
followed to the first zero `τ` of `A_z` after `φ`; there `z = q(τ) + μ v_α(τ)` and
`A_z'(τ) = sF(τ) + μ ≤ 0`. -/
theorem tailB_cases {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hz : z ∈ tailB θ φ K)
    (hg : Gen θ K φ χ a b z) :
    z ∈ lowB θ K φ a ∨ z ∈ tailB' θ K a ∩ nicheI θ K ∨ z ∈ penB θ K φ := by
  have hC := H.reg.isCap
  obtain ⟨hzK, hz1, hAφ, t0, ht0, hAt0⟩ :=
    tailB_sub H.hθ1 H.hθπ hC H.hφ (by linarith [H.hφa, H.hab, H.hbχ, H.hχ]) H.admA hz
  have hz1' : 0 < z 1 := lt_of_le_of_ne hz1 (Ne.symm hg.z1)
  have hAφ' : 0 < wallAz θ K z φ := lt_of_le_of_ne hAφ (Ne.symm hg.Aφ)
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, H.hθ1]) H.hθπ
  have hcont : ContinuousOn (wallAz θ K z) (Icc φ t0) :=
    (continuous_wallAz H.hθ1 H.hθπ hC.isCompact hC.nonempty z).continuousOn
  obtain ⟨τ, hτ, hAτ, hpos⟩ := exists_first_zero ht0.1.le hcont hAφ' hAt0.le
  have hτI : τ ∈ Ioo 0 θ := ⟨by linarith [H.hφ, hτ.1], by linarith [hτ.2, ht0.2]⟩
  have hzeq : z = innerC θ K τ + ⟪z - innerC θ K τ, v (al θ τ)⟫ • v (al θ τ) :=
    eq_add_v_al_of_wallAz hAτ
  set μ := ⟪z - innerC θ K τ, v (al θ τ)⟫ with hμ
  have hz1e : z 1 = cornerH θ K τ + μ * sin (θ - τ) := by
    conv_lhs => rw [hzeq]
    rw [add_v_al_one]; rfl
  have hBτ : wallBz θ K z τ = sin θ * μ := by
    conv_lhs => rw [hzeq]
    rw [wallBz_add_v_al]
  have hD : HasDerivAt (fun s => wallAz θ K z s) (sin θ * armF θ K τ + μ) τ :=
    hasDerivAt_wallAz_reg H.hθ1 H.hθπ H.reg z hτI
  have hDle : sin θ * armF θ K τ + μ ≤ 0 := by
    by_contra hc; push Not at hc
    obtain ⟨t, ht, htI⟩ := ((ev_left_lt hD hc).and (Ioo_mem_nhdsLT hτ.1)).exists
    rw [hAτ] at ht
    have := hpos t ⟨htI.1.le, htI.2⟩
    linarith
  have hDne : sin θ * armF θ K τ + μ ≠ 0 := by
    intro h0; apply hg.envA τ hτI
    conv_lhs => rw [hzeq]
    rw [show μ = -(sin θ * armF θ K τ) by linarith]
  have hDlt : sin θ * armF θ K τ + μ < 0 := lt_of_le_of_ne hDle hDne
  have hμ0 : μ ≠ 0 := by
    intro h0; apply hg.corner τ hτI
    conv_lhs => rw [hzeq]
    rw [h0, zero_smul, add_zero]
  have hs2 : 0 < sin (θ - τ) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hτI.2]) (by linarith [hτI.1, H.hθπ])
  rcases lt_or_gt_of_ne hμ0 with hμn | hμp
  · by_cases hτa : τ < a
    · left
      rw [hzeq]
      refine mem_fanA_slab ⟨hτ.1, hτa⟩ ?_ hμn
      rw [neg_div', div_lt_iff₀ hs2]
      linarith
    · push Not at hτa
      have haτ : a < τ := lt_of_le_of_ne hτa (fun h => hg.Aa (h ▸ hAτ))
      right; left
      have hAa : 0 < wallAz θ K z a := hpos a ⟨H.hφa, haτ⟩
      have hev := wedge_right_of_crossA H.hθ1 H.hθπ H.reg hτI hAτ
        (by rw [hBτ]; exact mul_neg_of_pos_of_neg hs hμn) hDlt
      obtain ⟨t, ht, htI⟩ := (hev.and (Ioo_mem_nhdsGT hτI.2)).exists
      have hA : wallAz θ K z t < 0 := ((mem_wedgeS_iff H.hθ1 H.hθπ K z t).1 ht).1
      exact ⟨⟨hzK, hz1', hAa, t, ⟨haτ.trans htI.1, htI.2⟩, hA⟩,
        mem_niche_of_wedge ⟨by linarith [hτI.1, htI.1], htI.2.le⟩ ht⟩
  · right; right
    rw [hzeq]
    refine mem_fanA_slab ⟨hτ.1, hτI.2⟩ hμp ?_
    rw [armFc_eq ⟨hτI.1.le, hτI.2.le⟩]; linarith

/-- The reflection of `tailB_cases` (the reflected Lemma 19.4.4), following the last zero `σ`
of `B_z` before `χ`; there `z = q(σ) + λ v_β(σ)` and `B_z'(σ) = λ − sG(σ) ≥ 0`. -/
theorem tailD_cases {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hz : z ∈ tailD θ χ K)
    (hg : Gen θ K φ χ a b z) :
    z ∈ lowD θ K b χ ∨ z ∈ tailD' θ K b ∩ nicheI θ K ∨ z ∈ penD θ K χ := by
  have hC := H.reg.isCap
  obtain ⟨hzK, hz1, hBχ, t0, ht0, hBt0⟩ :=
    tailD_sub H.hθ1 H.hθπ hC (by linarith [H.hφ, H.hφa, H.hab, H.hbχ]) H.hχ H.admB hz
  have hz1' : 0 < z 1 := lt_of_le_of_ne hz1 (Ne.symm hg.z1)
  have hBχ' : 0 < wallBz θ K z χ := lt_of_le_of_ne hBχ (Ne.symm hg.Bχ)
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, H.hθ1]) H.hθπ
  have hcont : ContinuousOn (wallBz θ K z) (Icc t0 χ) :=
    (continuous_wallBz H.hθ1 H.hθπ hC.isCompact hC.nonempty z).continuousOn
  obtain ⟨σ, hσ, hBσ, hpos⟩ := exists_last_zero ht0.2.le hcont hBt0.le hBχ'
  have hσI : σ ∈ Ioo 0 θ := ⟨by linarith [ht0.1, hσ.1], by linarith [hσ.2, H.hχ]⟩
  have hzeq : z = innerC θ K σ + ⟪z - innerC θ K σ, v (be σ)⟫ • v (be σ) :=
    eq_add_v_be_of_wallBz hBσ
  set l := ⟪z - innerC θ K σ, v (be σ)⟫ with hl
  have hz1e : z 1 = cornerH θ K σ - l * sin σ := by
    conv_lhs => rw [hzeq]
    rw [add_v_be_one]; rfl
  have hAσ : wallAz θ K z σ = -(sin θ * l) := by
    conv_lhs => rw [hzeq]
    rw [wallAz_add_v_be]
  have hD : HasDerivAt (fun s => wallBz θ K z s) (l - sin θ * armG θ K σ) σ :=
    hasDerivAt_wallBz_reg H.hθ1 H.hθπ H.reg z hσI
  have hDge : 0 ≤ l - sin θ * armG θ K σ := by
    by_contra hc; push Not at hc
    obtain ⟨t, ht, htI⟩ := ((ev_right_lt hD hc).and (Ioo_mem_nhdsGT hσ.2)).exists
    rw [hBσ] at ht
    have := hpos t ⟨htI.1, htI.2.le⟩
    linarith
  have hDne : l - sin θ * armG θ K σ ≠ 0 := by
    intro h0; apply hg.envB σ hσI
    conv_lhs => rw [hzeq]
    rw [show l = sin θ * armG θ K σ by linarith]
  have hDgt : 0 < l - sin θ * armG θ K σ := lt_of_le_of_ne hDge (Ne.symm hDne)
  have hl0 : l ≠ 0 := by
    intro h0; apply hg.corner σ hσI
    conv_lhs => rw [hzeq]
    rw [h0, zero_smul, add_zero]
  have hs1 : 0 < sin σ := sin_pos_of_pos_of_lt_pi hσI.1 (by linarith [hσI.2, H.hθπ])
  rcases lt_or_gt_of_ne hl0 with hln | hlp
  · right; right
    rw [hzeq]
    refine mem_fanB_slab ⟨by linarith [ht0.1, hσ.1], hσ.2⟩ ?_ hln
    rw [armGc_eq ⟨hσI.1.le, hσI.2.le⟩]; linarith
  · by_cases hbσ : b < σ
    · left
      rw [hzeq]
      refine mem_fanB_slab ⟨hbσ, hσ.2⟩ hlp ?_
      rw [lt_div_iff₀ hs1]
      linarith
    · push Not at hbσ
      have hσb : σ < b := lt_of_le_of_ne hbσ (fun h => hg.Bb (h ▸ hBσ))
      right; left
      have hBb : 0 < wallBz θ K z b := hpos b ⟨hσb, H.hbχ⟩
      have hev := wedge_left_of_crossB H.hθ1 H.hθπ H.reg hσI hBσ
        (by rw [hAσ]; nlinarith) hDgt
      obtain ⟨t, ht, htI⟩ := (hev.and (Ioo_mem_nhdsLT hσI.1)).exists
      have hB : wallBz θ K z t < 0 := ((mem_wedgeS_iff H.hθ1 H.hθπ K z t).1 ht).2
      exact ⟨⟨hzK, hz1', hBb, t, ⟨htI.1, htI.2.trans hσb⟩, hB⟩,
        mem_niche_of_wedge ⟨htI.1.le, by linarith [htI.2, hσI.2]⟩ ht⟩

/-! ## The core -/

/-- A point of a wedge `W(t)`, `a ≤ t ≤ b`, above the floor lies in `K ∩ N(K)`, by
Lemma 19.4.7 with (H) and (V). -/
theorem mem_K_of_wedge {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {t : ℝ} (ht : t ∈ Icc a b)
    {z : ℝ²} (hz : z ∈ wedgeS θ K t) (hz1 : 0 < z 1) : z ∈ K ∩ nicheI θ K := by
  have ht0 : 0 < t := by linarith [H.hφ, H.hφa, ht.1]
  have htθ : t < θ := by linarith [H.hbχ, H.hχ, ht.2]
  have hq := wedge_below H.hθ1 H.hθπ ⟨ht0.le, htθ.le⟩ hz
  refine ⟨wedge_sub_cap H.hθ1 H.hθπ H.h11 H.tight H.reg ht0 htθ (by linarith) (H.top t ht)
    (H.V t ht).1 (H.V t ht).2 hz hz1, mem_niche_of_wedge ⟨ht0.le, htθ.le⟩ hz⟩

theorem triW_sub {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    triW θ K t ⊆ K ∩ nicheI θ K := fun _ hz => mem_K_of_wedge H ht hz.1 hz.2

/-- Common data at a zero `τ ∈ (0, θ)` of `A_z`: `z = q(τ) + μ v_α(τ)`. -/
theorem alpha_zero_data {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} {τ : ℝ}
    (hτI : τ ∈ Ioo 0 θ) (hAτ : wallAz θ K z τ = 0) (hg : Gen θ K φ χ a b z) :
    ∃ μ : ℝ, ⟪z - innerC θ K τ, v (al θ τ)⟫ = μ ∧
      z = innerC θ K τ + μ • v (al θ τ) ∧ z 1 = cornerH θ K τ + μ * sin (θ - τ) ∧
      wallBz θ K z τ = sin θ * μ ∧ μ ≠ 0 ∧ sin θ * armF θ K τ + μ ≠ 0 ∧
      HasDerivAt (fun s => wallAz θ K z s) (sin θ * armF θ K τ + μ) τ := by
  have hzeq : z = innerC θ K τ + ⟪z - innerC θ K τ, v (al θ τ)⟫ • v (al θ τ) :=
    eq_add_v_al_of_wallAz hAτ
  refine ⟨⟪z - innerC θ K τ, v (al θ τ)⟫, rfl, hzeq, ?_, ?_, ?_, ?_,
    hasDerivAt_wallAz_reg H.hθ1 H.hθπ H.reg z hτI⟩
  · conv_lhs => rw [hzeq]
    rw [add_v_al_one]; rfl
  · conv_lhs => rw [hzeq]
    rw [wallBz_add_v_al]
  · intro h0; apply hg.corner τ hτI
    conv_lhs => rw [hzeq]
    rw [h0, zero_smul, add_zero]
  · intro h0; apply hg.envA τ hτI
    conv_lhs => rw [hzeq]
    rw [show ⟪z - innerC θ K τ, v (al θ τ)⟫ = -(sin θ * armF θ K τ) by linarith]

/-- Common data at a zero `σ ∈ (0, θ)` of `B_z`: `z = q(σ) + λ v_β(σ)`. -/
theorem beta_zero_data {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} {σ : ℝ}
    (hσI : σ ∈ Ioo 0 θ) (hBσ : wallBz θ K z σ = 0) (hg : Gen θ K φ χ a b z) :
    ∃ l : ℝ, ⟪z - innerC θ K σ, v (be σ)⟫ = l ∧
      z = innerC θ K σ + l • v (be σ) ∧ z 1 = cornerH θ K σ - l * sin σ ∧
      wallAz θ K z σ = -(sin θ * l) ∧ l ≠ 0 ∧ l - sin θ * armG θ K σ ≠ 0 ∧
      HasDerivAt (fun s => wallBz θ K z s) (l - sin θ * armG θ K σ) σ := by
  have hzeq : z = innerC θ K σ + ⟪z - innerC θ K σ, v (be σ)⟫ • v (be σ) :=
    eq_add_v_be_of_wallBz hBσ
  refine ⟨⟪z - innerC θ K σ, v (be σ)⟫, rfl, hzeq, ?_, ?_, ?_, ?_,
    hasDerivAt_wallBz_reg H.hθ1 H.hθπ H.reg z hσI⟩
  · conv_lhs => rw [hzeq]
    rw [add_v_be_one]; rfl
  · conv_lhs => rw [hzeq]
    rw [wallAz_add_v_be]
  · intro h0; apply hg.corner σ hσI
    conv_lhs => rw [hzeq]
    rw [h0, zero_smul, add_zero]
  · intro h0; apply hg.envB σ hσI
    conv_lhs => rw [hzeq]
    rw [show ⟪z - innerC θ K σ, v (be σ)⟫ = sin θ * armG θ K σ by linarith]

theorem Hyp1948.a_pos {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) : 0 < a := by
  linarith [H.hφ, H.hφa]

theorem Hyp1948.b_lt {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) : b < θ := by
  linarith [H.hbχ, H.hχ]

theorem Hyp1948.sin_pos {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, H.hθ1]) H.hθπ

theorem Hyp1948.mem_Ioo {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    t ∈ Ioo 0 θ := ⟨by linarith [H.a_pos, ht.1], by linarith [H.b_lt, ht.2]⟩

theorem Hyp1948.contA {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) (z : ℝ²) (s : Set ℝ) :
    ContinuousOn (wallAz θ K z) s :=
  (continuous_wallAz H.hθ1 H.hθπ H.reg.isCap.isCompact H.reg.isCap.nonempty z).continuousOn

theorem Hyp1948.contB {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) (z : ℝ²) (s : Set ℝ) :
    ContinuousOn (wallBz θ K z) s :=
  (continuous_wallBz H.hθ1 H.hθπ H.reg.isCap.isCompact H.reg.isCap.nonempty z).continuousOn

theorem mem_upA {φ χ a b Y : ℝ} (H : Hyp1948 θ K φ χ a b) {τ μ : ℝ} (hτ : τ ∈ Icc a b)
    (hμ : 0 < μ) (hz : cornerH θ K τ + μ * sin (θ - τ) < Y) :
    innerC θ K τ + μ • v (al θ τ) ∈ upA θ K a b Y := by
  have hτI := H.mem_Ioo hτ
  have hs2 : 0 < sin (θ - τ) := sin_pos_of_pos_of_lt_pi (by linarith [hτI.2]) (by linarith [hτI.1, H.hθπ])
  refine mem_fanA_slab hτ hμ ?_
  rw [lt_div_iff₀ hs2]; linarith

theorem mem_upB {φ χ a b Y : ℝ} (H : Hyp1948 θ K φ χ a b) {σ l : ℝ} (hσ : σ ∈ Icc a b)
    (hl : l < 0) (hz : cornerH θ K σ - l * sin σ < Y) :
    innerC θ K σ + l • v (be σ) ∈ upB θ K a b Y := by
  have hσI := H.mem_Ioo hσ
  have hs1 : 0 < sin σ := sin_pos_of_pos_of_lt_pi hσI.1 (by linarith [hσI.2, H.hθπ])
  refine mem_fanB_slab hσ ?_ hl
  rw [div_lt_iff₀ hs1]; linarith

/-- Lemma 19.4.3 on the core, for the `α`-wall: if `A_z(a) < 0 < A_z(b)`, the last zero `τ`
of `A_z` in `[a, b]` has `A_z'(τ) > 0`. If `z` lies above the corner of time `τ` it is in the
upper fan; otherwise it left a wedge `W(t)` just before `τ`, so it lies in `K ∩ N(K)` by
Lemma 19.4.7. -/
theorem coreA {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hzb : z ∈ boxS X Y)
    (hg : Gen θ K φ χ a b z) (hAa : ¬ 0 < wallAz θ K z a) (hAb : 0 < wallAz θ K z b) :
    z ∈ upA θ K a b Y ∨ z ∈ K ∩ nicheI θ K := by
  have hAa' : wallAz θ K z a < 0 := lt_of_le_of_ne (not_lt.1 hAa) hg.Aa
  obtain ⟨τ, hτ, hAτ, hpos⟩ := exists_last_zero H.hab.le (H.contA z _) hAa'.le hAb
  have haτ : a < τ := lt_of_le_of_ne hτ.1 (fun h => by rw [← h] at hAτ; linarith)
  have hτab : τ ∈ Icc a b := ⟨hτ.1, hτ.2.le⟩
  have hτI := H.mem_Ioo hτab
  obtain ⟨μ, hμd, hzeq, hz1e, hBτ, hμ0, hDne, hD⟩ := alpha_zero_data H hτI hAτ hg
  have hDge : 0 ≤ sin θ * armF θ K τ + μ := by
    by_contra hc; push Not at hc
    obtain ⟨t, ht, htI⟩ := ((ev_right_lt hD hc).and (Ioo_mem_nhdsGT hτ.2)).exists
    rw [hAτ] at ht
    have := hpos t ⟨htI.1, htI.2.le⟩
    linarith
  have hDgt := lt_of_le_of_ne hDge (Ne.symm hDne)
  rcases lt_or_gt_of_ne hμ0 with hμn | hμp
  · right
    have hev := wedge_left_of_crossA H.hθ1 H.hθπ H.reg hτI hAτ
      (by rw [hBτ]; exact mul_neg_of_pos_of_neg H.sin_pos hμn) (by rw [hμd]; exact hDgt)
    obtain ⟨t, ht, htI⟩ := (hev.and (Ioo_mem_nhdsLT haτ)).exists
    exact mem_K_of_wedge H ⟨htI.1.le, by linarith [htI.2, hτ.2]⟩ ht hzb.2.2.1
  · left
    rw [hzeq]
    exact mem_upA H hτab hμp (by rw [← hz1e]; exact hzb.2.2.2)

/-- The reflection of `coreA` for the `β`-wall: if `B_z(b) < 0 < B_z(a)`, follow the first
zero of `B_z` in `[a, b]`. -/
theorem coreB {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hzb : z ∈ boxS X Y)
    (hg : Gen θ K φ χ a b z) (hBb : ¬ 0 < wallBz θ K z b) (hBa : 0 < wallBz θ K z a) :
    z ∈ upB θ K a b Y ∨ z ∈ K ∩ nicheI θ K := by
  have hBb' : wallBz θ K z b < 0 := lt_of_le_of_ne (not_lt.1 hBb) hg.Bb
  obtain ⟨σ, hσ, hBσ, hpos⟩ := exists_first_zero H.hab.le (H.contB z _) hBa hBb'.le
  have hσb : σ < b := lt_of_le_of_ne hσ.2 (fun h => by rw [h] at hBσ; linarith)
  have hσab : σ ∈ Icc a b := ⟨hσ.1.le, hσ.2⟩
  have hσI := H.mem_Ioo hσab
  obtain ⟨l, hld, hzeq, hz1e, hAσ, hl0, hDne, hD⟩ := beta_zero_data H hσI hBσ hg
  have hDle : l - sin θ * armG θ K σ ≤ 0 := by
    by_contra hc; push Not at hc
    obtain ⟨t, ht, htI⟩ := ((ev_left_lt hD hc).and (Ioo_mem_nhdsLT hσ.1)).exists
    rw [hBσ] at ht
    have := hpos t ⟨htI.1.le, htI.2⟩
    linarith
  have hDlt := lt_of_le_of_ne hDle hDne
  rcases lt_or_gt_of_ne hl0 with hln | hlp
  · left
    rw [hzeq]
    exact mem_upB H hσab hln (by rw [← hz1e]; exact hzb.2.2.2)
  · right
    have hev := wedge_right_of_crossB H.hθ1 H.hθπ H.reg hσI hBσ
      (by rw [hAσ]; nlinarith [H.sin_pos]) (by rw [hld]; exact hDlt)
    obtain ⟨t, ht, htI⟩ := (hev.and (Ioo_mem_nhdsGT hσb)).exists
    exact mem_K_of_wedge H ⟨by linarith [htI.1, hσ.1], htI.2.le⟩ ht hzb.2.2.1

/-- The mixed region of Lemma 19.4.5: if `A_z(a) < 0 < A_z(b)` and `B_z(b) > 0`, then `z` lies
in one of the two upper fans. -/
theorem mixA {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hzb : z ∈ boxS X Y)
    (hg : Gen θ K φ χ a b z) (hAa : ¬ 0 < wallAz θ K z a) (hBb : 0 < wallBz θ K z b)
    (hAb : 0 < wallAz θ K z b) : z ∈ upA θ K a b Y ∨ z ∈ upB θ K a b Y := by
  have hAa' : wallAz θ K z a < 0 := lt_of_le_of_ne (not_lt.1 hAa) hg.Aa
  obtain ⟨τ, hτ, hAτ, hpos⟩ := exists_last_zero H.hab.le (H.contA z _) hAa'.le hAb
  have hτab : τ ∈ Icc a b := ⟨hτ.1, hτ.2.le⟩
  have hτI := H.mem_Ioo hτab
  obtain ⟨μ, -, hzeq, hz1e, hBτ, hμ0, -, -⟩ := alpha_zero_data H hτI hAτ hg
  rcases lt_or_gt_of_ne hμ0 with hμn | hμp
  · right
    have hBτ' : wallBz θ K z τ < 0 := by rw [hBτ]; exact mul_neg_of_pos_of_neg H.sin_pos hμn
    obtain ⟨σ, hσ, hBσ, -⟩ := exists_last_zero hτ.2.le (H.contB z _) hBτ'.le hBb
    have hτσ : τ < σ := lt_of_le_of_ne hσ.1 (fun h => by rw [← h] at hBσ; linarith)
    have hσab : σ ∈ Icc a b := ⟨hτ.1.trans hσ.1, hσ.2.le⟩
    obtain ⟨l, -, hzeq', hz1e', hAσ, -, -, -⟩ := beta_zero_data H (H.mem_Ioo hσab) hBσ hg
    have hAσ' : 0 < wallAz θ K z σ := hpos σ ⟨hτσ, hσ.2.le⟩
    have hln : l < 0 := by rw [hAσ] at hAσ'; nlinarith [H.sin_pos]
    rw [hzeq']
    exact mem_upB H hσab hln (by rw [← hz1e']; exact hzb.2.2.2)
  · left
    rw [hzeq]
    exact mem_upA H hτab hμp (by rw [← hz1e]; exact hzb.2.2.2)

/-- The reflection of `mixA`: if `B_z(b) < 0 < B_z(a)` and `A_z(a) > 0`, then `z` lies in one of
the two upper fans. -/
theorem mixB {φ χ a b X Y : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hzb : z ∈ boxS X Y)
    (hg : Gen θ K φ χ a b z) (hAa : 0 < wallAz θ K z a) (hBb : ¬ 0 < wallBz θ K z b)
    (hBa : 0 < wallBz θ K z a) : z ∈ upA θ K a b Y ∨ z ∈ upB θ K a b Y := by
  have hBb' : wallBz θ K z b < 0 := lt_of_le_of_ne (not_lt.1 hBb) hg.Bb
  obtain ⟨σ, hσ, hBσ, hpos⟩ := exists_first_zero H.hab.le (H.contB z _) hBa hBb'.le
  have hσab : σ ∈ Icc a b := ⟨hσ.1.le, hσ.2⟩
  have hσI := H.mem_Ioo hσab
  obtain ⟨l, -, hzeq, hz1e, hAσ, hl0, -, -⟩ := beta_zero_data H hσI hBσ hg
  rcases lt_or_gt_of_ne hl0 with hln | hlp
  · right
    rw [hzeq]
    exact mem_upB H hσab hln (by rw [← hz1e]; exact hzb.2.2.2)
  · left
    have hAσ' : wallAz θ K z σ < 0 := by rw [hAσ]; nlinarith [H.sin_pos]
    obtain ⟨τ, hτ, hAτ, -⟩ := exists_first_zero hσ.1.le (H.contA z _) hAa hAσ'.le
    have hτσ : τ < σ := lt_of_le_of_ne hτ.2 (fun h => by rw [h] at hAτ; linarith)
    have hτab : τ ∈ Icc a b := ⟨hτ.1.le, hτσ.le.trans hσ.2⟩
    obtain ⟨μ, -, hzeq', hz1e', hBτ, -, -, -⟩ := alpha_zero_data H (H.mem_Ioo hτab) hAτ hg
    have hBτ' : 0 < wallBz θ K z τ := hpos τ ⟨hτ.1.le, hτσ⟩
    have hμp : 0 < μ := by rw [hBτ] at hBτ'; nlinarith [H.sin_pos]
    rw [hzeq']
    exact mem_upA H hτab hμp (by rw [← hz1e']; exact hzb.2.2.2)

theorem lt_pi_of_sin_pos {x : ℝ} (h0 : 0 ≤ x) (h2 : x < 2 * π) (hs : 0 < sin x) : x < π := by
  by_contra hc; push Not at hc
  have : 0 ≤ sin (x - π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [sin_sub_pi] at this
  linarith

/-- **The region `D` of Lemma 19.4.5 and the exclusion of upper overlap** (proof of
Theorem 19.4.8). If `A_z(a) > 0` and `B_z(b) > 0`, then either `z` lies below the corner path,
where `A_z(b) < 0` and `B_z(a) < 0`; or `z` lies above it (`Δ↑`), where (O) shows that `z` is
not in both `R_{B'}` and `R_{D'}`. -/
theorem coreD {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) {z : ℝ²} (hAa : 0 < wallAz θ K z a)
    (hBb : 0 < wallBz θ K z b) :
    (z ∉ tailB' θ K a ∨ z ∉ tailD' θ K b) ∨
      (¬ 0 < wallAz θ K z b ∧ ¬ 0 < wallBz θ K z a) := by
  have hθ0 : 0 < θ := by linarith [pi_pos, H.hθ1]
  rcases D_split hθ0 H.hθπ H.a_pos H.hab.le H.b_lt H.M hAa hBb with ⟨hκ, hup⟩ | ⟨-, hlow⟩
  · left
    have hκ' : θ - a + b < π :=
      lt_pi_of_sin_pos (by linarith [H.a_pos, H.hab]) (by linarith [H.b_lt, H.a_pos, H.hθπ]) hκ
    have hpos := fun t ht => upper_pos hθ0 H.M hκ' hAa hBb (t := t) ht
    rcases H.O with hO | ⟨t0, ht0, hq⟩
    · exact absurd hO (not_le.2 hκ')
    have hz := lt_of_le_of_lt hq (hup t0 ht0)
    rcases min_choice a (θ - b) with hm | hm
    · rw [hm] at hz
      right
      rintro ⟨-, -, -, t, ht, hBt⟩
      by_cases hta : t ≤ a
      · have := wallBz_pos_of_high H.hθ1 H.hθπ H.reg (by linarith [H.hab, H.b_lt])
          (hpos a ⟨le_rfl, H.hab.le⟩).2 hz ⟨ht.1, hta⟩
        linarith
      · push Not at hta
        have := (hpos t ⟨hta.le, ht.2.le⟩).2
        linarith
    · rw [hm] at hz
      left
      rintro ⟨-, -, -, t, ht, hAt⟩
      by_cases htb : t ≤ b
      · have := (hpos t ⟨ht.1.le, htb⟩).1
        linarith
      · push Not at htb
        have := wallAz_pos_of_high H.hθ1 H.hθπ H.reg (by linarith [H.a_pos, H.hab])
          (hpos b ⟨H.hab.le, le_rfl⟩).1 hz ⟨htb.le, ht.2⟩
        linarith
  · right
    constructor
    · exact not_lt.2 (wallAz_neg_of_low (H.mem_Ioo ⟨H.hab.le, le_rfl⟩) H.hθπ hBb.le
        (hlow b ⟨H.hab.le, le_rfl⟩)).le
    · exact not_lt.2 (wallBz_neg_of_low (H.mem_Ioo ⟨le_rfl, H.hab.le⟩) H.hθπ hAa.le
        (hlow a ⟨le_rfl, H.hab.le⟩)).le

/-! ## The counting functions -/

open Classical in
/-- The counting function `1_S(z)` with values in `ℕ`. -/
def nI (S : Set ℝ²) (z : ℝ²) : ℕ := if z ∈ S then 1 else 0

theorem nI_le_one (S : Set ℝ²) (z : ℝ²) : nI S z ≤ 1 := by
  unfold nI; split_ifs <;> simp

theorem nI_of_mem {S : Set ℝ²} {z : ℝ²} (h : z ∈ S) : nI S z = 1 := by simp [nI, h]

theorem nI_of_not_mem {S : Set ℝ²} {z : ℝ²} (h : z ∉ S) : nI S z = 0 := by simp [nI, h]

theorem nI_le_of_imp {S T : Set ℝ²} {z : ℝ²} (h : z ∈ S → z ∈ T) : nI S z ≤ nI T z := by
  by_cases hS : z ∈ S
  · rw [nI_of_mem hS, nI_of_mem (h hS)]
  · rw [nI_of_not_mem hS]; exact Nat.zero_le _

theorem nI_add_le_one {S T : Set ℝ²} {z : ℝ²} (h : z ∈ S → z ∉ T) : nI S z + nI T z ≤ 1 := by
  by_cases hS : z ∈ S
  · rw [nI_of_mem hS, nI_of_not_mem (h hS)]
  · rw [nI_of_not_mem hS]; simpa using nI_le_one T z

theorem one_le_nI_add {S T : Set ℝ²} {z : ℝ²} (h : z ∈ S ∨ z ∈ T) : 1 ≤ nI S z + nI T z := by
  rcases h with h | h
  · rw [nI_of_mem h]; omega
  · rw [nI_of_mem h]; omega

theorem nI_le_add3 {S T U V : Set ℝ²} {z : ℝ²} (h : z ∈ S → z ∈ T ∨ z ∈ U ∨ z ∈ V) :
    nI S z ≤ nI T z + nI U z + nI V z := by
  by_cases hS : z ∈ S
  · rw [nI_of_mem hS]
    rcases h hS with h | h | h <;> rw [nI_of_mem h] <;> omega
  · rw [nI_of_not_mem hS]; exact Nat.zero_le _

/-- The combinatorial core of the count. -/
theorem count_comb (r d αb tb βa ta αa ua βb ub kn : ℕ) (hr : r ≤ 1) (hd : d ≤ 1)
    (hαb : αb ≤ 1) (htb : tb ≤ 1) (hβa : βa ≤ 1) (hta : ta ≤ 1) (hαa : αa ≤ 1) (hua : ua ≤ 1)
    (hβb : βb ≤ 1) (hub : ub ≤ 1) (hkn : kn ≤ 1)
    (h1 : r ≤ αa) (h2 : r ≤ kn) (h3 : d ≤ βb) (h4 : d ≤ kn) (h5 : ta ≤ kn) (h6 : tb ≤ kn)
    (h7 : ta + αa ≤ 1) (h8 : ta + βa ≤ 1) (h9 : tb + αb ≤ 1) (h10 : tb + βb ≤ 1)
    (h11 : αa = 1 ∨ αb = 0 ∨ 1 ≤ ua + kn) (h12 : βb = 1 ∨ βa = 0 ∨ 1 ≤ ub + kn)
    (h13 : αa = 1 ∨ βb = 0 ∨ αb = 0 ∨ 1 ≤ ua + ub)
    (h14 : αa = 0 ∨ βb = 1 ∨ βa = 0 ∨ 1 ≤ ua + ub)
    (h15 : αa = 0 ∨ βb = 0 ∨ r = 0 ∨ d = 0 ∨ (αb = 0 ∧ βa = 0)) :
    2 * r + 2 * d + αb + tb + βa + ta ≤ αa + ua + βb + ub + 2 * kn := by
  omega

end AngledSofa.Obtuse.PatternI
