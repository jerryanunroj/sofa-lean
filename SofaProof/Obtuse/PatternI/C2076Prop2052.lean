import SofaProof.Obtuse.PatternI.Cor1976
import SofaProof.Obtuse.PatternI.C2076Props

/-!
# Lemma 20.5.1 and Proposition 20.5.2: the floor width

* **Lemma 20.5.1** (slices of a grounded cap) is proved outright (`lem2051`).
* **Proposition 20.5.2** (floor width) is reduced to its area estimate (`prop2052_of`). The
  estimate is stated as `Area2052`: a grounded cap with `ℓ_bot ≤ 1/s` has `A(K) ≤ Q(C)`.
  The proof also uses `Q(C) < M₀` (proved here from (15.27)) and `µ*_I ≥ M₀`
  (Corollary 16.6.2, from `ObtuseParameters` and `ObtuseLower`).

## Proof of Lemma 20.5.1

The floor and `J` leave two gaps of length `π − θ`. The printed proof cites Lemma 2.3.4; here we
argue directly. If the floor vertex `V_R` were strictly inside the supporting line with normal
`u_α(0)`, take a point `z` of `K` on that line. Then `z₂ > 0`, and on the arc
`[α(0), π/2]` of length `θ < π` the function `ψ ↦ (z − V_R) · u_ψ` is bounded below by a
positive `m` (`inner_interp`). So `V_R + (m, 0)` satisfies every constraint of
`K = P ∩ ⋂_J H_K(ψ)`, against the maximality of `V_R`. The slice bounds and the corner formulas
follow by computation.

## Main statements

* `lem2051 : Lem2051`.
* `qfl_lt : π/2 < θ → θ < θ₊ → Q(C) < √(2√3)`, and `qfl_lt_Tarea` (`Q(C) < M₀`).
* `mem_closure_wedgeS`: the closed wedge conditions put a point in `cl W(t)`.
* `Area2052` (open) and `prop2052_of : Area2052 → Prop2052`, given `ObtuseParameters`,
  `ObtuseLower` and `Bounds1527`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

/-- **The area estimate** in the proof of Proposition 20.5.2: "Suppose `ℓ_bot ≤ w` … Adding
eliminates `v` and gives `A(K) ≤ … = Q(C)`." Here `w = 1/s`. The printed proof uses only
`π/2 < θ < π`. -/
def Area2052 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ K : Set ℝ², IsCapI θ K → IsGrounded K →
    floorLen K ≤ 1 / sin θ → areaI θ K ≤ ENNReal.ofReal (Qfl θ)

namespace P2052

variable {θ : ℝ} {K : Set ℝ²}

/-! ## Slices -/

theorem continuous_pt (y : ℝ) : Continuous fun x : ℝ => (!₂[x, y] : ℝ²) := by fun_prop

theorem isCompact_sliceX (hK : IsCompact K) (y : ℝ) : IsCompact (sliceX K y) := by
  have hcl : IsClosed (sliceX K y) := hK.isClosed.preimage (continuous_pt y)
  have hc0 : Continuous fun p : ℝ² => p 0 := by fun_prop
  refine (hK.image hc0).of_isClosed_subset hcl fun x hx => ⟨_, hx, ?_⟩
  simp

theorem sliceX_nonempty (hK : IsCapI θ K) (hg : IsGrounded K) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (sliceX K y).Nonempty := by
  obtain ⟨p, hp, hp1⟩ := hg
  obtain ⟨q, hq, hq1⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (π / 2)
  rw [inner_u_pi_div_two, hK.supp_top] at hq1
  have hc := hK.convex hp hq (show 0 ≤ 1 - y by linarith [hy.2]) hy.1 (by ring)
  refine ⟨((1 - y) • p + y • q) 0, ?_⟩
  have e : (!₂[((1 - y) • p + y • q) 0, y] : ℝ²) = (1 - y) • p + y • q := by
    ext i; fin_cases i
    · simp
    · simp [hp1, hq1]
  show (!₂[((1 - y) • p + y • q) 0, y] : ℝ²) ∈ K
  rw [e]; exact hc

theorem sliceL_le (hK : IsCompact K) {x y : ℝ} (hx : (!₂[x, y] : ℝ²) ∈ K) : sliceL K y ≤ x :=
  csInf_le (isCompact_sliceX hK y).bddBelow hx

theorem le_sliceR (hK : IsCompact K) {x y : ℝ} (hx : (!₂[x, y] : ℝ²) ∈ K) : x ≤ sliceR K y :=
  le_csSup (isCompact_sliceX hK y).bddAbove hx

theorem VR_mem (hK : IsCapI θ K) (hg : IsGrounded K) : VR K ∈ K :=
  (isCompact_sliceX hK.isCompact 0).sSup_mem (sliceX_nonempty hK hg ⟨le_rfl, zero_le_one⟩)

theorem VL_mem (hK : IsCapI θ K) (hg : IsGrounded K) : VL K ∈ K :=
  (isCompact_sliceX hK.isCompact 0).sInf_mem (sliceX_nonempty hK hg ⟨le_rfl, zero_le_one⟩)

/-! ## Pushing a floor vertex -/

/-- Interpolation on an arc: `sin(B − A) u_ψ = sin(B − ψ) u_A + sin(ψ − A) u_B`. -/
theorem inner_interp (w : ℝ²) (A B ψ : ℝ) :
    sin (B - A) * ⟪w, u ψ⟫ = sin (B - ψ) * ⟪w, u A⟫ + sin (ψ - A) * ⟪w, u B⟫ := by
  simp only [inner_u_decomp, sin_sub]; ring

/-- A function `ψ ↦ w · u_ψ` that is at least `m` at both ends of an arc of length less than
`π` is at least `m` on the arc. -/
theorem inner_ge_of_ends {w : ℝ²} {A B ψ m : ℝ} (hAB : A < B) (hBA : B - A < π)
    (hψ : ψ ∈ Icc A B) (hm : 0 ≤ m) (hA : m ≤ ⟪w, u A⟫) (hB : m ≤ ⟪w, u B⟫) :
    m ≤ ⟪w, u ψ⟫ := by
  have hs : 0 < sin (B - A) := sin_pos_of_pos_of_lt_pi (by linarith) hBA
  have h1 : 0 ≤ sin (B - ψ) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.2]) (by linarith [hψ.1])
  have h2 : 0 ≤ sin (ψ - A) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.1]) (by linarith [hψ.2])
  have hsum : sin (B - A) ≤ sin (B - ψ) + sin (ψ - A) := by
    have e : B - A = (B - ψ) + (ψ - A) := by ring
    rw [e, sin_add]
    nlinarith [cos_le_one (ψ - A), cos_le_one (B - ψ)]
  have key := inner_interp w A B ψ
  by_contra hc; push Not at hc
  nlinarith [mul_le_mul_of_nonneg_left hA h1, mul_le_mul_of_nonneg_left hB h2,
    mul_lt_mul_of_pos_left hc hs]

/-- **Pushing a vertex.** If `p ∈ K`, `d` is horizontal with `|d · u_ψ| ≤ 1`, every `ψ ∈ J`
with `d · u_ψ > 0` lies in an arc `[A, B]` of length less than `π`, and some `z ∈ K` has
`(z − p) · u > 0` at both ends, then `p + m d ∈ K` for some `m > 0`. -/
theorem push (hK : IsCapI θ K) {p z d : ℝ²} (hp : p ∈ K) (hz : z ∈ K) (hd1 : d 1 = 0)
    (hdu : ∀ ψ, ⟪d, u ψ⟫ ≤ 1) {A B : ℝ} (hAB : A < B) (hBA : B - A < π)
    (hJ : ∀ ψ ∈ Jθ θ, 0 < ⟪d, u ψ⟫ → ψ ∈ Icc A B)
    (hA : 0 < ⟪z - p, u A⟫) (hB : 0 < ⟪z - p, u B⟫) :
    ∃ m : ℝ, 0 < m ∧ p + m • d ∈ K := by
  set m := min ⟪z - p, u A⟫ ⟪z - p, u B⟫ with hm
  have hm0 : 0 < m := lt_min hA hB
  refine ⟨m, hm0, ?_⟩
  have hpS : p ∈ Hstrip := hK.subset hp
  rw [hK.eq_iInter]
  refine ⟨?_, ?_⟩
  · simp only [Hstrip, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, hd1, smul_eq_mul,
      mul_zero, add_zero] at hpS ⊢
    exact hpS
  · simp only [mem_iInter₂]
    intro ψ hψ
    show ⟪p + m • d, u ψ⟫ ≤ supportFn K ψ
    rw [inner_add_left, real_inner_smul_left]
    rcases le_or_gt ⟪d, u ψ⟫ 0 with h | h
    · have := le_supportFn hK.isCompact hp ψ
      nlinarith
    · have hψAB := hJ ψ hψ h
      have hge := inner_ge_of_ends hAB hBA hψAB hm0.le (min_le_left _ _) (min_le_right _ _)
      have hz' := le_supportFn hK.isCompact hz ψ
      rw [inner_sub_left] at hge
      nlinarith [mul_le_mul_of_nonneg_left (hdu ψ) hm0.le]

/-! ## Lemma 20.5.1 -/

theorem inner_al0 (θ : ℝ) (p : ℝ²) : ⟪p, u (al θ 0)⟫ = p 0 * sin θ + p 1 * cos θ := by
  rw [inner_u_decomp, al, zero_add, cos_pi_div_two_sub, sin_pi_div_two_sub]

theorem inner_beθ (θ : ℝ) (p : ℝ²) : ⟪p, u (be θ)⟫ = -(p 0 * sin θ) + p 1 * cos θ := by
  rw [inner_u_decomp, be, cos_add_pi_div_two, sin_add_pi_div_two]; ring

theorem VR_edge (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    VR K ∈ edge K (al θ 0) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  have hV := VR_mem hK hg
  refine ⟨hV, ?_⟩
  show ⟪VR K, u (al θ 0)⟫ = supportFn K (al θ 0)
  refine le_antisymm (le_supportFn hK.isCompact hV _) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨z, hz, hze⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (al θ 0)
  have hzS : z ∈ Hstrip := hK.subset hz
  have hz1 : 0 < z 1 := by
    rcases hzS.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz' : (!₂[z 0, 0] : ℝ²) ∈ K := by
        have e : (!₂[z 0, 0] : ℝ²) = z := by ext i; fin_cases i <;> simp [h]
        rw [e]; exact hz
      have hle := le_sliceR hK.isCompact hz'
      rw [inner_al0] at hze hlt
      simp only [VR, vec_coord_zero, vec_coord_one, zero_mul, add_zero] at hlt
      rw [← h] at hze
      simp only [zero_mul, add_zero] at hze
      have : z 0 * sin θ ≤ floorR K * sin θ := mul_le_mul_of_nonneg_right hle hs.le
      linarith
  obtain ⟨m, hm, hmK⟩ := push (d := !₂[1, 0]) (A := al θ 0) (B := π / 2) hK hV hz rfl
    (fun ψ => by rw [inner_u_decomp]; simp [cos_le_one])
    (by simp only [al]; linarith) (by simp only [al]; linarith)
    (fun ψ hψ hpos => by
      rw [inner_u_decomp] at hpos
      simp at hpos
      refine ⟨by simpa [al, Jθ] using hψ.1, ?_⟩
      by_contra hc; push Not at hc
      have := cos_nonpos_of_pi_div_two_le_of_le hc.le (by linarith [hψ.2])
      linarith)
    (by rw [inner_sub_left, hze]; linarith)
    (by rw [inner_sub_left, inner_u_pi_div_two, inner_u_pi_div_two]; simp [VR]; exact hz1)
  have e : VR K + m • (!₂[1, 0] : ℝ²) = !₂[floorR K + m, 0] := by
    ext i; fin_cases i <;> simp [VR]
  rw [e] at hmK
  have := le_sliceR hK.isCompact hmK
  unfold floorR at this
  linarith

theorem VL_edge (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    VL K ∈ edge K (be θ) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  have hV := VL_mem hK hg
  refine ⟨hV, ?_⟩
  show ⟪VL K, u (be θ)⟫ = supportFn K (be θ)
  refine le_antisymm (le_supportFn hK.isCompact hV _) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨z, hz, hze⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (be θ)
  have hzS : z ∈ Hstrip := hK.subset hz
  have hz1 : 0 < z 1 := by
    rcases hzS.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz' : (!₂[z 0, 0] : ℝ²) ∈ K := by
        have e : (!₂[z 0, 0] : ℝ²) = z := by ext i; fin_cases i <;> simp [h]
        rw [e]; exact hz
      have hle := sliceL_le hK.isCompact hz'
      rw [inner_beθ] at hze hlt
      simp only [VL, vec_coord_zero, vec_coord_one, zero_mul, add_zero] at hlt
      rw [← h] at hze
      simp only [zero_mul, add_zero] at hze
      have : floorL K * sin θ ≤ z 0 * sin θ := mul_le_mul_of_nonneg_right hle hs.le
      linarith
  obtain ⟨m, hm, hmK⟩ := push (d := !₂[-1, 0]) (A := π / 2) (B := be θ) hK hV hz rfl
    (fun ψ => by rw [inner_u_decomp]; simp; linarith [neg_one_le_cos ψ])
    (by simp only [be]; linarith) (by simp only [be]; linarith)
    (fun ψ hψ hpos => by
      rw [inner_u_decomp] at hpos
      simp at hpos
      refine ⟨?_, by simpa [be, Jθ, add_comm] using hψ.2⟩
      by_contra hc; push Not at hc
      have := cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, show π / 2 - θ ≤ ψ from hψ.1], hc.le⟩
      linarith)
    (by rw [inner_sub_left, inner_u_pi_div_two, inner_u_pi_div_two]; simp [VL]; exact hz1)
    (by rw [inner_sub_left, hze]; linarith)
  have e : VL K + m • (!₂[-1, 0] : ℝ²) = !₂[floorL K - m, 0] := by
    ext i; fin_cases i <;> simp [VL, sub_eq_add_neg]
  rw [e] at hmK
  have := sliceL_le hK.isCompact hmK
  unfold floorL at this
  linarith

theorem supp_al0 (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    supportFn K (al θ 0) = floorR K * sin θ := by
  rw [← (VR_edge h0 h1 hK hg).2, inner_al0]; simp [VR, floorR]

theorem supp_beθ (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    supportFn K (be θ) = -(floorL K * sin θ) := by
  rw [← (VL_edge h0 h1 hK hg).2, inner_beθ]; simp [VL, floorL]

theorem supp_top' (hK : IsCapI θ K) : supportFn K (be 0) = 1 := by
  rw [be, zero_add]; exact hK.supp_top

theorem supp_alθ (hK : IsCapI θ K) : supportFn K (al θ θ) = 1 := by
  rw [al, show θ + (π / 2 - θ) = π / 2 by ring]; exact hK.supp_top

theorem slice_bounds (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    sliceR K y ≤ floorR K - y * (cos θ / sin θ) ∧ floorL K + y * (cos θ / sin θ) ≤ sliceL K y := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  have hne := sliceX_nonempty hK hg hy
  constructor
  · refine csSup_le hne fun x hx => ?_
    have := le_supportFn hK.isCompact hx (al θ 0)
    rw [supp_al0 h0 h1 hK hg, inner_al0] at this
    change x * sin θ + y * cos θ ≤ _ at this
    have e : x + y * (cos θ / sin θ) = (x * sin θ + y * cos θ) / sin θ := by field_simp
    have : x + y * (cos θ / sin θ) ≤ floorR K := by
      rw [e, div_le_iff₀ hs]; linarith
    linarith
  · refine le_csInf hne fun x hx => ?_
    have := le_supportFn hK.isCompact hx (be θ)
    rw [supp_beθ h0 h1 hK hg, inner_beθ] at this
    change -(x * sin θ) + y * cos θ ≤ _ at this
    have e : x - y * (cos θ / sin θ) = (x * sin θ - y * cos θ) / sin θ := by field_simp
    have : floorL K ≤ x - y * (cos θ / sin θ) := by
      rw [e, le_div_iff₀ hs]; linarith
    linarith

theorem innerC_zero (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    innerC θ K 0 0 = floorR K - 1 / sin θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  have hc : 0 < 1 + cos θ := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl h1
    rw [cos_pi] at this; linarith
  simp only [innerC, outerC, wθ, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    supp_top' hK, supp_al0 h0 h1 hK hg, v_coord_zero, u_coord_zero]
  simp only [al, be, zero_add, sin_pi_div_two_sub, cos_pi_div_two_sub, sin_pi_div_two,
    cos_pi_div_two]
  have hsc := sin_sq_add_cos_sq θ
  field_simp
  linear_combination (-1 : ℝ) * hsc

theorem innerC_θ (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K) :
    innerC θ K θ 0 = floorL K + 1 / sin θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  have hc : 0 < 1 + cos θ := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl h1
    rw [cos_pi] at this; linarith
  simp only [innerC, outerC, wθ, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    supp_alθ hK, supp_beθ h0 h1 hK hg, v_coord_zero, u_coord_zero]
  simp only [al, be, show θ + (π / 2 - θ) = π / 2 by ring, sin_add_pi_div_two,
    cos_add_pi_div_two, sin_pi_div_two, cos_pi_div_two]
  have hsc := sin_sq_add_cos_sq θ
  field_simp
  linear_combination hsc

end P2052

open P2052 in
/-- **Lemma 20.5.1** (slices of a grounded cap). -/
theorem lem2051 : Lem2051 := by
  intro θ h0 h1 K hK hg
  refine ⟨fun y hy => ?_, VR_edge h0 h1 hK hg, VL_edge h0 h1 hK hg, innerC_zero h0 h1 hK hg,
    innerC_θ h0 h1 hK hg⟩
  obtain ⟨hR, hL⟩ := slice_bounds h0 h1 hK hg hy
  refine ⟨hR, hL, ?_⟩
  unfold floorLen
  linarith

/-! ## The closed wedge -/

/-- If `p · u_α(t) ≤ a(t) − 1` and `p · u_β(t) ≤ b(t) − 1`, then `p ∈ cl W(t)`: the points
`p − ε (u_α + u_β)`, `ε > 0`, lie in the open wedge. -/
theorem mem_closure_wedgeS {θ t : ℝ} {K : Set ℝ²} (hc : -1 < cos θ) {p : ℝ²}
    (ha : ⟪p, u (al θ t)⟫ ≤ supportFn K (al θ t) - 1)
    (hb : ⟪p, u (be t)⟫ ≤ supportFn K (be t) - 1) : p ∈ closure (wedgeS θ K t) := by
  set d : ℝ² := -(u (al θ t) + u (be t)) with hd
  have hab : ⟪u (be t), u (al θ t)⟫ = cos θ := by
    rw [inner_u_u_eq_cos]; congr 1; simp only [al, be]; ring
  have hba : ⟪u (al θ t), u (be t)⟫ = cos θ := by rw [real_inner_comm]; exact hab
  have hda : ⟪d, u (al θ t)⟫ = -(1 + cos θ) := by
    rw [hd, inner_neg_left, inner_add_left, inner_u_u, hab]
  have hdb : ⟪d, u (be t)⟫ = -(1 + cos θ) := by
    rw [hd, inner_neg_left, inner_add_left, inner_u_u, hba]; ring
  have ht : Tendsto (fun ε : ℝ => p + ε • d) (𝓝[>] 0) (𝓝 p) := by
    have h : Tendsto (fun ε : ℝ => p + ε • d) (𝓝 0) (𝓝 (p + (0 : ℝ) • d)) :=
      tendsto_const_nhds.add (tendsto_id.smul_const d)
    rw [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine ⟨?_, ?_⟩
  · show ⟪p + ε • d, u (al θ t)⟫ < _
    rw [inner_add_left, real_inner_smul_left, hda]; nlinarith
  · show ⟪p + ε • d, u (be t)⟫ < _
    rw [inner_add_left, real_inner_smul_left, hdb]; nlinarith

namespace P2052

variable {θ : ℝ} {K : Set ℝ²}

theorem neg_one_lt_cos (h0 : π / 2 < θ) (h1 : θ < π) : -1 < cos θ := by
  have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl h1
  rwa [cos_pi] at this

/-- `V_R ∈ cl W(θ)` once `ℓ_bot > 1/s` (Proposition 20.5.2, last sentence). -/
theorem VR_cl (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
    (hw : 1 / sin θ < floorLen K) : VR K ∈ closure (wedgeS θ K θ) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  refine mem_closure_wedgeS (neg_one_lt_cos h0 h1) ?_ ?_
  · rw [supp_alθ hK, al, show θ + (π / 2 - θ) = π / 2 by ring, inner_u_pi_div_two]; simp [VR]
  · rw [supp_beθ h0 h1 hK hg, inner_beθ]
    simp only [VR, vec_coord_zero, vec_coord_one, zero_mul, add_zero]
    unfold floorLen at hw
    rw [div_lt_iff₀ hs, sub_mul] at hw
    linarith

/-- `V_L ∈ cl W(0)` once `ℓ_bot > 1/s` (Proposition 20.5.2, last sentence). -/
theorem VL_cl (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
    (hw : 1 / sin θ < floorLen K) : VL K ∈ closure (wedgeS θ K 0) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  refine mem_closure_wedgeS (neg_one_lt_cos h0 h1) ?_ ?_
  · rw [supp_al0 h0 h1 hK hg, inner_al0]
    simp only [VL, vec_coord_zero, vec_coord_one, zero_mul, add_zero]
    unfold floorLen at hw
    rw [div_lt_iff₀ hs, sub_mul] at hw
    linarith
  · rw [supp_top' hK, be, zero_add, inner_u_pi_div_two]; simp [VL]

/-! ## `Q(C) < M₀` -/

/-- `Q(C) < Q(h₊/2) = √(2√3)` for `π/2 < θ < θ₊` (Proposition 20.5.2, last display). -/
theorem qfl_lt (h0 : π / 2 < θ) (h1 : θ < thetaPlus) : Qfl θ < √(2 * √3) := by
  have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h3a : 1.732 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h3b : √3 < 1.7321 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hP : thetaPlus ≤ π := arccos_le_pi _
  have hcP : cos thetaPlus = -(√3 - 1) := cos_arccos (by linarith) (by linarith)
  have hcos : cos thetaPlus < cos θ :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hP h1
  set C := cos (θ / 2) with hCdef
  have hC2 : cos θ = 2 * C ^ 2 - 1 := by
    rw [hCdef, ← cos_two_mul]; ring_nf
  have hC0 : 0 < C := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hC1 : C ≤ 1 := cos_le_one _
  have hCsq : 2 - √3 < 2 * C ^ 2 := by linarith
  have hquad : 0 < 2 * C ^ 2 + 2 * C - 1 := by
    by_contra hn; push Not at hn
    have hCl : C < (√3 - 1) / 2 := by nlinarith
    nlinarith [mul_lt_mul'' hCl hCl hC0.le hC0.le]
  have h1C : 0 < 1 + C := by linarith
  have hfrac : 1 / 2 - C < C / (2 * (1 + C)) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hfrac' : C / (2 * (1 + C)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  set g := 5 / 2 - C - C / (2 * (1 + C)) with hg
  have hg2 : g < 2 := by rw [hg]; linarith
  have hg0 : 0 ≤ g := by rw [hg]; linarith
  have hD0 : 0 ≤ 1 - C ^ 2 := by nlinarith
  have hD : 1 - C ^ 2 < √3 / 2 := by linarith
  have hQ : Qfl θ = √(1 - C ^ 2) * g := rfl
  rw [hQ, lt_sqrt (mul_nonneg (sqrt_nonneg _) hg0), mul_pow, sq_sqrt hD0]
  have hgg : g ^ 2 < 4 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hgg.le hD0]

theorem qfl_lt_Tarea (hb : Bounds1527) (h0 : π / 2 < θ) (h1 : θ ≤ θc) : Qfl θ < Tarea θc :=
  (qfl_lt h0 (h1.trans_lt hb.2.1)).trans hb.2.2.1

/-- `µ*_I(θ) ≥ M₀` for `π/2 < θ ≤ θc` (Corollary 16.6.2). -/
theorem tear_le_muI (po : ObtuseParameters) (hl : ObtuseLower) (h0 : π / 2 < θ) (h1 : θ ≤ θc) :
    ENNReal.ofReal (Tarea θc) ≤ muI θ :=
  (tear_θc_le_Mlb po hl h0 (h1.trans_lt (θc_lt_pi po))).trans
    (by rw [Mlb_of_le h1]; exact volume_le_muI (hl.gobtuse_mem θ h0 h1))

end P2052

open P2052 in
/-- **Proposition 20.5.2** (floor width) from its area estimate `Area2052`, `(15.27)` and
Corollary 16.6.2. -/
theorem prop2052_of (po : ObtuseParameters) (hl : ObtuseLower) (hb : Bounds1527)
    (ha : Area2052) : Prop2052 := by
  intro θ h0 h1
  have hπ : θ < π := h1.trans_lt (θc_lt_pi po)
  have first : ∀ K : Set ℝ², IsCapI θ K → IsGrounded K →
      ENNReal.ofReal (Qfl θ) < areaI θ K → 1 / sin θ < floorLen K := by
    intro K hK hg hA
    by_contra hc; push Not at hc
    exact absurd (ha θ h0 hπ K hK hg hc) (not_le.2 hA)
  have hQ := qfl_lt_Tarea hb h0 h1
  refine ⟨first, hQ, fun K hK hg hmax => ?_⟩
  have hT0 : 0 < Tarea θc := lt_of_le_of_lt (sqrt_nonneg _) hb.2.2.1
  have hA : ENNReal.ofReal (Qfl θ) < areaI θ K := by
    rw [hmax]
    exact ((ENNReal.ofReal_lt_ofReal_iff hT0).2 hQ).trans_le (tear_le_muI po hl h0 h1)
  have hw := first K hK hg hA
  exact ⟨hw, VR_cl h0 hπ hK hg hw, VL_cl h0 hπ hK hg hw⟩

end AngledSofa.Obtuse.PatternI.C2076
