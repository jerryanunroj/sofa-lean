import SofaProof.Paper.Ch14_L1424B
import SofaProof.Paper.JordanConvex
import SofaProof.Teardrop.Contact

/-!
# Definition 14.1.2: the teardrop is the region enclosed by its boundary curve

**Definition 14.1.2** (last sentence). "The teardrop `T_θ` is the region enclosed, in order, by
the curve `q` (from `q(0)` down to `q(γ)`), the segment from `q(γ)` to `C(0)`, the arc `C`, the
arc `A`, and the segment from `A(γ)` back to `q(0)`."

The specification defines `teardrop θ` (`SofaStatement/ChallengeObtuse.lean`) as the
convex hull of the three curves `A`, `C`, `q` over `[0, γ]`. The constants, radii and curves of
Definition 14.1.2 are the specification's `Teardrop.sigmaHat`, `ν`, `χ`, `X`, `m`, `ρA`, `ρC`,
`A`, `C`, `q` verbatim. Here we define the printed region and prove that it is the
specification's teardrop, for every `θ` in the standing range `π/2 ≤ θ < π` of Section 14.1
(`Teardrop.Angle θ`).

* `tearBoundary θ`: the printed closed curve `Γ`, the union of `q[0, γ]`, the segment
  `[q(γ), C(0)]`, `C[0, γ]`, `A[0, γ]` and the segment `[A(γ), q(0)]`.
* `tearLoop θ`: the same curve as one closed loop on the parameter interval `[0, 7]`, traversed
  in the printed order (`tearLoop_image`, `tearLoop_closed`, `tearLoop_continuousOn`).
* `tearEnclosed θ = Γ ∪ inside Γ`: the region enclosed by `Γ`, where `inside Γ`
  (`Jordan.inside`; `Ch13.P1335.insideOf` is the same definition) is the union of the bounded
  connected components of `ℝ² \ Γ`.

## Main statements

* `isJordanSplit_tearBoundary`: `ℝ² \ Γ` has exactly two connected components, both open and
  connected, a bounded one (`inside Γ = int T_θ`) and an unbounded one (`outside Γ = ℝ² \ T_θ`),
  each with all of `Γ` in its closure (`Jordan.IsJordanSplit`).
* `teardrop_eq_tearEnclosed`: `teardrop θ = tearEnclosed θ`, i.e. the specification's convex
  hull is the printed enclosed region.
* `frontier_teardrop`: `∂ T_θ = Γ`.
* `definition_14_1_2`: the combination.

## Proof

The data of Definition 14.1.2 satisfy the hypotheses of Lemma 14.2.4 at `κ = γ` with `P^±` the
midpoints of the two horizontal edges (`hyp_teardrop`), as in the printed proof of
Lemma 14.2.5: the radii solve (14.2) (`hasDerivAt_ρA`, `hasDerivAt_ρC`), they are positive with
`ϱ_A + ϱ_C ≥ 2/(2 + c)` (Lemma 14.2.3, `Angle.ρA_pos`, `Angle.ρA_add_ρC_ge`), the arcs close
(`C(γ) = A(0) = 0`), and the edges are horizontal of length `ℓ = s ϱ_A(0) > 0`
(Lemma 14.1.7, `Angle.q_end`, `Angle.Cx_zero`, `Angle.Ax_end`, …). So, by Lemma 14.2.4 in full
(`L1424B.lemma_14_2_4_full`), the convex hull `K` of the curve is a compact convex set with
nonempty interior and `∂K = Γ`; and `K = teardrop θ` because the two edges lie in the hull of
their end points. Then `ℝ² \ Γ = int K ∪ (ℝ² \ K)`, where `int K` is convex (so connected) and
bounded and `ℝ² \ K` is connected (`Jordan.isConnected_compl_convex`) and unbounded. Hence
`inside Γ = int K` and `Γ ∪ inside Γ = ∂K ∪ int K = K`. No Jordan curve theorem is needed.
-/

noncomputable section

namespace AngledSofa.Paper.D1412

open Real Set Bornology Sofa AngledSofa.Obtuse AngledSofa.Teardrop
open scoped RealInnerProductSpace

/-! ## Segments split at an interior point -/

/-- A segment is the union of its two halves at the midpoint. -/
theorem segment_union_midpoint (x y : ℝ²) :
    segment ℝ x (midpoint ℝ x y) ∪ segment ℝ (midpoint ℝ x y) y = segment ℝ x y := by
  have hm : midpoint ℝ x y ∈ segment ℝ x y := midpoint_mem_segment x y
  refine subset_antisymm (union_subset
    ((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hm)
    ((convex_segment x y).segment_subset hm (right_mem_segment ℝ x y))) ?_
  have e1 : midpoint ℝ x y - x = (1 / 2 : ℝ) • (y - x) := by
    rw [midpoint_eq_smul_add]; ext i; simp; ring
  have e2 : y - midpoint ℝ x y = (1 / 2 : ℝ) • (y - x) := by
    rw [midpoint_eq_smul_add]; ext i; simp; ring
  intro z hz
  rw [segment_eq_image'] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  rcases le_total t (1 / 2) with ht | ht
  · left
    rw [segment_eq_image']
    refine ⟨2 * t, ⟨by linarith, by linarith⟩, ?_⟩
    simp only
    rw [e1, smul_smul]; congr 2; ring
  · right
    rw [segment_eq_image']
    refine ⟨2 * t - 1, ⟨by linarith, by linarith⟩, ?_⟩
    simp only
    rw [e2, smul_smul, midpoint_eq_smul_add]
    ext i; simp; ring

/-! ## The printed boundary curve -/

/-- `P⁻`: the midpoint of the lower edge `[q(γ), C(0)]`. -/
def tearPm (θ : ℝ) : ℝ² := midpoint ℝ (q θ (π - θ)) (C θ 0)

/-- `P⁺`: the midpoint of the upper edge `[A(γ), q(0)]`. -/
def tearPp (θ : ℝ) : ℝ² := midpoint ℝ (A θ (π - θ)) (q θ 0)

/-- **The boundary curve of Definition 14.1.2**: the curve `q` on `[0, γ]`, the segment from
`q(γ)` to `C(0)`, the arc `C` on `[0, γ]`, the arc `A` on `[0, γ]`, and the segment from `A(γ)`
back to `q(0)`. -/
def tearBoundary (θ : ℝ) : Set ℝ² :=
  q θ '' Icc 0 (π - θ) ∪ segment ℝ (q θ (π - θ)) (C θ 0) ∪ C θ '' Icc 0 (π - θ) ∪
    A θ '' Icc 0 (π - θ) ∪ segment ℝ (A θ (π - θ)) (q θ 0)

/-- The boundary curve as one closed loop on `[0, 7]`, in the printed order: `q` from `q(0)` to
`q(γ)` on `[0, 1]`, the lower edge from `q(γ)` to `C(0)` on `[1, 3]` (through its midpoint
`P⁻` at `2`), `C` on `[3, 4]`, `A` on `[4, 5]`, and the upper edge from `A(γ)` to `q(0)` on
`[5, 7]` (through `P⁺` at `6`). -/
def tearLoop (θ : ℝ) : ℝ → ℝ² :=
  L1424B.loop (π - θ) (A θ) (C θ) (q θ) (tearPm θ) (tearPp θ)

/-- **The region enclosed by the boundary curve** (Definition 14.1.2): the curve together with
the union of the bounded connected components of its complement. -/
def tearEnclosed (θ : ℝ) : Set ℝ² := tearBoundary θ ∪ Jordan.inside (tearBoundary θ)

/-! ## The hypotheses of Lemma 14.2.4 at `κ = γ` -/

/-- The derivative of `ϱ_A` from (14.2). -/
def dρA (θ t : ℝ) : ℝ := (2 * ρC θ t + cos θ * ρA θ t - 1) / sin θ

/-- The derivative of `ϱ_C` from (14.2). -/
def dρC (θ t : ℝ) : ℝ := (1 - 2 * ρA θ t - cos θ * ρC θ t) / sin θ

/-- The length `ℓ = s ϱ_A(0)` of the two horizontal edges (Lemma 14.2.3). -/
def tearEll (θ : ℝ) : ℝ := sin θ * ρA θ 0

theorem hasDerivAt_pair' {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) : HasDerivAt (fun s => (!₂[x s, y s] : ℝ²)) (!₂[x', y']) t := by
  have := (hx.smul_const (!₂[1, 0] : ℝ²)).add (hy.smul_const (!₂[0, 1] : ℝ²))
  have hfun : (fun s => (!₂[x s, y s] : ℝ²)) =
      (fun s => x s • (!₂[1, 0] : ℝ²)) + fun s => y s • (!₂[0, 1] : ℝ²) := by
    funext s; ext i; fin_cases i <;> simp
  have hval : (!₂[x', y'] : ℝ²) = x' • (!₂[1, 0] : ℝ²) + y' • (!₂[0, 1] : ℝ²) := by
    ext i; fin_cases i <;> simp
  rw [hfun, hval]; exact this

theorem hasDerivAt_A (θ t : ℝ) : HasDerivAt (A θ) (ρA θ t • v1 θ t) t := by
  have e : A θ = fun t => !₂[Ax θ t, Ay θ t] := funext (A_eq θ)
  have v : ρA θ t • v1 θ t = !₂[ρA θ t * cos (θ + t), ρA θ t * sin (θ + t)] := by
    rw [L1415.v1_eq]; ext i; fin_cases i <;> simp
  rw [e, v]
  exact hasDerivAt_pair' (hasDerivAt_Ax θ t) (hasDerivAt_Ay θ t)

theorem hasDerivAt_C (θ t : ℝ) : HasDerivAt (C θ) (ρC θ t • v2 t) t := by
  have e : C θ = fun t => !₂[Cx θ t, Cy θ t] := funext (C_eq θ)
  have v : ρC θ t • v2 t = !₂[ρC θ t * cos t, ρC θ t * sin t] := by
    rw [L1415.v2_eq]; ext i; fin_cases i <;> simp
  rw [e, v]
  exact hasDerivAt_pair' (hasDerivAt_Cx θ t) (hasDerivAt_Cy θ t)

theorem hasDerivAt_q (θ t : ℝ) :
    HasDerivAt (q θ) (-(ρA θ t • v1 θ t) - ρC θ t • v2 t) t := by
  have e : q θ = fun t => !₂[qx θ t, qy θ t] := funext (q_eq θ)
  have v : -(ρA θ t • v1 θ t) - ρC θ t • v2 t =
      !₂[-(ρA θ t * cos (θ + t)) - ρC θ t * cos t,
        -(ρA θ t * sin (θ + t)) - ρC θ t * sin t] := by
    rw [L1415.v1_eq, L1415.v2_eq]; ext i; fin_cases i <;> simp
  rw [e, v]
  exact hasDerivAt_pair' (hasDerivAt_qx θ t) (hasDerivAt_qy θ t)

variable {θ : ℝ}

theorem v1_gamma : v1 θ (π - θ) = -L1424.ex := by
  rw [L1415.v1_eq, L1424.ex, show θ + (π - θ) = π by ring, cos_pi, sin_pi]
  ext i; fin_cases i <;> simp

theorem tearPm_eq (h : Angle θ) :
    tearPm θ = q θ (π - θ) + (tearEll θ / 2) • (-v1 θ (π - θ)) := by
  rw [tearPm, midpoint_eq_smul_add, v1_gamma, neg_neg, h.q_end, C_eq, h.Cx_zero, h.Cy_zero,
    L1424.ex, tearEll, q0x]
  ext i; fin_cases i <;> simp <;> ring

theorem C_zero_eq' (h : Angle θ) :
    C θ 0 = tearPm θ + (tearEll θ / 2) • L1424.ex := by
  rw [tearPm, midpoint_eq_smul_add, h.q_end, C_eq, h.Cx_zero, h.Cy_zero, L1424.ex, tearEll, q0x]
  ext i; fin_cases i <;> simp <;> ring

theorem tearPp_eq (h : Angle θ) :
    tearPp θ = A θ (π - θ) + (tearEll θ / 2) • v1 θ (π - θ) := by
  rw [tearPp, midpoint_eq_smul_add, v1_gamma, A_eq, h.Ax_end, h.Ay_end, q_eq, qx_zero,
    qy_zero, L1424.ex, tearEll]
  ext i; fin_cases i <;> simp <;> ring

theorem q_zero_eq' (h : Angle θ) :
    q θ 0 = tearPp θ + (tearEll θ / 2) • (-L1424.ex) := by
  rw [tearPp, midpoint_eq_smul_add, A_eq, h.Ax_end, h.Ay_end, q_eq, qx_zero, qy_zero,
    L1424.ex, tearEll]
  ext i; fin_cases i <;> simp <;> ring

/-- **The data of Definition 14.1.2 satisfy the hypotheses of Lemma 14.2.4 at `κ = γ`**, with
`P^±` the midpoints of the two horizontal edges (the proof of Lemma 14.2.5). -/
theorem hyp_teardrop (h : Angle θ) :
    L1424.Hyp θ (π - θ) (ρA θ) (ρC θ) (dρA θ) (dρC θ) (A θ) (C θ) (q θ) (tearPm θ) (tearPp θ)
      (tearEll θ / 2) (tearEll θ / 2) (tearEll θ / 2) (tearEll θ / 2) where
  h0 := h.ge
  h1 := h.lt
  κ_pos := h.gamma_pos
  κ_le := le_rfl
  posA t ht := h.ρA_pos ht.1 ht.2
  posC t ht := h.ρC_pos ht.1 ht.2
  derA t _ := (hasDerivAt_ρA h.sin_ne t).hasDerivWithinAt
  derC t _ := (hasDerivAt_ρC h.sin_ne t).hasDerivWithinAt
  odeA t _ := by rw [dρA, mul_div_cancel₀ _ h.sin_ne]
  odeC t _ := by rw [dρC, mul_div_cancel₀ _ h.sin_ne]
  sum_ge t ht := h.ρA_add_ρC_ge ht.1 ht.2
  arcA t _ := (hasDerivAt_A θ t).hasDerivWithinAt
  arcC t _ := (hasDerivAt_C θ t).hasDerivWithinAt
  arcq t _ := (hasDerivAt_q θ t).hasDerivWithinAt
  close := by rw [C_eq, A_eq, Cx_end, Cy_end, Ax_zero, Ay_zero]
  l₁_nonneg := by have := (h.edge_length).2.2; rw [tearEll]; linarith
  μ₁_nonneg := by have := (h.edge_length).2.2; rw [tearEll]; linarith
  l₂_nonneg := by have := (h.edge_length).2.2; rw [tearEll]; linarith
  μ₂_nonneg := by have := (h.edge_length).2.2; rw [tearEll]; linarith
  segPm := tearPm_eq h
  segC0 := C_zero_eq' h
  segPp := tearPp_eq h
  segq0 := q_zero_eq' h

/-! ## The boundary curve and the hull -/

/-- The printed boundary curve is the curve of Lemma 14.2.4 at `κ = γ`, with the two edges
split at their midpoints. -/
theorem tearBoundary_eq_curve (θ : ℝ) :
    tearBoundary θ = L1424.curve (π - θ) (A θ) (C θ) (q θ) (tearPm θ) (tearPp θ) := by
  rw [tearBoundary, L1424.curve, tearPm, tearPp, ← segment_union_midpoint (q θ (π - θ)),
    ← segment_union_midpoint (A θ (π - θ))]
  simp only [union_assoc]

/-- The loop traverses exactly the boundary curve. -/
theorem tearLoop_image (h : Angle θ) : tearLoop θ '' Icc 0 7 = tearBoundary θ := by
  rw [tearBoundary_eq_curve]; exact (L1424B.Hyp.arc_loop (hyp_teardrop h)).2

/-- The loop is continuous on `[0, 7]`. -/
theorem tearLoop_continuousOn (h : Angle θ) : ContinuousOn (tearLoop θ) (Icc 0 7) :=
  (L1424B.Hyp.arc_loop (hyp_teardrop h)).1.cont

/-- The loop is closed, starting and ending at `q(0)`, and passes through `q(γ)`, `P⁻`, `C(0)`,
`C(γ) = A(0)`, `A(γ)`, `P⁺` at the parameters `1, …, 6`. -/
theorem tearLoop_closed (θ : ℝ) :
    tearLoop θ 0 = q θ 0 ∧ tearLoop θ 1 = q θ (π - θ) ∧ tearLoop θ 2 = tearPm θ ∧
      tearLoop θ 3 = C θ 0 ∧ tearLoop θ 4 = C θ (π - θ) ∧ tearLoop θ 5 = A θ (π - θ) ∧
      tearLoop θ 6 = tearPp θ ∧ tearLoop θ 7 = q θ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [tearLoop, L1424B.loop, L1424B.cat]

/-- The specification's teardrop is the convex hull of the curve of Lemma 14.2.4: the two edges
lie in the hull of their end points. -/
theorem teardrop_eq_body (h : Angle θ) :
    teardrop θ = L1424.body (π - θ) (A θ) (C θ) (q θ) (tearPm θ) (tearPp θ) := by
  set S := A θ '' Icc 0 (π - θ) ∪ C θ '' Icc 0 (π - θ) ∪ q θ '' Icc 0 (π - θ)
  have hS : teardrop θ = convexHull ℝ S := rfl
  rw [hS, L1424.body, ← tearBoundary_eq_curve]
  refine subset_antisymm (convexHull_mono ?_) (convexHull_min ?_ (convex_convexHull ℝ S))
  · rintro z ((hz | hz) | hz)
    · exact Or.inl (Or.inr hz)
    · exact Or.inl (Or.inl (Or.inr hz))
    · exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
  · have hγ : (π - θ) ∈ Icc 0 (π - θ) := ⟨h.gamma_pos.le, le_rfl⟩
    have h0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, h.gamma_pos.le⟩
    have hsub := subset_convexHull ℝ S
    rintro z ((((hz | hz) | hz) | hz) | hz)
    · exact hsub (Or.inr hz)
    · exact (convex_convexHull ℝ S).segment_subset
        (hsub (Or.inr ⟨_, hγ, rfl⟩)) (hsub (Or.inl (Or.inr ⟨0, h0, rfl⟩))) hz
    · exact hsub (Or.inl (Or.inr hz))
    · exact hsub (Or.inl (Or.inl hz))
    · exact (convex_convexHull ℝ S).segment_subset
        (hsub (Or.inl (Or.inl ⟨_, hγ, rfl⟩))) (hsub (Or.inr ⟨0, h0, rfl⟩)) hz

/-! ## The complement of the boundary of a planar convex body -/

theorem comp_eq_of_split {F U V : Set ℝ²} (hUV : F = U ∪ V) (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) (hUc : IsPreconnected U) {p : ℝ²} (hp : p ∈ U) :
    connectedComponentIn F p = U := by
  refine subset_antisymm ?_ (hUc.subset_connectedComponentIn hp (hUV ▸ subset_union_left))
  have h := (isPreconnected_connectedComponentIn (x := p) (F := F)).subset_or_subset hU hV hd
    (hUV ▸ connectedComponentIn_subset F p)
  rcases h with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn (hUV ▸ Or.inl hp))) (Set.disjoint_left.1 hd hp)

/-- **The boundary of a convex body in the plane splits the plane as a Jordan curve does.** If
`K ⊂ ℝ²` is compact and convex with nonempty interior, then `ℝ² \ ∂K` has exactly two
components: the bounded one `int K` (the inside) and the unbounded one `ℝ² \ K` (the outside),
each with all of `∂K` in its closure. -/
theorem isJordanSplit_frontier_convex {K : Set ℝ²} (hconv : Convex ℝ K) (hK : IsCompact K)
    (hint : (interior K).Nonempty) :
    Jordan.IsJordanSplit (frontier K) ∧ Jordan.inside (frontier K) = interior K ∧
      Jordan.outside (frontier K) = Kᶜ := by
  have hcl : IsClosed K := hK.isClosed
  have hsplit : (frontier K)ᶜ = interior K ∪ Kᶜ := by
    ext p
    simp only [mem_compl_iff, mem_union]
    constructor
    · intro hp
      by_cases hpK : p ∈ K
      · left; rw [← self_sdiff_frontier]; exact ⟨hpK, hp⟩
      · right; exact hpK
    · rintro (hp | hp) hf
      · exact hf.2 hp
      · exact hp (hcl.frontier_subset hf)
  have hU : IsOpen (interior K) := isOpen_interior
  have hV : IsOpen Kᶜ := hcl.isOpen_compl
  have hd : Disjoint (interior K) Kᶜ :=
    Set.disjoint_left.2 fun p hp hq => hq (interior_subset hp)
  have hUc : IsConnected (interior K) := ⟨hint, hconv.interior.isPreconnected⟩
  have hVc : IsConnected Kᶜ :=
    Jordan.isConnected_compl_convex hconv hK (hint.mono interior_subset)
  have hUb : IsBounded (interior K) := hK.isBounded.subset interior_subset
  have hVb : ¬ IsBounded Kᶜ := Jordan.not_isBounded_compl hK.isBounded
  have cU : ∀ p ∈ interior K, connectedComponentIn (frontier K)ᶜ p = interior K :=
    fun p hp => comp_eq_of_split hsplit hU hV hd hUc.isPreconnected hp
  have cV : ∀ p ∈ Kᶜ, connectedComponentIn (frontier K)ᶜ p = Kᶜ :=
    fun p hp => comp_eq_of_split (hsplit.trans (union_comm _ _)) hV hU hd.symm
      hVc.isPreconnected hp
  have hin : Jordan.inside (frontier K) = interior K := by
    ext p
    constructor
    · rintro ⟨hpJ, hb⟩
      have : p ∈ interior K ∪ Kᶜ := hsplit ▸ hpJ
      rcases this with h | h
      · exact h
      · rw [cV p h] at hb; exact absurd hb hVb
    · intro hp
      exact ⟨fun hf => hf.2 hp, by rw [cU p hp]; exact hUb⟩
  have hout : Jordan.outside (frontier K) = Kᶜ := by
    ext p
    constructor
    · rintro ⟨hpJ, hb⟩
      have : p ∈ interior K ∪ Kᶜ := hsplit ▸ hpJ
      rcases this with h | h
      · rw [cU p h] at hb; exact absurd hUb hb
      · exact h
    · intro hp
      exact ⟨fun hf => hp (hcl.frontier_subset hf), by rw [cV p hp]; exact hVb⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hin, hout⟩
  · rw [hin]; exact hU
  · rw [hin]; exact hUc
  · rw [hin]; exact hUb
  · rw [hout]; exact hV
  · rw [hout]; exact hVc
  · rw [hout]; exact hVb
  · intro p hp; rw [hin] at hp ⊢; exact cU p hp
  · intro p hp; rw [hout] at hp ⊢; exact cV p hp
  · rw [hin, hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact frontier_subset_closure
  · rw [hout, frontier_eq_closure_inter_closure]
    exact inter_subset_right

/-! ## Definition 14.1.2 -/

/-- `∂ T_θ = Γ`: the boundary of the teardrop is the printed boundary curve (Lemma 14.2.4 at
`κ = γ`). -/
theorem frontier_teardrop (h : Angle θ) : frontier (teardrop θ) = tearBoundary θ := by
  rw [teardrop_eq_body h, tearBoundary_eq_curve]
  exact (L1424B.lemma_14_2_4_full (hyp_teardrop h)).1

theorem isCompact_teardrop' (h : Angle θ) : IsCompact (teardrop θ) := by
  rw [teardrop_eq_body h]; exact (L1424B.lemma_14_2_4_full (hyp_teardrop h)).2.1

theorem interior_teardrop_nonempty (h : Angle θ) : (interior (teardrop θ)).Nonempty := by
  rw [teardrop_eq_body h]; exact (L1424B.lemma_14_2_4_full (hyp_teardrop h)).2.2.2.1

/-- The printed boundary curve splits the plane into exactly two components, the bounded inside
`int T_θ` and the unbounded outside `ℝ² \ T_θ`. -/
theorem isJordanSplit_tearBoundary (h : Angle θ) :
    Jordan.IsJordanSplit (tearBoundary θ) ∧
      Jordan.inside (tearBoundary θ) = interior (teardrop θ) ∧
      Jordan.outside (tearBoundary θ) = (teardrop θ)ᶜ := by
  rw [← frontier_teardrop h]
  exact isJordanSplit_frontier_convex (convex_convexHull ℝ _) (isCompact_teardrop' h)
    (interior_teardrop_nonempty h)

/-- **Definition 14.1.2: the specification's teardrop is the printed enclosed region.** For
`π/2 ≤ θ < π`, the convex hull `teardrop θ` of the curves `A`, `C`, `q` equals the region
enclosed by the closed curve `q, [q(γ), C(0)], C, A, [A(γ), q(0)]`: the curve together with the
bounded components of its complement. -/
theorem teardrop_eq_tearEnclosed (h : Angle θ) : teardrop θ = tearEnclosed θ := by
  rw [tearEnclosed, (isJordanSplit_tearBoundary h).2.1, ← frontier_teardrop h, union_comm,
    ← closure_eq_interior_union_frontier, (isCompact_teardrop' h).isClosed.closure_eq]

/-- **Definition 14.1.2**, assembled. For `π/2 ≤ θ < π`, with `Γ` the printed boundary curve
(`tearBoundary θ`), traversed in the printed order by the closed loop `tearLoop θ` on `[0, 7]`:
`ℝ² \ Γ` has exactly two components, a bounded one and an unbounded one, each with all of `Γ`
in its closure; the region enclosed by `Γ` (`Γ` together with the bounded component) is the
specification's `teardrop θ`; and `Γ` is its boundary. -/
theorem definition_14_1_2 (h : Angle θ) :
    ContinuousOn (tearLoop θ) (Icc 0 7) ∧ tearLoop θ 0 = tearLoop θ 7 ∧
      tearLoop θ '' Icc 0 7 = tearBoundary θ ∧
      Jordan.IsJordanSplit (tearBoundary θ) ∧
      teardrop θ = tearEnclosed θ ∧
      Jordan.inside (tearBoundary θ) = interior (teardrop θ) ∧
      frontier (teardrop θ) = tearBoundary θ := by
  obtain ⟨h0, -, -, -, -, -, -, h7⟩ := tearLoop_closed θ
  exact ⟨tearLoop_continuousOn h, h0.trans h7.symm, tearLoop_image h,
    (isJordanSplit_tearBoundary h).1, teardrop_eq_tearEnclosed h,
    (isJordanSplit_tearBoundary h).2.1, frontier_teardrop h⟩

end AngledSofa.Paper.D1412
