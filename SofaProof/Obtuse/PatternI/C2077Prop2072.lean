import SofaProof.Obtuse.PatternI.C2076Thm2075
import SofaProof.Obtuse.PatternI.C2076Lem2061
import SofaProof.Obtuse.PatternI.C2077Cor2024

/-!
# Proposition 20.7.2 (a unit chord)

"Let `e_K(α(0)) = [V_R, p]`, `h = p₂`, `d(t) = a(t) − p · u_α(t) ≥ 0`, and suppose `h > 0`. Then
there is `u` with `π/2 < u < θ`, `e_K(α(u)) = {p + u_α(u)}`, `[V_R, p) ⊂ W(u)`,
`d(u) = 1 = max_{[0,θ]} d`. In particular `h ≤ 1 − cos(θ − u)`."

We follow the printed proof.

* "The upper end `p` belongs to `S` by the limiting contact property. It therefore avoids `N(K)`,
  but Corollary 20.2.4 puts it in `cl N(K)`." (`vtxP_al0_mem`, `exists_active`.)
* "For `0 ≤ t ≤ γ`, Lemma 20.6.1(a) at the end face gives `d(t) ≤ (1 − h) sin t/s ≤ 1 − h`. For
  `γ ≤ t ≤ θ`, part (b) gives `B_p(t) < 0`. Now `p` can avoid the wedge only if `d(t) ≤ 1`.
  Since `d(θ) = 1 − h`, every active parameter lies in `(γ, θ)` and maximizes `d` with value
  one." Here `γ = π − θ`.
* "At this maximum the left derivative is nonnegative and the right derivative nonpositive …
  The face consists of the single point `r = p + u_α(u)`." We argue with the support
  inequalities directly: for `z` on the face, `λ = (z − p) · v_α(u)` satisfies
  `λ sin e ≤ 1 − cos e` for all small `e` of both signs, so `λ = 0` (`face_eq`).
* "Testing `r` against the support at `p` gives `cos u ≤ 0`. Equality would put
  `r = p + v_α(0)` beyond the upper end of the same face. Thus `u > π/2`." (`pi_div_two_lt`.)
* "Along the face in direction `v_α(0)` the function `A_·(u)` has slope `sin u > 0` and vanishes
  at `p`, while `B_·(u) < 0` throughout by Lemma 20.6.1(b). Hence `[V_R, p) ⊂ W(u)`. Finally
  `r₂ = h + cos(θ − u) ≤ 1`."

The inputs are Theorem 20.2.3 (for groundedness), Corollary 20.2.4 and Proposition 20.5.2 (for
`ℓ_bot > 1/s`); Lemma 20.6.1 is proved (`L2061`, `L2066`).

## Main statements

* `P2072.exists_active`: a point of `cl N(K)` lies in some closed wedge.
* `P2072.face_eq`: a maximum of `d` with value one at an interior time gives the unit chord.
* `prop2072_of`: **Proposition 20.7.2**, and `prop2072_of'` with Corollary 20.2.4 proved
  (`cor2024_of`, `C2077Cor2024.lean`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace P2072

variable {θ : ℝ} {K S : Set ℝ²}

/-! ## Trigonometric facts -/

theorem inner_u_decomp (p : ℝ²) (φ ψ : ℝ) :
    ⟪p, u ψ⟫ = ⟪p, u φ⟫ * cos (ψ - φ) + ⟪p, v φ⟫ * sin (ψ - φ) := by
  conv_lhs => rw [decomp_u_v φ p]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_u_u_cos, inner_v_u_sin]

/-- If `λ sin e ≤ 1 − cos e` for all `e ∈ (0, b]`, then `λ ≤ 0`. -/
theorem nonpos_of_le {l b : ℝ} (hb : 0 < b) (h : ∀ e ∈ Ioc 0 b, l * sin e ≤ 1 - cos e) :
    l ≤ 0 := by
  by_contra hl
  push Not at hl
  set e := min b (min 1 (l / 2)) with he
  have he0 : 0 < e := lt_min hb (lt_min one_pos (by linarith))
  have heb : e ≤ b := min_le_left _ _
  have he1 : e ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hel : e ≤ l / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hs := mul_le_sin he0.le (he1.trans (by linarith [pi_gt_three]))
  have hc : 1 - e ^ 2 / 2 ≤ cos e := one_sub_sq_div_two_le_cos
  have key := h e ⟨he0, heb⟩
  have h1 : l * (2 / π * e) ≤ e ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hs hl.le
    linarith
  have hpi := pi_pos
  have h2 : l * 4 ≤ π * e := by
    have h3 : l * (2 / π * e) = 2 * l * e / π := by field_simp
    rw [h3, div_le_iff₀ hpi] at h1
    nlinarith
  have hpi4 : π < 4 := pi_lt_four
  nlinarith

theorem eq_zero_of_le {l a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ e ∈ Icc (-a) b, l * sin e ≤ 1 - cos e) : l = 0 := by
  refine le_antisymm (nonpos_of_le hb fun e he => h e ⟨by linarith [he.1], he.2⟩) ?_
  have := nonpos_of_le (l := -l) ha fun e he => by
    have := h (-e) ⟨by linarith [he.2], by linarith [he.1]⟩
    rw [sin_neg, cos_neg] at this
    linarith
  linarith

/-! ## The active parameter -/

theorem continuous_aval (hK : IsCapI θ K) (p : ℝ²) : Continuous (Aval θ K p) := by
  have hs := continuous_supportFn hK.isCompact hK.nonempty
  have hal : Continuous (al θ) := by unfold al; fun_prop
  have h1 : Continuous fun w => ⟪p, u (al θ w)⟫ := by simp only [L2066.inner_al]; fun_prop
  have h2 : Continuous fun w => supportFn K (al θ w) := hs.comp hal
  exact h1.sub (h2.sub continuous_const)

theorem continuous_bval (hK : IsCapI θ K) (p : ℝ²) : Continuous (Bval K p) := by
  have hs := continuous_supportFn hK.isCompact hK.nonempty
  have hbe : Continuous be := by unfold be; fun_prop
  have h1 : Continuous fun w => ⟪p, u (be w)⟫ := by simp only [L2066.inner_be]; fun_prop
  have h2 : Continuous fun w => supportFn K (be w) := hs.comp hbe
  exact h1.sub (h2.sub continuous_const)

theorem abs_inner_u_le (z : ℝ²) (ψ : ℝ) : |⟪z, u ψ⟫| ≤ ‖z‖ := by
  have := abs_real_inner_le_norm z (u ψ)
  rwa [norm_u, mul_one] at this

/-- "We first locate a wedge touching `p`": a point of `cl N(K)` lies in some closed wedge,
`A_p(w) ≤ 0` and `B_p(w) ≤ 0` for some `w ∈ [0, θ]`. -/
theorem exists_active (hK : IsCapI θ K) (hθ : 0 ≤ θ) {p : ℝ²}
    (hp : p ∈ closure (nicheI θ K)) :
    ∃ w ∈ Icc 0 θ, Aval θ K p w ≤ 0 ∧ Bval K p w ≤ 0 := by
  by_contra hcon
  push Not at hcon
  set g : ℝ → ℝ := fun w => max (Aval θ K p w) (Bval K p w) with hg
  have gc : Continuous g := (continuous_aval hK p).max (continuous_bval hK p)
  have gpos : ∀ w ∈ Icc 0 θ, 0 < g w := by
    intro w hw
    rcases le_or_gt (Aval θ K p w) 0 with h | h
    · exact lt_max_of_lt_right (hcon w hw h)
    · exact lt_max_of_lt_left h
  obtain ⟨w₀, hw₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hθ) gc.continuousOn
  set m := g w₀
  have hm : 0 < m := gpos w₀ hw₀
  obtain ⟨z, hz, hzd⟩ := Metric.mem_closure_iff.1 hp m hm
  simp only [nicheI, mem_iUnion, exists_prop] at hz
  obtain ⟨t, ht, hzt⟩ := hz
  have hgt : m ≤ g t := hmin ht
  have hd : ‖z - p‖ < m := by rw [← dist_eq_norm, dist_comm]; exact hzd
  have hA : |⟪z - p, u (al θ t)⟫| ≤ ‖z - p‖ := abs_inner_u_le _ _
  have hB : |⟪z - p, u (be t)⟫| ≤ ‖z - p‖ := abs_inner_u_le _ _
  rw [inner_sub_left] at hA hB
  have h1 : ⟪z, u (al θ t)⟫ < supportFn K (al θ t) - 1 := hzt.1
  have h2 : ⟪z, u (be t)⟫ < supportFn K (be t) - 1 := hzt.2
  have hmax : m ≤ Aval θ K p t ∨ m ≤ Bval K p t := by
    rcases le_total (Aval θ K p t) (Bval K p t) with h | h
    · right; simpa [hg, max_eq_right h] using hgt
    · left; simpa [hg, max_eq_left h] using hgt
  unfold Aval Bval at hmax
  rcases hmax with h | h
  · have := (abs_le.1 hA).1; linarith
  · have := (abs_le.1 hB).1; linarith

/-! ## The unit chord -/

/-- "At this maximum the left derivative is nonnegative and the right derivative nonpositive.
They are the minimum and maximum tangential coordinates of the supporting face relative to `p`.
Both must therefore vanish. The face consists of the single point `r = p + u_α(u)`." -/
theorem face_eq (hK : IsCapI θ K) {p : ℝ²} {w : ℝ} (hw : w ∈ Ioo 0 θ)
    (hle : ∀ t ∈ Icc 0 θ, supportFn K (al θ t) - ⟪p, u (al θ t)⟫ ≤ 1)
    (heq : supportFn K (al θ w) - ⟪p, u (al θ w)⟫ = 1) :
    edge K (al θ w) = {p + u (al θ w)} := by
  have key : ∀ z ∈ edge K (al θ w), z = p + u (al θ w) := by
    intro z hz
    set l := ⟪z, v (al θ w)⟫ - ⟪p, v (al θ w)⟫ with hl
    have hz2 : ⟪z, u (al θ w)⟫ = supportFn K (al θ w) := hz.2
    have hl0 : l = 0 := by
      refine eq_zero_of_le (a := w) (b := θ - w) hw.1 (by linarith [hw.2]) fun e he => ?_
      have ht : w + e ∈ Icc 0 θ := ⟨by linarith [he.1], by linarith [he.2]⟩
      have h1 := hle (w + e) ht
      have h2 := le_supportFn hK.isCompact hz.1 (al θ (w + e))
      have ee : al θ (w + e) - al θ w = e := by unfold al; ring
      rw [inner_u_decomp z (al θ w), ee] at h2
      rw [inner_u_decomp p (al θ w), ee] at h1
      rw [hz2] at h2
      have ha : supportFn K (al θ w) = ⟪p, u (al θ w)⟫ + 1 := by linarith
      rw [ha] at h2
      rw [hl]
      nlinarith
    apply eq_of_inner_u_v_eq (t := al θ w)
    · rw [hz2, inner_add_left, inner_u_u]; linarith
    · rw [inner_add_left, inner_u_v]; linarith
  ext z
  constructor
  · intro hz; exact key z hz
  · intro hz
    rw [mem_singleton_iff] at hz
    obtain ⟨z₀, hz₀⟩ := edge_nonempty hK.isCompact hK.nonempty (al θ w)
    rw [hz, ← key z₀ hz₀]
    exact hz₀

/-- "The upper end `p` belongs to `S` by the limiting contact property": the faces
`e_K(α(t))`, `t ↓ 0`, meet `S` (`h_S = h_K` on `J`) and converge to `v⁺_K(α(0))`. -/
theorem vtxP_al0_mem (hθ : 0 < θ) (hG : GenSet θ K S) : vtxP K (al θ 0) ∈ S := by
  have hSc := hG.compact
  choose f hf using fun s => edge_nonempty hSc hG.nonempty s
  have e0 : al θ 0 = π / 2 - θ := by unfold al; ring
  have hev : ∀ᶠ s in 𝓝[>] (al θ 0), f s ∈ edge K s := by
    filter_upwards [Ioo_mem_nhdsGT (show al θ 0 < π / 2 + θ by rw [e0]; linarith)] with s hs
    exact L2066.edge_sub hG ⟨by rw [e0] at hs; linarith [hs.1], hs.2.le⟩ (hf s)
  exact hSc.isClosed.mem_of_tendsto
    (tendsto_of_mem_edge_right hG.cap.isCompact hG.cap.nonempty _ hev)
    (Eventually.of_forall fun s => (hf s).1)

end P2072

open P2072 in
/-- **Proposition 20.7.2** (a unit chord), from Theorem 20.2.3 (groundedness), Corollary 20.2.4
and Proposition 20.5.2 (`ℓ_bot > 1/s`). -/
theorem prop2072_of (h2023 : Thm2023) (h2024 : Cor2024) (h2052 : Prop2052) : Prop2072 := by
  intro θ h0 h1 K S hU hseq hh
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hπ
  have hK := hU.cap
  have hKc := hK.isCompact
  have hKne := hK.nonempty
  obtain ⟨-, hg, -, -⟩ := h2023 θ h0 h1 K hseq
  obtain ⟨hlen, -, -⟩ := (h2052 θ h0 h1).2.2 K hK hg hU.area
  have hls : 1 < floorLen K * sin θ := by
    rw [div_lt_iff₀ hs] at hlen; exact hlen
  set p := vtxP K (al θ 0) with hp
  have hpe : p ∈ edge K (al θ 0) := vtxP_mem_edge hKc hKne _
  have hpK : p ∈ K := hpe.1
  have hp1 : p 1 ≤ 1 := (hK.subset hpK).2
  -- `V_R` lies on the end face, below `p`
  have hVR : VR K ∈ edge K (al θ 0) := P2052.VR_edge h0 hπ hK hg
  have hVR1 : VR K 1 = 0 := rfl
  have hpv : ⟪p, v (al θ 0)⟫ = edgeMax K (al θ 0) := inner_vtxP_v K _
  have hVRv : ⟪VR K, v (al θ 0)⟫ < ⟪p, v (al θ 0)⟫ := by
    have hle := inner_v_le_edgeMax hKc hVR
    rw [← hpv] at hle
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have heq : VR K = p := by
        apply eq_of_inner_u_v_eq (t := al θ 0)
        · rw [hVR.2, hpe.2]
        · exact h
      have := congrArg (fun z : ℝ² => z 1) heq
      simp only [hVR1] at this
      linarith
  have hlpos : 0 < edgeLength K (al θ 0) := by
    have := edgeMin_le_inner_v hKc hVR
    unfold edgeLength; linarith
  -- `p ∈ S`, so `p ∉ N(K)`, but `p ∈ cl N(K)`
  have hpS : p ∈ S := vtxP_al0_mem hθ0 (UnsepMax.genSet hU)
  have hpN : p ∉ nicheI θ K := (hU.sub hpS).2
  have hpW : ∀ t ∈ Icc 0 θ, p ∉ wedgeS θ K t := fun t ht hpt =>
    hpN (mem_iUnion₂.2 ⟨t, ht, hpt⟩)
  have hJ : al θ 0 ∈ Jθ θ \ {π / 2} := by
    refine ⟨al_mem_Jθ ⟨le_rfl, hθ0.le⟩, ?_⟩
    rw [mem_singleton_iff]; unfold al; intro h; linarith
  have hpcl : p ∈ closure (nicheI θ K) := h2024 θ h0 h1 K hseq _ hJ hlpos hpe
  obtain ⟨w, hw, hAw, -⟩ := exists_active hK hθ0.le hpcl
  -- the bounds on `d`
  set d : ℝ → ℝ := fun t => supportFn K (al θ t) - ⟪p, u (al θ t)⟫ with hd
  have hdA : ∀ t, d t = 1 - Aval θ K p t := fun t => by simp only [hd, Aval]; ring
  have hdlow : ∀ t ∈ Icc 0 (π - θ), d t ≤ 1 - p 1 := by
    intro t ht
    have htI : t ∈ Icc 0 θ := ⟨ht.1, by linarith [ht.2]⟩
    obtain ⟨r, hr, hre⟩ := exists_supportFn_eq hKc hKne (al θ t)
    have h := L2061.support_al hK hπ le_rfl hθ0 hpe hr htI
    rw [sub_zero, sub_zero, inner_sub_left, hre] at h
    have hr1 : r 1 ≤ 1 := (hK.subset hr).2
    have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
    have hsle : sin t ≤ sin θ := by
      rw [← sin_pi_sub θ]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, pi_pos]) (by linarith) ht.2
    have h2 : (r 1 - p 1) * sin t / sin θ ≤ 1 - p 1 := by
      rw [div_le_iff₀ hs]
      have : (r 1 - p 1) * sin t ≤ (1 - p 1) * sin t := mul_le_mul_of_nonneg_right (by linarith) hst
      nlinarith
    simp only [hd]; linarith
  have hBneg : ∀ t ∈ Icc (π - θ) θ, Bval K p t < 0 := by
    intro t ht
    have := L2066.bval_le hK hg hπ (L2061.floorLen_nonneg hK hg) le_rfl hθ0 ht.2
      (by linarith [ht.1]) hpe
    linarith
  have hdhigh : ∀ t ∈ Icc (π - θ) θ, d t ≤ 1 := by
    intro t ht
    have htI : t ∈ Icc 0 θ := ⟨by linarith [ht.1], ht.2⟩
    have hA : 0 ≤ Aval θ K p t := by
      by_contra hA
      push Not at hA
      have hB := hBneg t ht
      unfold Aval at hA
      unfold Bval at hB
      exact hpW t htI ⟨(show ⟪p, u (al θ t)⟫ < supportFn K (al θ t) - 1 by linarith),
        (show ⟪p, u (be t)⟫ < supportFn K (be t) - 1 by linarith)⟩
    rw [hdA]; linarith
  have hdle : ∀ t ∈ Icc 0 θ, d t ≤ 1 := by
    intro t ht
    rcases le_total t (π - θ) with h | h
    · linarith [hdlow t ⟨ht.1, h⟩]
    · exact hdhigh t ⟨h, ht.2⟩
  have hdθ : d θ = 1 - p 1 := by
    have e : al θ θ = π / 2 := by unfold al; ring
    simp only [hd, e, hK.supp_top, inner_u_pi_div_two]
  -- the active parameter maximizes `d` with value one, in `(π − θ, θ)`
  have hdw1 : 1 ≤ d w := by rw [hdA]; linarith
  have hwγ : π - θ < w := by
    by_contra h
    push Not at h
    linarith [hdlow w ⟨hw.1, h⟩]
  have hwθ : w < θ := by
    rcases lt_or_eq_of_le hw.2 with h | h
    · exact h
    · rw [h] at hdw1; linarith
  have hdw : d w = 1 := le_antisymm (hdle w hw) hdw1
  have hw' : w ∈ Ioo 0 θ := ⟨by linarith, hwθ⟩
  have hface : edge K (al θ w) = {p + u (al θ w)} := face_eq hK hw' hdle hdw
  -- the chord ends inside `K`
  have hrK : p + u (al θ w) ∈ K :=
    edge_subset K _ (by rw [hface]; exact mem_singleton _)
  -- `w > π/2`
  have hwπ2 : π / 2 < w := by
    have htest := le_supportFn hKc hrK (al θ 0)
    rw [← hpe.2, inner_add_left, inner_u_u_cos] at htest
    have e : al θ 0 - al θ w = -w := by unfold al; ring
    rw [e, cos_neg] at htest
    have hcw : cos w ≤ 0 := by linarith
    rcases lt_or_eq_of_le (show π / 2 ≤ w by
        by_contra h; push Not at h
        have := cos_pos_of_mem_Ioo ⟨by linarith, h⟩; linarith) with h | h
    · exact h
    · exfalso
      have hu : u (al θ w) = v (al θ 0) := by
        rw [← h, ← u_add_pi_div_two]; congr 1; unfold al; ring
      rw [hu] at hrK
      have hre : p + v (al θ 0) ∈ edge K (al θ 0) := by
        refine ⟨hrK, ?_⟩
        show ⟪p + v (al θ 0), u (al θ 0)⟫ = supportFn K (al θ 0)
        rw [inner_add_left, inner_v_u, add_zero, hpe.2]
      have := inner_v_le_edgeMax hKc hre
      rw [inner_add_left, inner_v_v, hpv] at this
      linarith
  have hsw : 0 < sin w := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨w, ⟨hwπ2, hwθ⟩, hface, ?_, hdw, hdle, ?_⟩
  · -- `[V_R, p) ⊂ W(w)`
    rintro z ⟨hzs, hzp⟩
    rw [mem_singleton_iff] at hzp
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hzs
    have hze : a • VR K + b • p ∈ edge K (al θ 0) := by
      refine ⟨hK.convex hVR.1 hpK ha hb hab, ?_⟩
      show ⟪a • VR K + b • p, u (al θ 0)⟫ = supportFn K (al θ 0)
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hVR.2, hpe.2, ← add_mul,
        hab, one_mul]
    have hzv : ⟪a • VR K + b • p, v (al θ 0)⟫ < ⟪p, v (al θ 0)⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have ha0 : 0 < a := by
        rcases lt_or_eq_of_le ha with h | h
        · exact h
        · exfalso; apply hzp
          rw [← h, zero_smul, zero_add, show b = 1 by linarith, one_smul]
      have hb' : b = 1 - a := by linarith
      rw [hb']
      nlinarith [mul_lt_mul_of_pos_left hVRv ha0]
    refine ⟨?_, ?_⟩
    · show ⟪a • VR K + b • p, u (al θ w)⟫ < supportFn K (al θ w) - 1
      have e1 := L2066.inner_face hze (al θ w)
      have e2 := L2066.inner_face hpe (al θ w)
      have ee : al θ w - al θ 0 = w := by unfold al; ring
      rw [ee] at e1 e2
      have : supportFn K (al θ w) - ⟪p, u (al θ w)⟫ = 1 := hdw
      nlinarith [mul_lt_mul_of_pos_right hzv hsw]
    · have := L2066.bval_le hK hg hπ (L2061.floorLen_nonneg hK hg) le_rfl hθ0 hwθ.le
        (by linarith) hze
      show ⟪a • VR K + b • p, u (be w)⟫ < supportFn K (be w) - 1
      unfold Bval at this
      linarith
  · -- `h ≤ 1 − cos(θ − u)`
    have hr1 : (p + u (al θ w)) 1 ≤ 1 := (hK.subset hrK).2
    rw [PiLp.add_apply, Acute.u_al_one] at hr1
    linarith

/-- **Proposition 20.7.2** from Theorem 20.2.3 and Proposition 20.5.2, with Corollary 20.2.4
from Theorem 20.2.3 (`cor2024_of`). -/
theorem prop2072_of' (h2023 : Thm2023) (h2052 : Prop2052) : Prop2072 :=
  prop2072_of h2023 (cor2024_of h2023) h2052

end AngledSofa.Obtuse.PatternI.C2076
