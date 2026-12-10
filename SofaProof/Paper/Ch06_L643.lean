import SofaProof.Acute.Defect

/-!
# Lemma 6.4.3 (polyline lengths), as printed

Lemma 6.4.3: let `K ∈ K_Θ`.
1. For `t ∈ Θ`, `H¹(∂N_Θ(K) ∩ ℓ(α, a − 1)) = τ_K(α(t))`, and apart from finitely many points this
   intersection lies on the boundary ray `{q_K(t) − λ v_α : λ ≥ 0}` of `W_K(t)`. The same holds
   for `β(t)` with the ray `{q_K(t) + λ v_β : λ ≥ 0}`.
2. For `φ ∈ Φ`, with `ℓ_φ = ℓ(φ, 0)`:
   `H¹(N_Θ(K) ∩ ℓ_φ) = H¹(∂N_Θ(K) ∩ ℓ_φ) = σ_K({φ + π}) − τ_K(φ)`.

Here `τ_K` is the quantity of Definition 6.4.2, the total length of the segments of the polyline
`p_K` of Theorem 6.4.1 on `ℓ(φ, h_K(φ) − 1)`:

* `polylineθ`: `p_K`, the graph of `max(max_Φ f, max_{t∈Θ} min(f_α, f_β))` (`gfnθ`) over
  `[(V_L)₁, (V_R)₁]`, as in the proof of Theorem 6.4.1;
* `tauPolyθ`: `H¹(p_K ∩ ℓ(φ, h_K(φ) − 1))` (crossing points have length zero);
* `tauPolyθ_eq_tauθ`: it equals the project's `tauθ` (which is defined by the `H¹` expressions of
  this lemma), so the identities below are not definitional;
* `lemma643_1_al`, `lemma643_1_be`, `lemma643_2`, `lemma643`: the lemma, with `τ_K = tauPolyθ`.
  The `H¹` values are stated in `ℝ≥0∞` (they are finite); `q_K(t)` is `innerC θ K t`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {Θ : Finset ℝ}

/-! ## The boundary rays of a wedge -/

/-- On the line `ℓ(α(t), a − 1)`, the boundary ray `{q_S(t) − λ v_α : λ ≥ 0}` of `W_S(t)` is the
half-line `⟪p, u_β⟫ ≤ b − 1`. -/
theorem l643_ray_al_iff (hθs : 0 < sin θ) (hc : 1 + cos θ ≠ 0) (S : Set ℝ²) (t : ℝ) {p : ℝ²}
    (hp : ⟪p, u (al θ t)⟫ = supportFn S (al θ t) - 1) :
    (∃ l : ℝ, 0 ≤ l ∧ p = innerC θ S t - l • v (al θ t)) ↔
      ⟪p, u (be t)⟫ ≤ supportFn S (be t) - 1 := by
  have hq1 := inner_innerC_u_al hθs.ne' hc S t
  have hq2 := inner_innerC_u_be hθs.ne' hc S t
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [inner_sub_left, real_inner_smul_left, inner_v_al_u_be, hq2]
    nlinarith
  · intro hle
    refine ⟨(supportFn S (be t) - 1 - ⟪p, u (be t)⟫) / sin θ, div_nonneg (by linarith) hθs.le, ?_⟩
    refine eq_of_inner_u_al_u_be (t := t) hθs.ne' ?_ ?_
    · rw [inner_sub_left, real_inner_smul_left, inner_v_u, hq1, hp]; ring
    · rw [inner_sub_left, real_inner_smul_left, inner_v_al_u_be, hq2]
      field_simp
      ring

/-- On the line `ℓ(β(t), b − 1)`, the boundary ray `{q_S(t) + λ v_β : λ ≥ 0}` of `W_S(t)` is the
half-line `⟪p, u_α⟫ ≤ a − 1`. -/
theorem l643_ray_be_iff (hθs : 0 < sin θ) (hc : 1 + cos θ ≠ 0) (S : Set ℝ²) (t : ℝ) {p : ℝ²}
    (hp : ⟪p, u (be t)⟫ = supportFn S (be t) - 1) :
    (∃ l : ℝ, 0 ≤ l ∧ p = innerC θ S t + l • v (be t)) ↔
      ⟪p, u (al θ t)⟫ ≤ supportFn S (al θ t) - 1 := by
  have hq1 := inner_innerC_u_al hθs.ne' hc S t
  have hq2 := inner_innerC_u_be hθs.ne' hc S t
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [inner_add_left, real_inner_smul_left, inner_v_be_u_al, hq1]
    nlinarith
  · intro hle
    refine ⟨(supportFn S (al θ t) - 1 - ⟪p, u (al θ t)⟫) / sin θ,
      div_nonneg (by linarith) hθs.le, ?_⟩
    refine eq_of_inner_u_al_u_be (t := t) hθs.ne' ?_ ?_
    · rw [inner_add_left, real_inner_smul_left, inner_v_be_u_al, hq1]
      field_simp
      ring
    · rw [inner_add_left, real_inner_smul_left, inner_v_u, hq2, hp]; ring

/-! ## The polyline and `τ_K` (Theorem 6.4.1, Definition 6.4.2) -/

variable (θ ω Θ) in
/-- The polyline `p_K` of Theorem 6.4.1: the graph of `φ = max(max_{Φ} f, max_{t∈Θ} min(f_α, f_β))`
(`gfnθ`) over `[(V_L)₁, (V_R)₁]`. -/
def polylineθ (hΘ : Θ.Nonempty) (K : Set ℝ²) : Set ℝ² :=
  {p | p 0 ∈ Icc (cornerL θ ω K 0) (cornerR θ K 0) ∧ p 1 = gfnθ θ ω Θ hΘ (supportFn K) (p 0)}

variable (θ ω Θ) in
/-- **Definition 6.4.2.** `τ_K(φ)`: the total length of the segments of the polyline `p_K` on the
line `ℓ(φ, h_K(φ) − 1)`, i.e. `H¹(p_K ∩ ℓ(φ, h_K(φ) − 1))` (the isolated crossing points have
length zero). -/
def tauPolyθ (hΘ : Θ.Nonempty) (K : Set ℝ²) (φ : ℝ) : ℝ :=
  (Measure.hausdorffMeasure 1 (polylineθ θ ω Θ hΘ K ∩ line φ (supportFn K φ - 1))).toReal

section Lemma643

variable (hP : PolySetupθ θ ω Θ) {K : Set ℝ²}
include hP

/-- The segments of `p_K` on `ℓ(φ, h_K(φ) − 1)` have total length `tauHθ(φ)`. -/
theorem tauPolyθ_eq_tauHθ (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ) :
    tauPolyθ θ ω Θ hP.nonempty K φ = tauHθ θ ω Θ hP.nonempty (supportFn K) φ := by
  have hsφ := hP.sin_pos hφ
  set h := supportFn K with hh
  set c := h φ - 1 with hc
  set a := cornerL θ ω K 0 with ha
  set b := cornerR θ K 0 with hb
  set G := {x | gfnθ θ ω Θ hP.nonempty h x = lineFn φ c x} with hG
  have hset : polylineθ θ ω Θ hP.nonempty K ∩ line φ c = lineOver φ c (Icc a b ∩ G) := by
    ext p
    simp only [polylineθ, line, lineOver, mem_inter_iff, mem_ofPred_eq, hG,
      inner_u_eq_iff_lineFn hsφ]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, h1, h2.symm.trans h3⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨⟨h1, h3.trans h2.symm⟩, h3⟩
  have hact : G = activeSet (gfnθ θ ω Θ hP.nonempty h) (famA1 h) famBs φ := by
    ext x
    simp only [hG, hc, activeSet, mem_ofPred_eq, famA1_add]
  have hvol : volume (Icc a b ∩ G) = volume (Ioo a b ∩ G) :=
    volume_eq_of_subset_union (Z := {a, b}) (inter_subset_inter_left _ Ioo_subset_Icc_self)
      (fun x ⟨hx, hxG⟩ => by
        rcases eq_or_lt_of_le hx.1 with h1 | h1
        · exact Or.inr (Or.inl h1.symm)
        rcases eq_or_lt_of_le hx.2 with h2 | h2
        · exact Or.inr (Or.inr h2)
        exact Or.inl ⟨⟨h1, h2⟩, hxG⟩)
      (toFinite _)
  have key := measureReal_activeSet_gfnθ hP hK hφ
  rw [← hact, ← hh, posU_eq_Iooθ hP hK, inter_comm] at key
  rw [tauPolyθ, ← hh, hset, hausdorffMeasure_lineOver hsφ, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.2 hsφ.le), ← measureReal_def, key]
  field_simp

/-- **Lemma 6.4.3** (identification): the polyline length `τ_K(φ)` of Definition 6.4.2 equals
the `H¹` expressions used to define `tauθ`. -/
theorem tauPolyθ_eq_tauθ (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ) :
    tauPolyθ θ ω Θ hP.nonempty K φ = tauθ θ ω Θ K φ := by
  rw [tauPolyθ_eq_tauHθ hP hK hφ, tauθ_eq_tauHθ hP hK hφ]

omit hP in
theorem l643_hc (hs : Setup θ ω) : 1 + cos θ ≠ 0 := by
  have := hs.cos_nonneg; positivity

/-- The polygon niche, and hence its closure, lies over `[(V_L)₁, (V_R)₁]`. -/
theorem l643_closure_subset (hK : IsPolyCapθ θ ω Θ K) :
    closure (polyNicheθ θ ω Θ K) ⊆ {p | p 0 ∈ Icc (cornerL θ ω K 0) (cornerR θ K 0)} := by
  refine closure_minimal (fun p hp => ?_) (isClosed_Icc.preimage (by fun_prop : Continuous fun p : ℝ² => p 0))
  rw [polyNicheθ_eq_nicheHθ hP hK.1] at hp
  have hx : p 0 ∈ posRθ θ ω Θ hP.nonempty (supportFn K) := lt_of_le_of_lt hp.1 hp.2
  have := posR_subset_posUθ hP hK hx
  rw [posU_eq_Iooθ hP hK] at this
  exact Ioo_subset_Icc_self this

theorem l643_hausdorff_lt_top (hK : IsPolyCapθ θ ω Θ K) {φ c : ℝ}
    (hφ : φ ∈ diamondθFin θ ω Θ) {X : Set ℝ²} (hX : X ⊆ closure (polyNicheθ θ ω Θ K)) :
    Measure.hausdorffMeasure 1 (X ∩ line φ c) ≠ ⊤ := by
  have hsub : X ∩ line φ c ⊆ lineOver φ c (Icc (cornerL θ ω K 0) (cornerR θ K 0)) :=
    fun p ⟨hpX, hpl⟩ => ⟨hpl, l643_closure_subset hP hK (hX hpX)⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [hausdorffMeasure_lineOver (hP.sin_pos hφ)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

/-- If the niche roof uses one of the two lines of `t ∈ Θ` at a non-tie point, then the wedge of
`t` is the active one there. -/
theorem l643_roofR_active {h : ℝ → ℝ} {x : ℝ} (hx : x ∉ tieAllθ θ ω Θ h) {t : ℝ} (ht : t ∈ Θ)
    {r : ℝ} (hr : r = al θ t ∨ r = be t) (he : roofRθ θ Θ hP.nonempty h x = lineFn r (h r - 1) x) :
    min (lineFn (al θ t) (h (al θ t) - 1) x) (lineFn (be t) (h (be t) - 1) x) =
      roofRθ θ Θ hP.nonempty h x := by
  obtain ⟨t', ht', he''⟩ := Θ.exists_mem_eq_sup' hP.nonempty
    fun t => min (lineFn (al θ t) (h (al θ t) - 1) x) (lineFn (be t) (h (be t) - 1) x)
  change roofRθ θ Θ hP.nonempty h x = _ at he''
  obtain ⟨r', hr', he'⟩ : ∃ r', (r' = al θ t' ∨ r' = be t') ∧
      roofRθ θ Θ hP.nonempty h x = lineFn r' (h r' - 1) x := by
    rcases min_choice (lineFn (al θ t') (h (al θ t') - 1) x)
      (lineFn (be t') (h (be t') - 1) x) with hm | hm
    · exact ⟨_, Or.inl rfl, he''.trans hm⟩
    · exact ⟨_, Or.inr rfl, he''.trans hm⟩
  have hrmem : r ∈ diamondθFin θ ω Θ := by
    rcases hr with rfl | rfl
    exacts [al_mem_diamondθFin ht, be_mem_diamondθFin ht]
  have hr'mem : r' ∈ diamondθFin θ ω Θ := by
    rcases hr' with rfl | rfl
    exacts [al_mem_diamondθFin ht', be_mem_diamondθFin ht']
  have hrr : r' = r := by
    by_contra hne
    apply hx
    refine ⟨(r', 1), mem_famSθ.2 ⟨hr'mem, le_rfl⟩, (r, 1), mem_famSθ.2 ⟨hrmem, le_rfl⟩,
      fun hq => hne (Prod.mk.inj hq).1, ?_⟩
    rw [famA_add_famB, famA_add_famB, Nat.cast_one, ← he', ← he]
  have htt : t' = t := by
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
    · simp only [al] at hrr; linarith
    · exact absurd hrr (hP.be_ne_al ht' ht)
    · exact absurd hrr.symm (hP.be_ne_al ht ht')
    · simp only [be] at hrr; linarith
  subst htt
  exact he''.symm

/-- Off finitely many points, the boundary of the niche on the inner line of `r ∈ {α(t), β(t)}`
lies in the closed half-plane `⟪p, u_{r₂}⟫ ≤ h_K(r₂) − 1` of the other wedge line. -/
theorem l643_frontier_line_finite (hK : IsPolyCapθ θ ω Θ K) {t : ℝ} (ht : t ∈ Θ) {r r₂ : ℝ}
    (hr : (r = al θ t ∧ r₂ = be t) ∨ (r = be t ∧ r₂ = al θ t)) :
    ((frontier (polyNicheθ θ ω Θ K) ∩ line r (supportFn K r - 1)) \
      {p | ⟪p, u r₂⟫ ≤ supportFn K r₂ - 1}).Finite := by
  rw [polyNicheθ_eq_nicheHθ hP hK.1]
  set h := supportFn K with hh
  set N := nicheHθ θ ω Θ hP.nonempty h with hN
  set c := h r - 1 with hc
  have hrmem : r ∈ diamondθFin θ ω Θ := by
    rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [al_mem_diamondθFin ht, be_mem_diamondθFin ht]
  have hr₂mem : r₂ ∈ diamondθFin θ ω Θ := by
    rcases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [be_mem_diamondθFin ht, al_mem_diamondθFin ht]
  have hrF : r ∉ fanθFin θ ω := by
    rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact fun hs => hP.al_ne_fan ht hs rfl
    · exact fun hs => hP.be_ne_fan ht hs rfl
  have hr' : r = al θ t ∨ r = be t := by
    rcases hr with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [Or.inl h1, Or.inr h1]
  have hsr := hP.sin_pos hrmem
  have hsr₂ := hP.sin_pos hr₂mem
  set Z := {x | floorFθ θ ω h x = lineFn r c x} with hZ
  have hZf : Z.Finite := finite_floorF_eq hP h hrmem (c := c) fun s hs =>
    Or.inl fun he => hrF (he ▸ hs)
  have hTf := tieAll_finiteθ hP h
  have hcont0 : Continuous fun q : ℝ² => q 0 := by fun_prop
  have hcont1 : Continuous fun q : ℝ² => q 1 := by fun_prop
  have hcf : Continuous fun q : ℝ² => floorFθ θ ω h (q 0) :=
    (continuous_floorFθ h).comp hcont0
  have hcr : Continuous fun q : ℝ² => roofRθ θ Θ hP.nonempty h (q 0) :=
    (continuous_roofRθ hP.nonempty h).comp hcont0
  have hcl : closure N ⊆ {q : ℝ² | floorFθ θ ω h (q 0) ≤ q 1 ∧
      q 1 ≤ roofRθ θ Θ hP.nonempty h (q 0)} :=
    closure_minimal (fun q hq => ⟨hq.1, hq.2.le⟩)
      ((isClosed_le hcf hcont1).inter (isClosed_le hcont1 hcr))
  have hint : {q : ℝ² | floorFθ θ ω h (q 0) < q 1 ∧
      q 1 < roofRθ θ Θ hP.nonempty h (q 0)} ⊆ interior N :=
    interior_maximal (fun q hq => ⟨hq.1.le, hq.2⟩)
      ((isOpen_lt hcf hcont1).inter (isOpen_lt hcont1 hcr))
  have hfinL : (lineOver r c (Z ∪ tieAllθ θ ω Θ h)).Finite := by
    rw [lineOver_eq_image hsr c]
    exact (hZf.union hTf).image _
  refine hfinL.subset ?_
  rintro p ⟨⟨hfr, hpl⟩, hnH⟩
  have hp1 : p 1 = lineFn r c (p 0) := (inner_u_eq_iff_lineFn hsr c p).1 hpl
  refine ⟨hpl, ?_⟩
  by_contra hE
  simp only [mem_union, not_or] at hE
  obtain ⟨hEZ, hET⟩ := hE
  obtain ⟨h1, h2⟩ := hcl hfr.1
  rcases eq_or_lt_of_le h1 with he | hlt
  · exact hEZ (show floorFθ θ ω h (p 0) = lineFn r c (p 0) by rw [he, hp1])
  rcases eq_or_lt_of_le h2 with he2 | hlt2
  · have hmin := l643_roofR_active hP hET ht hr' (he2.symm.trans hp1)
    have hle : lineFn r c (p 0) ≤ lineFn r₂ (h r₂ - 1) (p 0) := by
      rw [← he2, hp1] at hmin
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← hmin]; exact min_le_right _ _
      · rw [← hmin]; exact min_le_left _ _
    exact hnH ((le_lineFn_iff hsr₂ _ p).1 (hp1 ▸ hle))
  · exact hfr.2 (hint ⟨hlt, hlt2⟩)

/-- **Lemma 6.4.3(1)**, as printed, for the line `ℓ(α(t), a − 1)`:
`H¹(∂N_Θ(K) ∩ ℓ(α, a − 1)) = τ_K(α(t))` (the polyline length of Definition 6.4.2), and apart from
finitely many points this intersection lies on the boundary ray `{q_K(t) − λ v_α : λ ≥ 0}` of
`W_K(t)`. -/
theorem lemma643_1_al (hK : IsPolyCapθ θ ω Θ K) {t : ℝ} (ht : t ∈ Θ) :
    Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩
        line (al θ t) (supportFn K (al θ t) - 1)) =
      ENNReal.ofReal (tauPolyθ θ ω Θ hP.nonempty K (al θ t)) ∧
    ((frontier (polyNicheθ θ ω Θ K) ∩ line (al θ t) (supportFn K (al θ t) - 1)) \
      {p | ∃ l : ℝ, 0 ≤ l ∧ p = innerC θ K t - l • v (al θ t)}).Finite := by
  have hφ := al_mem_diamondθFin (θ := θ) (ω := ω) ht
  have hpin : al θ t ∉ pinnedθ θ ω := by
    rintro (hm | hm)
    · exact hP.al_ne_fan ht (al_mem_fanθFin θ ω) hm
    · exact hP.al_ne_fan ht (pi_div_two_mem_fanθFin θ ω) (mem_singleton_iff.1 hm)
  refine ⟨?_, ?_⟩
  · rw [tauPolyθ_eq_tauθ hP hK hφ, tauθ, if_neg hpin, ENNReal.ofReal_toReal]
    exact l643_hausdorff_lt_top hP hK hφ frontier_subset_closure
  · refine (l643_frontier_line_finite hP hK ht (Or.inl ⟨rfl, rfl⟩)).subset ?_
    rintro p ⟨⟨hfr, hpl⟩, hnR⟩
    refine ⟨⟨hfr, hpl⟩, fun hH => hnR ?_⟩
    exact (l643_ray_al_iff hP.setup.sin_pos (l643_hc hP.setup) K t hpl).2 hH

/-- **Lemma 6.4.3(1)**, as printed, for the line `ℓ(β(t), b − 1)`, with the boundary ray
`{q_K(t) + λ v_β : λ ≥ 0}`. -/
theorem lemma643_1_be (hK : IsPolyCapθ θ ω Θ K) {t : ℝ} (ht : t ∈ Θ) :
    Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩
        line (be t) (supportFn K (be t) - 1)) =
      ENNReal.ofReal (tauPolyθ θ ω Θ hP.nonempty K (be t)) ∧
    ((frontier (polyNicheθ θ ω Θ K) ∩ line (be t) (supportFn K (be t) - 1)) \
      {p | ∃ l : ℝ, 0 ≤ l ∧ p = innerC θ K t + l • v (be t)}).Finite := by
  have hφ := be_mem_diamondθFin (θ := θ) (ω := ω) ht
  have hpin : be t ∉ pinnedθ θ ω := by
    rintro (hm | hm)
    · exact hP.be_ne_fan ht (al_mem_fanθFin θ ω) hm
    · exact hP.be_ne_fan ht (pi_div_two_mem_fanθFin θ ω) (mem_singleton_iff.1 hm)
  refine ⟨?_, ?_⟩
  · rw [tauPolyθ_eq_tauθ hP hK hφ, tauθ, if_neg hpin, ENNReal.ofReal_toReal]
    exact l643_hausdorff_lt_top hP hK hφ frontier_subset_closure
  · refine (l643_frontier_line_finite hP hK ht (Or.inr ⟨rfl, rfl⟩)).subset ?_
    rintro p ⟨⟨hfr, hpl⟩, hnR⟩
    refine ⟨⟨hfr, hpl⟩, fun hH => hnR ?_⟩
    exact (l643_ray_be_iff hP.setup.sin_pos (l643_hc hP.setup) K t hpl).2 hH

/-- **Lemma 6.4.3(2)**, as printed: for `φ ∈ Φ` and the side `ℓ_φ = ℓ(φ, 0)` of `Υ`,
`H¹(N_Θ(K) ∩ ℓ_φ) = H¹(∂N_Θ(K) ∩ ℓ_φ) = σ_K({φ + π}) − τ_K(φ)`, with `τ_K` the polyline length
of Definition 6.4.2. -/
theorem lemma643_2 (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφF : φ ∈ fanθFin θ ω) :
    Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0) =
        Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩ line φ 0) ∧
      Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0) =
        ENNReal.ofReal (edgeLength K (φ + π) - tauPolyθ θ ω Θ hP.nonempty K φ) := by
  have hφ : φ ∈ diamondθFin θ ω Θ := mem_diamondθFin_of_fan hφF
  have hsφ := hP.sin_pos hφ
  have hpin : φ ∈ pinnedθ θ ω := by
    rcases mem_fanθFin.1 hφF with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hφ1 : supportFn K φ = 1 := by
    rcases mem_fanθFin.1 hφF with rfl | rfl
    exacts [hK.1.supp_end, hK.1.supp_top]
  have hline0 : line φ 0 = line φ (supportFn K φ - 1) := by rw [hφ1, sub_self]
  -- the second identity
  have hfin : Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0) ≠ ⊤ :=
    l643_hausdorff_lt_top hP hK hφ subset_closure
  have hsecond : Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0) =
      ENNReal.ofReal (edgeLength K (φ + π) - tauPolyθ θ ω Θ hP.nonempty K φ) := by
    rw [tauPolyθ_eq_tauθ hP hK hφ, tauθ, if_pos hpin, ← hline0, sub_sub_cancel,
      ENNReal.ofReal_toReal hfin]
  refine ⟨?_, hsecond⟩
  -- the first identity
  rw [hline0, polyNicheθ_eq_nicheHθ hP hK.1]
  set h := supportFn K with hh
  set N := nicheHθ θ ω Θ hP.nonempty h with hN
  set c := h φ - 1 with hc
  have hfge : ∀ x, lineFn φ c x ≤ floorFθ θ ω h x := fun x =>
    Finset.le_sup' (fun s => lineFn s (h s - 1) x) hφF
  set A := actFθ θ ω h φ ∩ posRθ θ ω Θ hP.nonempty h with hA
  have hniche : N ∩ line φ c = lineOver φ c A := by
    ext p
    simp only [hN, nicheHθ, line, mem_inter_iff, mem_ofPred_eq, lineOver, hA, actFθ, posRθ,
      inner_u_eq_iff_lineFn hsφ]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [h3] at h1 h2
      have h4 := le_antisymm h1 (hfge _)
      exact ⟨h3, h4, h4 ▸ h2⟩
    · rintro ⟨h3, h4, h5⟩
      rw [h3]
      exact ⟨⟨h4.le, h4 ▸ h5⟩, rfl⟩
  have hcont0 : Continuous fun q : ℝ² => q 0 := by fun_prop
  have hcont1 : Continuous fun q : ℝ² => q 1 := by fun_prop
  have hcf : Continuous fun q : ℝ² => floorFθ θ ω h (q 0) :=
    (continuous_floorFθ h).comp hcont0
  have hcr : Continuous fun q : ℝ² => roofRθ θ Θ hP.nonempty h (q 0) :=
    (continuous_roofRθ hP.nonempty h).comp hcont0
  have hcl : closure N ⊆ {q : ℝ² | floorFθ θ ω h (q 0) ≤ q 1 ∧
      q 1 ≤ roofRθ θ Θ hP.nonempty h (q 0)} :=
    closure_minimal (fun q hq => ⟨hq.1, hq.2.le⟩)
      ((isClosed_le hcf hcont1).inter (isClosed_le hcont1 hcr))
  -- `∂N ∩ ℓ_φ` lies over `A` up to the finite tie set
  have hup : frontier N ∩ line φ c ⊆ lineOver φ c (A ∪ tieAllθ θ ω Θ h) := by
    rintro p ⟨hfr, hpl⟩
    have hp1 : p 1 = lineFn φ c (p 0) := (inner_u_eq_iff_lineFn hsφ c p).1 hpl
    refine ⟨hpl, ?_⟩
    obtain ⟨h1, h2⟩ := hcl hfr.1
    have hfl : floorFθ θ ω h (p 0) = lineFn φ c (p 0) :=
      le_antisymm (hp1 ▸ h1) (hfge _)
    rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
    · right
      obtain ⟨r, hr, hrF, hre⟩ := roofR_mem'θ hP h (p 0)
      refine ⟨(r, 1), mem_famSθ.2 ⟨hr, le_rfl⟩, (φ, 1), mem_famSθ.2 ⟨hφ, le_rfl⟩,
        fun hq => hrF ((Prod.mk.inj hq).1 ▸ hφF), ?_⟩
      rw [famA_add_famB, famA_add_famB, Nat.cast_one, ← hre, ← he, hfl]
    · exact Or.inl ⟨hfl, hlt⟩
  -- every point of `N ∩ ℓ_φ` is a boundary point
  have hlow : N ∩ line φ c ⊆ frontier N ∩ line φ c := by
    rintro p ⟨hpN, hpl⟩
    refine ⟨⟨subset_closure hpN, fun hint => ?_⟩, hpl⟩
    have hp1 : p 1 = lineFn φ c (p 0) := (inner_u_eq_iff_lineFn hsφ c p).1 hpl
    have hfl : floorFθ θ ω h (p 0) = p 1 := le_antisymm hpN.1 (hp1 ▸ hfge _)
    set g : ℝ → ℝ² := fun δ => p - δ • (!₂[0, 1] : ℝ²) with hg
    have hgc : Continuous g := by rw [hg]; fun_prop
    have hg0 : g 0 = p := by simp [hg]
    have htend : Tendsto g (𝓝[>] 0) (𝓝 p) := by
      rw [← hg0]; exact hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), g δ ∈ N :=
      htend.eventually (mem_interior_iff_mem_nhds.1 hint)
    obtain ⟨δ, hδN, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
    have e0 : g δ 0 = p 0 := by simp [hg]
    have e1 : g δ 1 = p 1 - δ := by simp [hg]
    have := hδN.1
    rw [e0, e1] at this
    have hδ' : (0 : ℝ) < δ := hδ
    linarith
  have hvol : volume (A ∪ tieAllθ θ ω Θ h) = volume A :=
    volume_eq_of_subset_union subset_union_left le_rfl (tieAll_finiteθ hP h)
  refine le_antisymm (measure_mono hlow) ?_
  calc Measure.hausdorffMeasure 1 (frontier N ∩ line φ c)
      ≤ Measure.hausdorffMeasure 1 (lineOver φ c (A ∪ tieAllθ θ ω Θ h)) := measure_mono hup
    _ = Measure.hausdorffMeasure 1 (N ∩ line φ c) := by
        rw [hausdorffMeasure_lineOver hsφ, hvol, hniche, hausdorffMeasure_lineOver hsφ]

/-- **Lemma 6.4.3**, as printed (both parts), with `τ_K` the polyline length of
Definition 6.4.2. -/
theorem lemma643 (hK : IsPolyCapθ θ ω Θ K) :
    (∀ t ∈ Θ,
      (Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩
          line (al θ t) (supportFn K (al θ t) - 1)) =
        ENNReal.ofReal (tauPolyθ θ ω Θ hP.nonempty K (al θ t)) ∧
      ((frontier (polyNicheθ θ ω Θ K) ∩ line (al θ t) (supportFn K (al θ t) - 1)) \
        {p | ∃ l : ℝ, 0 ≤ l ∧ p = innerC θ K t - l • v (al θ t)}).Finite) ∧
      (Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩
          line (be t) (supportFn K (be t) - 1)) =
        ENNReal.ofReal (tauPolyθ θ ω Θ hP.nonempty K (be t)) ∧
      ((frontier (polyNicheθ θ ω Θ K) ∩ line (be t) (supportFn K (be t) - 1)) \
        {p | ∃ l : ℝ, 0 ≤ l ∧ p = innerC θ K t + l • v (be t)}).Finite)) ∧
    (∀ φ ∈ fanθFin θ ω,
      Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0) =
          Measure.hausdorffMeasure 1 (frontier (polyNicheθ θ ω Θ K) ∩ line φ 0) ∧
        Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ 0) =
          ENNReal.ofReal (edgeLength K (φ + π) - tauPolyθ θ ω Θ hP.nonempty K φ)) :=
  ⟨fun _ ht => ⟨lemma643_1_al hP hK ht, lemma643_1_be hP hK ht⟩,
    fun _ hφ => lemma643_2 hP hK hφ⟩

end Lemma643

end AngledSofa.Paper
