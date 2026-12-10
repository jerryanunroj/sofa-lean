import SofaProof.Obtuse.Relaxed

/-!
# Part III: pattern-I caps (Definition 4.1.2, Proposition 4.1.3, Lemma 4.2.1)

For a hallway turning by `θ` the two outer normals sweep the arc `J = [π/2 − θ, π/2 + θ]`.
A cap is a compact convex set `K ⊆ P = Hstrip` with `h_K(π/2) = 1` and
`K = P ∩ ⋂_{ψ ∈ J} H_K(ψ)`. Its niche is the union of the open wedges `W_K(t)`, `0 ≤ t ≤ θ`, of
its supporting hallways, and `A(K) = |K ∖ N(K)|` (Definition 4.1.2).

The definitions make sense for every `θ ∈ (0, π)`. The interesting case of Part III is
`π/2 < θ < π`, where `J` is longer than `π` and a cap can float above the floor
(Lemma 4.2.1). For `θ ≤ π/2` these caps agree with the θ-caps of `Acute/Cap.lean`, as the
paper remarks after Definition 4.1.2; that comparison is not needed here.

## Main definitions

* `Jθ θ`, `IsCapI θ K`, `nicheI θ K`, `areaI θ K`, `IsGrounded K`, `IsTight θ K`.
* `capOf θ S = P ∩ ⋂_{ψ ∈ J} H_S(ψ)`, the cap `K_S` of Proposition 4.1.3.

## Main statements

* Proposition 4.1.3: `isCapI_capOf`, `subset_capOf_sdiff_nicheI`, `isTight_capOf`
  (for `S ∈ S_I` with `max_S p₂ = 1`), `sdiff_nicheI_mem_classI` (the converse) and
  `muI_eq_iSup_areaI` (`µ*_I = sup A(K)`).
* Lemma 4.2.1: `isGrounded_of_le_pi_div_two` (`θ ≤ π/2`), `isGrounded_iff`
  (`π/2 < θ < π`: grounded iff `a(0) + b(θ) ≥ 0`), `volume_le_of_not_isGrounded` and
  `areaI_le_of_not_isGrounded` (a cap that is not grounded has area at most `|cot θ|`).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

/-! ## Definition 4.1.2 -/

/-- The arc `J = [π/2 − θ, π/2 + θ]` swept by the two outer normals (Definition 4.1.2). -/
def Jθ (θ : ℝ) : Set ℝ := Icc (π / 2 - θ) (π / 2 + θ)

/-- A **cap** (Definition 4.1.2): a compact convex `K ⊆ P` with `h_K(π/2) = 1` and
`K = P ∩ ⋂_{ψ ∈ J} H_K(ψ)`. -/
structure IsCapI (θ : ℝ) (K : Set ℝ²) : Prop where
  convex : Convex ℝ K
  isCompact : IsCompact K
  nonempty : K.Nonempty
  subset : K ⊆ Hstrip
  supp_top : supportFn K (π / 2) = 1
  eq_iInter : K = Hstrip ∩ ⋂ ψ ∈ Jθ θ, hpLe ψ (supportFn K ψ)

/-- The niche `N(K) = ⋃_{0 ≤ t ≤ θ} W_K(t)` (Definition 4.1.2). -/
def nicheI (θ : ℝ) (K : Set ℝ²) : Set ℝ² := ⋃ t ∈ Icc 0 θ, wedgeS θ K t

/-- `A(K) = |K ∖ N(K)|` (Definition 4.1.2). -/
def areaI (θ : ℝ) (K : Set ℝ²) : ℝ≥0∞ := volume (K \ nicheI θ K)

/-- A cap is **grounded** if it meets the floor `{p₂ = 0}` (Definition 4.1.2). -/
def IsGrounded (K : Set ℝ²) : Prop := ∃ p ∈ K, p 1 = 0

/-- A cap is **tight** if every supporting line with normal in `J` meets `K ∖ N(K)`
(Definition 4.1.2). -/
def IsTight (θ : ℝ) (K : Set ℝ²) : Prop :=
  ∀ ψ ∈ Jθ θ, ∃ p ∈ K \ nicheI θ K, ⟪p, u ψ⟫ = supportFn K ψ

/-- `K_S = P ∩ ⋂_{ψ ∈ J} H_S(ψ)` (Proposition 4.1.3). -/
def capOf (θ : ℝ) (S : Set ℝ²) : Set ℝ² := Hstrip ∩ ⋂ ψ ∈ Jθ θ, hpLe ψ (supportFn S ψ)

variable {θ : ℝ}

theorem al_mem_Jθ {t : ℝ} (ht : t ∈ Icc 0 θ) : al θ t ∈ Jθ θ := by
  simp only [Jθ, al, mem_Icc]; constructor <;> linarith [ht.1, ht.2]

theorem be_mem_Jθ {t : ℝ} (ht : t ∈ Icc 0 θ) : be t ∈ Jθ θ := by
  simp only [Jθ, be, mem_Icc]; constructor <;> linarith [ht.1, ht.2]

theorem pi_div_two_mem_Jθ (hθ : 0 ≤ θ) : π / 2 ∈ Jθ θ := by
  simp only [Jθ, mem_Icc]; constructor <;> linarith

theorem isOpen_wedgeS (θ : ℝ) (K : Set ℝ²) (t : ℝ) : IsOpen (wedgeS θ K t) :=
  (isOpen_hpLt _ _).inter (isOpen_hpLt _ _)

theorem isOpen_nicheI (θ : ℝ) (K : Set ℝ²) : IsOpen (nicheI θ K) :=
  isOpen_biUnion fun t _ => isOpen_wedgeS θ K t

/-- The wedge depends only on the two support values. -/
theorem wedgeS_congr {K S : Set ℝ²} {t : ℝ} (ha : supportFn K (al θ t) = supportFn S (al θ t))
    (hb : supportFn K (be t) = supportFn S (be t)) : wedgeS θ K t = wedgeS θ S t := by
  simp only [wedgeS, ha, hb]

theorem nicheI_congr {K S : Set ℝ²} (h : ∀ ψ ∈ Jθ θ, supportFn K ψ = supportFn S ψ) :
    nicheI θ K = nicheI θ S := by
  simp only [nicheI]
  refine iUnion₂_congr fun t ht => wedgeS_congr (h _ (al_mem_Jθ ht)) (h _ (be_mem_Jθ ht))

theorem mem_Hstrip_iff {p : ℝ²} : p ∈ Hstrip ↔ 0 ≤ p 1 ∧ p 1 ≤ 1 := Iff.rfl

/-! ## Inner products with the end normals -/

theorem inner_u_al_zero' (θ : ℝ) (p : ℝ²) : ⟪p, u (al θ 0)⟫ = p 0 * sin θ + p 1 * cos θ := by
  rw [inner_eq, u_al_zero, u_al_one, sub_zero]

theorem inner_u_be_self (θ : ℝ) (p : ℝ²) : ⟪p, u (be θ)⟫ = -(p 0 * sin θ) + p 1 * cos θ := by
  rw [inner_eq, u_be_zero, u_be_one]; ring

/-! ## The cap `K_S` (Proposition 4.1.3) -/

section capOf

variable {S : Set ℝ²}

theorem subset_capOf (hS : IsCompact S) (hP : S ⊆ Hstrip) : S ⊆ capOf θ S := by
  intro p hp
  refine ⟨hP hp, mem_iInter₂.2 fun ψ _ => le_supportFn hS hp ψ⟩

theorem convex_capOf (θ : ℝ) (S : Set ℝ²) : Convex ℝ (capOf θ S) :=
  convex_Hstrip.inter (convex_iInter₂ fun ψ _ => convex_hpLe ψ _)

theorem isClosed_capOf (θ : ℝ) (S : Set ℝ²) : IsClosed (capOf θ S) :=
  isClosed_Hstrip.inter (isClosed_biInter fun ψ _ => isClosed_hpLe ψ _)

/-- The two end half-planes bound the cap horizontally inside the strip. -/
theorem isCompact_capOf (hθ : 0 < sin θ) (hθ0 : 0 ≤ θ) (S : Set ℝ²) :
    IsCompact (capOf θ S) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_capOf θ S) ?_
  set a := supportFn S (al θ 0)
  set b := supportFn S (be θ)
  set M := (|a| + |b| + 2) / sin θ + 1
  refine (Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := M)).subset ?_
  intro p hp
  have hP := hp.1
  have ha : ⟪p, u (al θ 0)⟫ ≤ a := by
    have := mem_iInter₂.1 hp.2 (al θ 0) (al_mem_Jθ ⟨le_rfl, hθ0⟩); exact this
  have hb : ⟪p, u (be θ)⟫ ≤ b := by
    have := mem_iInter₂.1 hp.2 (be θ) (be_mem_Jθ ⟨hθ0, le_rfl⟩); exact this
  rw [inner_u_al_zero'] at ha
  rw [inner_u_be_self] at hb
  have hc := abs_cos_le_one θ
  have hp1 : |p 1 * cos θ| ≤ 1 := by
    rw [abs_mul]
    have : |p 1| ≤ 1 := abs_le.2 ⟨by linarith [hP.1], hP.2⟩
    nlinarith [abs_nonneg (p 1), abs_nonneg (cos θ)]
  have hx : |p 0| ≤ (|a| + |b| + 2) / sin θ := by
    have h0 : |p 0 * sin θ| ≤ |a| + |b| + 2 := by
      rw [abs_le]
      obtain ⟨hl, hr⟩ := abs_le.1 hp1
      constructor
      · linarith [le_abs_self b, abs_nonneg a]
      · linarith [le_abs_self a, abs_nonneg b]
    rw [abs_mul, abs_of_pos hθ] at h0
    rw [le_div_iff₀ hθ]; exact h0
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h1 : |p 1| ≤ 1 := abs_le.2 ⟨by linarith [hP.1], hP.2⟩
  have hM0 : 0 ≤ (|a| + |b| + 2) / sin θ := by positivity
  calc √(‖p 0‖ ^ 2 + ‖p 1‖ ^ 2) ≤ √((|p 0| + |p 1|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        simp only [Real.norm_eq_abs]
        nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
    _ = |p 0| + |p 1| := Real.sqrt_sq (by positivity)
    _ ≤ M := by simp only [M]; linarith

theorem supportFn_capOf (hS : IsCompact S) (hne : S.Nonempty) (hP : S ⊆ Hstrip)
    (hθ : 0 < sin θ) (hθ0 : 0 ≤ θ) {ψ : ℝ} (hψ : ψ ∈ Jθ θ) :
    supportFn (capOf θ S) ψ = supportFn S ψ := by
  apply le_antisymm
  · rw [supportFn_le_iff (isCompact_capOf hθ hθ0 S) (hne.mono (subset_capOf hS hP))]
    intro p hp; exact mem_iInter₂.1 hp.2 ψ hψ
  · exact supportFn_mono (isCompact_capOf hθ hθ0 S) hne (subset_capOf hS hP) ψ

/-- **Proposition 4.1.3**: `K_S` is a cap when `max_S p₂ = 1`. -/
theorem isCapI_capOf (hS : IsCompact S) (hne : S.Nonempty) (hP : S ⊆ Hstrip)
    (hθ : 0 < sin θ) (hθ0 : 0 ≤ θ) (htop : supportFn S (π / 2) = 1) : IsCapI θ (capOf θ S) where
  convex := convex_capOf θ S
  isCompact := isCompact_capOf hθ hθ0 S
  nonempty := hne.mono (subset_capOf hS hP)
  subset := inter_subset_left
  supp_top := by rw [supportFn_capOf hS hne hP hθ hθ0 (pi_div_two_mem_Jθ hθ0), htop]
  eq_iInter := by
    conv_lhs => rw [capOf]
    congr 1
    refine iInter₂_congr fun ψ hψ => ?_
    rw [supportFn_capOf hS hne hP hθ hθ0 hψ]

theorem nicheI_capOf (hS : IsCompact S) (hne : S.Nonempty) (hP : S ⊆ Hstrip)
    (hθ : 0 < sin θ) (hθ0 : 0 ≤ θ) : nicheI θ (capOf θ S) = nicheI θ S :=
  nicheI_congr fun _ hψ => supportFn_capOf hS hne hP hθ hθ0 hψ

/-- **Proposition 4.1.3**: `S ⊆ K_S ∖ N(K_S)` for `S ∈ S_I`. -/
theorem subset_capOf_sdiff_nicheI (hS : S ∈ classI θ) (hne : S.Nonempty) (hθ : 0 < sin θ)
    (hθ0 : 0 ≤ θ) : S ⊆ capOf θ S \ nicheI θ (capOf θ S) := by
  obtain ⟨hc, hP, hfit⟩ := hS
  rw [nicheI_capOf hc hne hP hθ hθ0]
  intro p hp
  refine ⟨subset_capOf hc hP hp, ?_⟩
  simp only [nicheI, mem_iUnion, not_exists]
  intro t ht hw
  have hd := (exists_subset_hallAt_iff hθ.ne' hc).1 (hfit t ht)
  exact Set.disjoint_left.1 hd hp hw

/-- **Proposition 4.1.3**: `K_S` is tight. -/
theorem isTight_capOf (hS : S ∈ classI θ) (hne : S.Nonempty) (hθ : 0 < sin θ)
    (hθ0 : 0 ≤ θ) : IsTight θ (capOf θ S) := by
  intro ψ hψ
  obtain ⟨p, hp, he⟩ := exists_supportFn_eq hS.1 hne ψ
  exact ⟨p, subset_capOf_sdiff_nicheI hS hne hθ hθ0 hp,
    by rw [he, supportFn_capOf hS.1 hne hS.2.1 hθ hθ0 hψ]⟩

end capOf

/-- **Proposition 4.1.3** (converse): `K ∖ N(K) ∈ S_I` for every cap `K`. -/
theorem sdiff_nicheI_mem_classI {K : Set ℝ²} (hK : IsCapI θ K) (hθ : sin θ ≠ 0) :
    K \ nicheI θ K ∈ classI θ := by
  refine ⟨hK.isCompact.diff (isOpen_nicheI θ K), sdiff_subset.trans hK.subset, ?_⟩
  intro t ht
  refine ⟨outerC θ K t, ?_⟩
  rw [← suppHall_eq_hallAt hθ]
  intro p hp
  refine ⟨subset_QplusSθ hK.isCompact θ t hp.1, fun hw => hp.2 ?_⟩
  exact mem_iUnion₂.2 ⟨t, ht, hw⟩

/-- Translating a nonempty `S ∈ S_I` up to the ceiling keeps it in `S_I`. -/
theorem exists_translate_top {S : Set ℝ²} (hS : S ∈ classI θ) (hne : S.Nonempty) :
    ∃ v : ℝ², (· + v) '' S ∈ classI θ ∧ supportFn ((· + v) '' S) (π / 2) = 1 := by
  obtain ⟨hc, hP, hfit⟩ := hS
  set d := 1 - supportFn S (π / 2)
  have hle : supportFn S (π / 2) ≤ 1 :=
    (supportFn_le_iff hc hne _ _).2 fun p hp => by rw [inner_u_pi_div_two]; exact (hP hp).2
  refine ⟨!₂[0, d], ⟨hc.image (by fun_prop), ?_, fun t ht => ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h1 := le_supportFn hc hp (π / 2)
    rw [inner_u_pi_div_two] at h1
    have h2 := (hP hp).1
    simp only [mem_Hstrip_iff, PiLp.add_apply]
    simp only [d]
    constructor <;> simp <;> linarith
  · obtain ⟨y, hy⟩ := hfit t ht
    exact ⟨_, translate_mem_hallAt hy _⟩
  · rw [supportFn_translate hc hne, inner_u_pi_div_two]
    simp [d]

/-- **Proposition 4.1.3**: `µ*_I(θ) = sup {A(K) : K a cap}`. -/
theorem muI_eq_iSup_areaI (hθ : 0 < sin θ) (hθ0 : 0 ≤ θ) :
    muI θ = ⨆ (K : Set ℝ²) (_ : IsCapI θ K), areaI θ K := by
  apply le_antisymm
  · refine iSup₂_le fun S hS => ?_
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨v, hv, htop⟩ := exists_translate_top hS hne
    have hne' : ((· + v) '' S).Nonempty := hne.image _
    rw [← volume_translate S v]
    refine le_trans ?_ (le_iSup₂ (f := fun K (_ : IsCapI θ K) => areaI θ K) _
      (isCapI_capOf hv.1 hne' hv.2.1 hθ hθ0 htop))
    exact measure_mono (subset_capOf_sdiff_nicheI hv hne' hθ hθ0)
  · refine iSup₂_le fun K hK => ?_
    exact volume_le_muI (sdiff_nicheI_mem_classI hK hθ.ne')

/-! ## Lemma 4.2.1 -/

/-- **Lemma 4.2.1** (`θ ≤ π/2`): every cap is grounded. -/
theorem isGrounded_of_le_pi_div_two {K : Set ℝ²} (hK : IsCapI θ K)
    (hθ : θ ≤ π / 2) : IsGrounded K := by
  obtain ⟨p, hp⟩ := hK.nonempty
  refine ⟨!₂[p 0, 0], ?_, by simp⟩
  rw [hK.eq_iInter]
  refine ⟨by simp [mem_Hstrip_iff], mem_iInter₂.2 fun ψ hψ => ?_⟩
  have hle : ⟪p, u ψ⟫ ≤ supportFn K ψ := le_supportFn hK.isCompact hp ψ
  have hs : 0 ≤ sin ψ := by
    apply sin_nonneg_of_nonneg_of_le_pi <;> linarith [hψ.1, hψ.2]
  have hp1 := (hK.subset hp).1
  show ⟪!₂[p 0, 0], u ψ⟫ ≤ supportFn K ψ
  rw [inner_eq] at hle ⊢
  simp only [u_coord_zero, u_coord_one] at hle ⊢
  simp
  nlinarith

/-- **Lemma 4.2.1** (`π/2 < θ < π`): a cap is grounded iff `a(0) + b(θ) ≥ 0`. -/
theorem isGrounded_iff {K : Set ℝ²} (hK : IsCapI θ K) (h₀ : π / 2 < θ) (h₁ : θ < π) :
    IsGrounded K ↔ 0 ≤ supportFn K (al θ 0) + supportFn K (be θ) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h₁
  set a := supportFn K (al θ 0)
  set b := supportFn K (be θ)
  constructor
  · rintro ⟨p, hp, hp1⟩
    have ha := le_supportFn hK.isCompact hp (al θ 0)
    have hb := le_supportFn hK.isCompact hp (be θ)
    rw [inner_u_al_zero', hp1] at ha
    rw [inner_u_be_self, hp1] at hb
    simp only [zero_mul, add_zero] at ha hb
    linarith
  · intro hab
    obtain ⟨E, hE, hEa⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (al θ 0)
    obtain ⟨F, hF, hFb⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (be θ)
    rw [inner_u_al_zero'] at hEa
    rw [inner_u_be_self] at hFb
    have hE1 := (hK.subset hE).1
    have hF1 := (hK.subset hF).1
    set x := (a - b) / (2 * sin θ)
    have hxs : x * sin θ = (a - b) / 2 := by
      simp only [x]; field_simp
    refine ⟨!₂[x, 0], ?_, by simp⟩
    rw [hK.eq_iInter]
    refine ⟨by simp [mem_Hstrip_iff], mem_iInter₂.2 fun ψ hψ => ?_⟩
    show ⟪!₂[x, 0], u ψ⟫ ≤ supportFn K ψ
    have hval : ⟪!₂[x, 0], u ψ⟫ = x * cos ψ := by rw [inner_eq]; simp
    rw [hval]
    rcases le_total ψ (π / 2) with hψ2 | hψ2
    · -- compare with the contact `E` on the `α(0)`-wall
      refine le_trans ?_ (le_supportFn hK.isCompact hE ψ)
      rw [inner_eq]; simp only [u_coord_zero, u_coord_one]
      have hcψ : 0 ≤ cos ψ := cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1], hψ2⟩
      have hc2 : cos (ψ + θ) ≤ 0 :=
        cos_nonpos_of_pi_div_two_le_of_le (by linarith [hψ.1]) (by linarith [hψ.2])
      rw [cos_add] at hc2
      have key : x * cos ψ * sin θ ≤ (E 0 * cos ψ + E 1 * sin ψ) * sin θ := by
        have h1 : x * sin θ ≤ a := by rw [hxs]; linarith
        have h2 : x * sin θ * cos ψ ≤ a * cos ψ := mul_le_mul_of_nonneg_right h1 hcψ
        have h3 : 0 ≤ E 1 * -(cos ψ * cos θ - sin ψ * sin θ) :=
          mul_nonneg hE1 (by linarith)
        have : a = E 0 * sin θ + E 1 * cos θ := hEa.symm
        nlinarith
      exact le_of_mul_le_mul_right key hs
    · -- compare with the contact `F` on the `β(θ)`-wall
      refine le_trans ?_ (le_supportFn hK.isCompact hF ψ)
      rw [inner_eq]; simp only [u_coord_zero, u_coord_one]
      have hcψ : cos ψ ≤ 0 :=
        cos_nonpos_of_pi_div_two_le_of_le hψ2 (by linarith [hψ.2])
      have hc2 : 0 ≤ cos (ψ - θ) :=
        cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
      rw [cos_sub] at hc2
      have key : x * cos ψ * sin θ ≤ (F 0 * cos ψ + F 1 * sin ψ) * sin θ := by
        have h1 : -(x * sin θ) ≤ b := by rw [hxs]; linarith
        have h2 : -(x * sin θ) * -cos ψ ≤ b * -cos ψ :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
        have h3 : 0 ≤ F 1 * (cos ψ * cos θ + sin ψ * sin θ) := mul_nonneg hF1 hc2
        have : b = -(F 0 * sin θ) + F 1 * cos θ := hFb.symm
        nlinarith
      exact le_of_mul_le_mul_right key hs

/-- Cavalieri's principle with horizontal slices (as in `OnePhase/Area.lean`). -/
theorem volume_eq_lintegral_horizontal {A : Set ℝ²} (hA : MeasurableSet A) :
    volume A = ∫⁻ y, volume {x : ℝ | !₂[x, y] ∈ A} := by
  let toProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving toProd :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  rw [← hmp.symm.measure_preimage_equiv A, Measure.volume_eq_prod,
    Measure.prod_apply_symm (toProd.symm.measurable hA)]
  rfl

/-- **Lemma 4.2.1** (`π/2 < θ < π`): a cap that is not grounded has area at most `|cot θ|`.
Indeed it lies in the triangle cut out of `P` by its two end lines. -/
theorem volume_le_of_not_isGrounded {K : Set ℝ²} (hK : IsCapI θ K) (h₀ : π / 2 < θ)
    (h₁ : θ < π) (hg : ¬ IsGrounded K) : volume K ≤ ENNReal.ofReal |cos θ / sin θ| := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h₁
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h₀ (by linarith)
  set a := supportFn K (al θ 0)
  set b := supportFn K (be θ)
  have hab : a + b < 0 := by
    by_contra h; exact hg ((isGrounded_iff hK h₀ h₁).2 (by linarith))
  set T : Set ℝ² := {p | 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ p 0 * sin θ + p 1 * cos θ ≤ a ∧
    -(p 0 * sin θ) + p 1 * cos θ ≤ b}
  have hKT : K ⊆ T := by
    intro p hp
    have ha := le_supportFn hK.isCompact hp (al θ 0)
    have hb := le_supportFn hK.isCompact hp (be θ)
    rw [inner_u_al_zero'] at ha
    rw [inner_u_be_self] at hb
    exact ⟨(hK.subset hp).1, (hK.subset hp).2, ha, hb⟩
  have hTm : MeasurableSet T := by
    have c0 : Continuous fun p : ℝ² => p 0 := by fun_prop
    have c1 : Continuous fun p : ℝ² => p 1 := by fun_prop
    have hT : T = {p : ℝ² | 0 ≤ p 1} ∩ {p | p 1 ≤ 1} ∩
        ({p | p 0 * sin θ + p 1 * cos θ ≤ a} ∩ {p | -(p 0 * sin θ) + p 1 * cos θ ≤ b}) := by
      ext p; simp only [T, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [hT]
    refine IsClosed.measurableSet ?_
    exact ((isClosed_le continuous_const c1).inter (isClosed_le c1 continuous_const)).inter
      ((isClosed_le ((c0.mul continuous_const).add (c1.mul continuous_const)) continuous_const).inter
        (isClosed_le ((c0.mul continuous_const).neg.add (c1.mul continuous_const))
          continuous_const))
  set k := -(2 * cos θ) / sin θ
  have hk : 0 ≤ k := by simp only [k]; apply div_nonneg <;> linarith
  have hslice : ∀ y, volume {x : ℝ | !₂[x, y] ∈ T} ≤
      (Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (k * y)) y := by
    intro y
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hy]
      have hsub : {x : ℝ | !₂[x, y] ∈ T} ⊆
          Icc ((y * cos θ - b) / sin θ) ((a - y * cos θ) / sin θ) := by
        intro x hx
        simp only [T, mem_ofPred_eq] at hx
        simp at hx
        obtain ⟨-, -, h3, h4⟩ := hx
        constructor
        · rw [div_le_iff₀ hs]; linarith
        · rw [le_div_iff₀ hs]; linarith
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Icc]
      apply ENNReal.ofReal_le_ofReal
      have e1 : (a - y * cos θ) / sin θ - (y * cos θ - b) / sin θ =
          (a + b - 2 * y * cos θ) / sin θ := by ring
      have e2 : k * y = (-(2 * cos θ) * y) / sin θ := by simp only [k]; ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by nlinarith [hy.1]) hs.le
    · rw [indicator_of_notMem hy]
      have : {x : ℝ | !₂[x, y] ∈ T} = ∅ := by
        ext x
        simp only [T, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        simp only [mem_Icc, not_and_or, not_le] at hy
        intro hx
        simp at hx
        rcases hy with hy | hy <;> linarith [hx.1, hx.2.1]
      rw [this, measure_empty]
  calc volume K ≤ volume T := measure_mono hKT
    _ = ∫⁻ y, volume {x : ℝ | !₂[x, y] ∈ T} := volume_eq_lintegral_horizontal hTm
    _ ≤ ∫⁻ y, (Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (k * y)) y :=
        lintegral_mono hslice
    _ = ∫⁻ y in Icc (0 : ℝ) 1, ENNReal.ofReal (k * y) := lintegral_indicator measurableSet_Icc _
    _ = ENNReal.ofReal (∫ y in Icc (0 : ℝ) 1, k * y) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact (continuous_const.mul continuous_id).integrableOn_Icc
        · exact (ae_restrict_iff' measurableSet_Icc).2
            (Filter.Eventually.of_forall fun y hy => mul_nonneg hk hy.1)
    _ = ENNReal.ofReal |cos θ / sin θ| := by
        congr 1
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_const_mul, integral_id]
        rw [abs_of_neg (div_neg_of_neg_of_pos hc hs)]
        simp only [k]; ring

/-- **Lemma 4.2.1**: `A(K) ≤ |cot θ|` for a cap that is not grounded. -/
theorem areaI_le_of_not_isGrounded {K : Set ℝ²} (hK : IsCapI θ K) (h₀ : π / 2 < θ)
    (h₁ : θ < π) (hg : ¬ IsGrounded K) : areaI θ K ≤ ENNReal.ofReal |cos θ / sin θ| :=
  (measure_mono sdiff_subset).trans (volume_le_of_not_isGrounded hK h₀ h₁ hg)

end AngledSofa.Obtuse
