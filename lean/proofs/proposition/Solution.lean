-- trureturing-ref: 83f09341cbb0bcc9a12ebf34cc5329ef751faf20
import Target
import D5.S3.Arith.Additive.HooshmandG1Refutation
import Mathlib.Data.Int.Interval
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Cardinal
open Hooshmand324iLower
open scoped Pointwise

private def difference (A : Set ℤ) : Set ℤ :=
  {z | ∃ a ∈ A, ∃ a' ∈ A, a - a' = z}

private theorem sub_mem_difference {A : Set ℤ} {a a' : ℤ}
    (ha : a ∈ A) (ha' : a' ∈ A) : a - a' ∈ difference A :=
  ⟨a, ha, a', ha', rfl⟩

private theorem neg_mem_difference {A : Set ℤ} {z : ℤ}
    (hz : z ∈ difference A) : -z ∈ difference A := by
  obtain ⟨a, ha, a', ha', rfl⟩ := hz
  exact ⟨a', ha', a, ha, by omega⟩

/-- Swapping the two coordinates and commuting addition preserves directness. -/
private theorem direct_left_iff_right (A B : Set ℤ) : direct B A ↔ direct A B := by
  have swap : ∀ X Y : Set ℤ, direct X Y → direct Y X := by
    intro X Y h p q hpq
    apply Prod.swap_injective
    apply h
    change (p.2 : ℤ) + (p.1 : ℤ) = q.2 + q.1
    simpa only [add_comm] using hpq
  exact ⟨swap B A, swap A B⟩

/-- Left and right maximal direct packings give the same lower subindex on ℤ. -/
theorem hooshmand324i_left_lower_eq_right (A : Set ℤ) :
    sInf {c | ∃ B : Set ℤ,
      direct B A ∧ (∀ C : Set ℤ, B ⊆ C → direct C A → C ⊆ B) ∧ Cardinal.mk B = c} =
      lowerIndex A := by
  unfold lowerIndex
  congr 1
  ext c
  constructor
  · rintro ⟨B, hB, hmax, hc⟩
    exact ⟨B, ⟨(direct_left_iff_right A B).1 hB, fun C hBC hC =>
      hmax C hBC ((direct_left_iff_right A C).2 hC)⟩, hc⟩
  · rintro ⟨B, ⟨hB, hmax⟩, hc⟩
    exact ⟨B, (direct_left_iff_right A B).2 hB, fun C hBC hC =>
      hmax C hBC ((direct_left_iff_right A C).1 hC), hc⟩

/-- Transport the fixed upstream collision criterion to the additive group of integers. -/
private theorem direct_iff_no_collision (A B : Set ℤ) :
    direct A B ↔ ∀ b ∈ B, ∀ c ∈ B, b - c ∈ difference A → b = c := by
  have h := D5.S3.Arith.Additive.HooshmandG1Refutation.direct_iff_no_collision
    (G := Multiplicative ℤ) A B
  change direct A B ↔ _ at h
  rw [h]
  have mem_diff (z : ℤ) :
      Multiplicative.ofAdd z ∈ D5.S3.Arith.Additive.HooshmandG1Refutation.leftDiff
        (G := Multiplicative ℤ) A ↔ z ∈ difference A := by
    change (∃ u : ℤ, -u ∈ A ∧ ∃ v : ℤ, v ∈ A ∧ u + v = z) ↔ _
    constructor
    · rintro ⟨u, hu, v, hv, he⟩
      exact ⟨v, hv, -u, hu, by omega⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨-v, by simpa using hv, u, hu, by omega⟩
  constructor
  · intro hd b hb c hc hbc
    exact hd b hb c hc ((mem_diff _).2 hbc)
  · intro hd b hb c hc hbc
    exact hd b hb c hc ((mem_diff _).1 hbc)

private def covers (A B : Set ℤ) : Prop :=
  ∀ x : ℤ, ∃ b ∈ B, x - b ∈ difference A

/-- The covering criterion in equation (1), with directness and maximality both retained. -/
private theorem subfactor_iff_direct_and_covers {A : Set ℤ} (hA : A.Nonempty) (B : Set ℤ) :
    rightSubfactor A B ↔ direct A B ∧ covers A B := by
  classical
  constructor
  · rintro ⟨hdir, hmax⟩
    refine ⟨hdir, fun x => ?_⟩
    by_contra h
    push Not at h
    have hx : x ∈ B := hmax (insert x B) (Set.subset_insert x B)
      ((direct_iff_no_collision _ _).2 (by
        intro b hb c hc hd
        rcases Set.mem_insert_iff.mp hb with hbx | hb
        · rcases Set.mem_insert_iff.mp hc with hcx | hc
          · exact hbx.trans hcx.symm
          · exact (h c hc (by simpa only [hbx] using hd)).elim
        · rcases Set.mem_insert_iff.mp hc with hcx | hc
          · exact (h b hb (by simpa only [hcx, neg_sub] using neg_mem_difference hd)).elim
          · exact (direct_iff_no_collision _ _).1 hdir b hb c hc hd))
      (Set.mem_insert x B)
    obtain ⟨a, ha⟩ := hA
    apply h x hx
    simpa using sub_mem_difference ha ha
  · rintro ⟨hdir, hcover⟩
    refine ⟨hdir, ?_⟩
    intro C hBC hC x hx
    obtain ⟨b, hb, hd⟩ := hcover x
    have he := (direct_iff_no_collision _ _).1 hC x hx b (hBC hb) hd
    rwa [he]

private theorem exists_subfactor (A : Set ℤ) : ∃ B, rightSubfactor A B := by
  obtain ⟨B, hB⟩ := zorn_subset {C : Set ℤ | direct A C} (by
    intro family hfamily hchain
    refine ⟨⋃₀ family, (direct_iff_no_collision _ _).2 ?_,
      fun C hC => Set.subset_sUnion_of_mem hC⟩
    intro b hb c hc hd
    obtain ⟨S, hS, hb⟩ := Set.mem_sUnion.mp hb
    obtain ⟨T, hT, hc⟩ := Set.mem_sUnion.mp hc
    rcases hchain.total hS hT with hST | hTS
    · exact (direct_iff_no_collision _ _).1 (hfamily hT) b (hST hb) c hc hd
    · exact (direct_iff_no_collision _ _).1 (hfamily hS) b hb c (hTS hc) hd)
  exact ⟨B, hB.prop, fun C hBC hC => hB.le_of_ge hC hBC⟩

private theorem lower_eq {A : Set ℤ} {c : Cardinal}
    (hmin : ∀ B, rightSubfactor A B → c ≤ Cardinal.mk B)
    (hwitness : ∃ B, rightSubfactor A B ∧ Cardinal.mk B = c) :
    lowerIndex A = c := by
  change sInf {d | ∃ B : Set ℤ, rightSubfactor A B ∧ Cardinal.mk B = d} = c
  refine le_antisymm (csInf_le' hwitness) (le_csInf ⟨c, hwitness⟩ ?_)
  rintro _ ⟨B, hB, rfl⟩
  exact hmin B hB

private theorem powers_nonempty (k : ℕ) : (powers k).Nonempty :=
  ⟨_, ⟨0, rfl⟩⟩

private theorem difference_powers (k : ℕ) (z : ℤ) :
    z ∈ difference (powers k) ↔
      ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ m ^ k - n ^ k = z := by
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
    exact ⟨m, n, by positivity, by positivity, rfl⟩
  · rintro ⟨m, n, hm, hn, rfl⟩
    exact sub_mem_difference
      ⟨m.toNat, by simp [Int.toNat_of_nonneg hm]⟩
      ⟨n.toNat, by simp [Int.toNat_of_nonneg hn]⟩

private theorem first_power_lower : lowerIndex (powers 1) = 1 := by
  have hD (z : ℤ) : z ∈ difference (powers 1) := by
    apply (difference_powers 1 z).2
    by_cases hz : 0 ≤ z
    · exact ⟨z, 0, hz, le_rfl, by simp⟩
    · exact ⟨0, -z, by omega, by omega, by simp⟩
  refine lower_eq (fun B hB => ?_) ⟨{0}, ?_, mk_singleton 0⟩
  · obtain ⟨b, hb, _⟩ := ((subfactor_iff_direct_and_covers (powers_nonempty _) _).1 hB).2 0
    rw [← mk_singleton b]
    exact mk_le_mk_of_subset (Set.singleton_subset_iff.mpr hb)
  · refine (subfactor_iff_direct_and_covers (powers_nonempty _) _).2 ⟨?_, fun x => ⟨0, by simp, hD _⟩⟩
    exact (direct_iff_no_collision _ _).2 (by simp)

private theorem square_residue (m : ℤ) : m ^ 2 % 4 = 0 ∨ m ^ 2 % 4 = 1 := by
  have hm0 : m = 2 * (m / 2) + m % 2 := by omega
  rcases Int.emod_two_eq_zero_or_one m with hm | hm
  · have he : m ^ 2 = 4 * (m / 2) ^ 2 := by
      have h : m = 2 * (m / 2) := by omega
      conv_lhs => rw [h]
      ring
    left
    omega
  · have he : m ^ 2 = 4 * ((m / 2) ^ 2 + m / 2) + 1 := by
      have h : m = 2 * (m / 2) + 1 := by omega
      conv_lhs => rw [h]
      ring
    right
    omega

private theorem square_difference (z : ℤ) :
    z ∈ difference (powers 2) ↔ z % 4 ≠ 2 := by
  constructor
  · intro hz
    obtain ⟨m, n, _, _, hm⟩ := (difference_powers 2 z).1 hz
    rcases square_residue m with h | h <;>
      rcases square_residue n with h' | h' <;> omega
  · intro hz
    have nonneg (x : ℤ) (hx : 0 ≤ x) (hr : x % 4 ≠ 2) :
        x ∈ difference (powers 2) := by
      apply (difference_powers 2 x).2
      by_cases hodd : x % 2 = 1
      · refine ⟨x / 2 + 1, x / 2, by omega, by omega, ?_⟩
        have h : 2 * (x / 2) + 1 = x := by omega
        calc
          _ = 2 * (x / 2) + 1 := by ring
          _ = x := h
      · by_cases hzero : x = 0
        · exact ⟨0, 0, le_rfl, le_rfl, by simp [hzero]⟩
        · refine ⟨x / 4 + 1, x / 4 - 1, by omega, by omega, ?_⟩
          have h : 4 * (x / 4) = x := by omega
          calc
            _ = 4 * (x / 4) := by ring
            _ = x := h
    by_cases hn : 0 ≤ z
    · exact nonneg z hn hz
    · simpa using neg_mem_difference (nonneg (-z) (by omega) (by omega))

private theorem mk_pair {b c : ℤ} (h : b ≠ c) : Cardinal.mk (↑({b, c} : Set ℤ)) = 2 := by
  rw [Cardinal.mk_insert (by simpa using h), mk_singleton]
  norm_num

private theorem second_power_lower : lowerIndex (powers 2) = 2 := by
  refine lower_eq (fun B hB => ?_) ⟨{0, 2}, ?_, mk_pair (by decide)⟩
  · have hcover := ((subfactor_iff_direct_and_covers (powers_nonempty _) _).1 hB).2
    obtain ⟨b, hb, _⟩ := hcover 0
    obtain ⟨c, hc, hd⟩ := hcover (b + 2)
    have hbc : b ≠ c := by
      intro he
      have hr := (square_difference _).1 hd
      omega
    rw [← mk_pair hbc]
    exact mk_le_mk_of_subset (Set.pair_subset_iff.mpr ⟨hb, hc⟩)
  · refine (subfactor_iff_direct_and_covers (powers_nonempty _) _).2 ⟨?_, ?_⟩
    · apply (direct_iff_no_collision _ _).2
      intro b hb c hc hd
      have hr := (square_difference _).1 hd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb hc
      omega
    · intro x
      by_cases hx : x % 4 = 2
      · exact ⟨2, by simp, (square_difference _).2 (by omega)⟩
      · exact ⟨0, by simp, (square_difference _).2 (by simpa using hx)⟩

/-- Positive differences below t^6 are among the images of two small rectangles. -/
private theorem truncated_differences (k : ℕ) (hk : 3 ≤ k) (t : ℤ) (ht : 1 ≤ t) :
    ∃ D : Finset ℤ, (D.card : ℤ) ≤ 2 * t ^ 5 ∧
      ∀ z : ℤ, 0 < z → z < t ^ 6 → z ∈ difference (powers k) → z ∈ D := by
  classical
  let small := Finset.Ico (0 : ℤ) (t ^ 2)
  let large := Finset.Ico (0 : ℤ) (t ^ 3)
  let f : ℤ × ℤ → ℤ := fun p => p.1 ^ k - p.2 ^ k
  let g : ℤ × ℤ → ℤ := fun p => p.1 ^ k - (p.1 - p.2) ^ k
  refine ⟨((small.product small).image f) ∪ ((large.product small).image g), ?_, ?_⟩
  · have hsmall : (small.card : ℤ) = t ^ 2 := by
      simpa [small] using Int.card_Ico_of_le 0 (t ^ 2) (by positivity)
    have hlarge : (large.card : ℤ) = t ^ 3 := by
      simpa [large] using Int.card_Ico_of_le 0 (t ^ 3) (by positivity)
    have hcard₁ : (((small.product small).image f).card : ℤ) ≤ t ^ 2 * t ^ 2 := by
      rw [← hsmall, ← Int.natCast_mul, ← Finset.card_product]
      exact_mod_cast Finset.card_image_le
    have hcard₂ : (((large.product small).image g).card : ℤ) ≤ t ^ 3 * t ^ 2 := by
      rw [← hlarge, ← hsmall, ← Int.natCast_mul, ← Finset.card_product]
      exact_mod_cast Finset.card_image_le
    have hpow : t ^ 4 ≤ t ^ 5 := pow_le_pow_right₀ ht (by decide)
    calc
      _ ≤ (((small.product small).image f).card : ℤ) +
          (((large.product small).image g).card : ℤ) := by
        exact_mod_cast Finset.card_union_le _ _
      _ ≤ 2 * t ^ 5 := by nlinarith
  · intro z hz hzt hD
    obtain ⟨m, n, hm, hn, he⟩ := (difference_powers k z).1 hD
    have hnm : n < m := by
      by_contra! hmn
      have h := pow_le_pow_left₀ hm hmn k
      omega
    by_cases hmt : m < t ^ 2
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(m, n), Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨hm, hmt⟩, Finset.mem_Ico.mpr ⟨hn, hnm.trans hmt⟩⟩, he⟩
    · have hm1 : 1 ≤ m := by omega
      have hkn : k - 1 + 1 = k := by omega
      have hmono := pow_le_pow_left₀ hn hnm.le (k - 1)
      have htwo : m ^ 2 ≤ m ^ (k - 1) := pow_le_pow_right₀ hm1 (by omega)
      have hdiff : (m - n) * m ^ 2 ≤ z := calc
        _ ≤ (m - n) * m ^ (k - 1) :=
          mul_le_mul_of_nonneg_left htwo (by omega)
        _ ≤ m ^ k - n ^ k := by
          have hn' := mul_le_mul_of_nonneg_right hmono hn
          rw [← hkn, pow_succ, pow_succ]
          rw [hkn] at *
          nlinarith
        _ = z := he
      have hm2 : m ^ 2 ≤ z := by
        calc
          m ^ 2 = m ^ 2 * 1 := by ring
          _ ≤ m ^ 2 * (m - n) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
          _ ≤ z := by simpa only [mul_comm] using hdiff
      have hmt₃ : m < t ^ 3 := by
        by_contra! h
        have h' := pow_le_pow_left₀ (by positivity : 0 ≤ t ^ 3) h 2
        rw [← pow_mul] at h'
        norm_num at h'
        omega
      have hdn : m - n < t ^ 2 := by
        by_contra! h
        have h' := pow_le_pow_left₀ (by positivity : 0 ≤ t ^ 2) (le_of_not_gt hmt) 2
        rw [← pow_mul] at h'
        norm_num at h'
        have ht' : t ^ 6 ≤ (m - n) * m ^ 2 := calc
          _ = t ^ 2 * t ^ 4 := by ring
          _ ≤ _ := mul_le_mul h h' (by positivity) (by omega)
        omega
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(m, m - n), Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨hm, hmt₃⟩, Finset.mem_Ico.mpr ⟨by omega, hdn⟩⟩, ?_⟩
      have hn' : m - (m - n) = n := by omega
      simpa only [g, hn'] using he

private theorem no_finite_cover (k : ℕ) (hk : 3 ≤ k) (B : Set ℤ) (hB : B.Finite) :
    ¬ covers (powers k) B := by
  classical
  intro hcover
  let F := hB.toFinset
  let t : ℤ := (2 * F.card + F.sup Int.natAbs + 4 : ℕ)
  have ht : (2 * F.card : ℤ) + 4 ≤ t := by
    dsimp [t]
    have hsup : 0 ≤ Int.ofNat (F.sup Int.natAbs) := Int.natCast_nonneg _
    omega
  have ht₁ : 1 ≤ t := by omega
  have htp : 0 < t ^ 5 := by positivity
  have ht5 : t ≤ t ^ 5 := by simpa using pow_le_pow_right₀ ht₁ (show 1 ≤ 5 by decide)
  obtain ⟨D, hDcard, hD⟩ := truncated_differences k hk t ht₁
  let I := Finset.Ico (t ^ 5) (t ^ 6 - t ^ 5)
  let sums := (F.product D).image (fun p => p.1 + p.2)
  have hsubset : I ⊆ sums := by
    intro x hx
    have hxi := Finset.mem_Ico.mp hx
    obtain ⟨b, hb, hd⟩ := hcover x
    have hbF : b ∈ F := hB.mem_toFinset.mpr hb
    have hba : ((b.natAbs : ℕ) : ℤ) < t := by
      have hh : b.natAbs ≤ F.sup Int.natAbs := Finset.le_sup hbF
      dsimp [t]
      exact_mod_cast (show b.natAbs < 2 * F.card + F.sup Int.natAbs + 4 by omega)
    have hbounds : -t ^ 5 < b ∧ b < t ^ 5 := by omega
    exact Finset.mem_image.mpr ⟨(b, x - b), Finset.mem_product.mpr
      ⟨hbF, hD _ (by omega) (by omega) hd⟩, by simp⟩
  have hI : (I.card : ℤ) = t ^ 5 * (t - 2) := by
    have hle : t ^ 5 ≤ t ^ 6 - t ^ 5 := by nlinarith
    rw [Int.card_Ico_of_le _ _ hle]
    ring
  have hsum : (sums.card : ℤ) ≤ F.card * (D.card : ℤ) := by
    rw [← Int.natCast_mul, ← Finset.card_product]
    exact_mod_cast Finset.card_image_le
  have hcards : (I.card : ℤ) ≤ sums.card := by exact_mod_cast Finset.card_le_card hsubset
  have hstrict : (2 * F.card : ℤ) * t ^ 5 < t ^ 5 * (t - 2) := by
    simpa only [mul_comm (t ^ 5)] using mul_lt_mul_of_pos_right (by omega :
      (2 * F.card : ℤ) < t - 2) htp
  have hupper := mul_le_mul_of_nonneg_left hDcard (show 0 ≤ (F.card : ℤ) by positivity)
  nlinarith

private theorem higher_power_lower (k : ℕ) (hk : 3 ≤ k) :
    lowerIndex (powers k) = ℵ₀ := by
  have hm (B : Set ℤ) (hB : rightSubfactor (powers k) B) : Cardinal.mk B = ℵ₀ := by
    have hcover := ((subfactor_iff_direct_and_covers (powers_nonempty k) _).1 hB).2
    have hBinf : B.Infinite := fun hfin => no_finite_cover k hk B hfin hcover
    let _ : Infinite B := hBinf.to_subtype
    exact mk_eq_aleph0 B
  obtain ⟨B, hB⟩ := exists_subfactor (powers k)
  exact lower_eq (fun S hS => (hm S hS).ge) ⟨B, hB, hm B hB⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  rcases eq_or_ne k 1 with rfl | h₁
  · simpa using first_power_lower
  rcases eq_or_ne k 2 with rfl | h₂
  · simpa using second_power_lower
  · simpa only [ite_eq_right h₁, ite_eq_right h₂] using higher_power_lower k (by omega)
