import Target

private def complex378F {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V) :
    ℕ → Finset (Finset V)
  | 0 => {{v0}}
  | s + 1 =>
    complex378F v0 lbl s ∪
      (complex378F v0 lbl s).biUnion (fun parent =>
        parent.powerset.image (fun face => insert (lbl (s + 1) parent) face))

private lemma complex378F_eq_rec {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (n : ℕ) :
    complex378F v0 lbl n =
      Nat.rec (motive := fun _ => Finset (Finset V)) {{v0}}
        (fun s prev =>
          prev ∪ prev.biUnion (fun parent =>
            parent.powerset.image (fun face => insert (lbl (s + 1) parent) face))) n := by
  induction n with
  | zero => rfl
  | succ s ih => simp [complex378F, ih]

private def newFaces378F {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (s : ℕ) : Finset (Finset V) :=
  (complex378F v0 lbl s).biUnion (fun parent =>
    parent.powerset.image (fun face => insert (lbl (s + 1) parent) face))

private lemma complex378F_succ {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (s : ℕ) :
    complex378F v0 lbl (s + 1) = complex378F v0 lbl s ∪ newFaces378F v0 lbl s := rfl

private lemma complex378F_mono {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    {s t : ℕ} (h : s ≤ t) :
    complex378F v0 lbl s ⊆ complex378F v0 lbl t := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact Finset.Subset.trans ih Finset.subset_union_left

private lemma vertex_origin_378F {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (s : ℕ) {f : Finset V} (hf : f ∈ complex378F v0 lbl s) {x : V} (hx : x ∈ f) :
    x = v0 ∨ ∃ t ≤ s, ∃ p, 1 ≤ t ∧ x = lbl t p := by
  induction s generalizing f with
  | zero =>
    simp only [complex378F, Finset.mem_singleton] at hf
    subst hf
    simp only [Finset.mem_singleton] at hx
    exact Or.inl hx
  | succ s ih =>
    simp only [complex378F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_powerset] at hf
    rcases hf with hf | ⟨parent, hp, face, hfp, rfl⟩
    · rcases ih hf hx with rfl | ⟨t, ht, p, h1, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨t, Nat.le_succ_of_le ht, p, h1, rfl⟩
    · simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hxf
      · exact Or.inr ⟨s + 1, le_rfl, parent, Nat.succ_pos s, rfl⟩
      · rcases ih hp (hfp hxf) with rfl | ⟨t, ht, p, h1, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨t, Nat.le_succ_of_le ht, p, h1, rfl⟩

private lemma lbl_not_mem_of_le_378F {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0)
    {s t : ℕ} (hst : s < t) (p : Finset V) {f : Finset V}
    (hf : f ∈ complex378F v0 lbl s) :
    lbl t p ∉ f := by
  intro hmem
  rcases vertex_origin_378F v0 lbl s hf hmem with heq | ⟨u, hu, q, _, heq⟩
  · exact h0 t p heq
  · have hpair : (t, p) = (u, q) := hinj heq
    have : t = u := congrArg Prod.fst hpair
    omega

private lemma lbl_succ_not_mem_378F {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0)
    (s : ℕ) (p : Finset V) {f : Finset V} (hf : f ∈ complex378F v0 lbl s) :
    lbl (s + 1) p ∉ f :=
  lbl_not_mem_of_le_378F v0 lbl hinj h0 (Nat.lt_succ_self s) p hf

private lemma disjoint_complex_newFaces_378F {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s : ℕ) :
    Disjoint (complex378F v0 lbl s) (newFaces378F v0 lbl s) := by
  rw [Finset.disjoint_left]
  intro f hf hnew
  simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset] at hnew
  rcases hnew with ⟨parent, _, face, _, rfl⟩
  exact lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hf (Finset.mem_insert_self _ _)

private lemma mem_insert_lbl_parent_eq_378F {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s : ℕ)
    {p1 p2 face : Finset V} (hp2 : p2 ∈ complex378F v0 lbl s) (hfp : face ⊆ p2)
    (hmem : lbl (s + 1) p1 ∈ insert (lbl (s + 1) p2) face) :
    p1 = p2 := by
  simp only [Finset.mem_insert] at hmem
  rcases hmem with heq | hxf
  · exact congrArg Prod.snd (hinj (show Function.uncurry lbl (s + 1, p1) = Function.uncurry lbl (s + 1, p2) from heq))
  · exact False.elim (lbl_succ_not_mem_378F v0 lbl hinj h0 s p1 hp2 (hfp hxf))

private def topFace378F {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V) :
    ℕ → Finset V
  | 0 => {v0}
  | s + 1 => insert (lbl (s + 1) (topFace378F v0 lbl s)) (topFace378F v0 lbl s)

private lemma topFace378F_mem {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (s : ℕ) : topFace378F v0 lbl s ∈ complex378F v0 lbl s := by
  induction s with
  | zero => simp [topFace378F, complex378F]
  | succ s ih =>
    simp only [topFace378F, complex378F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_powerset]
    exact Or.inr ⟨topFace378F v0 lbl s, ih, topFace378F v0 lbl s, Finset.Subset.refl _, rfl⟩

private lemma topFace378F_card {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s : ℕ) :
    (topFace378F v0 lbl s).card = s + 1 := by
  induction s with
  | zero => simp [topFace378F]
  | succ s ih =>
    simp only [topFace378F]
    rw [Finset.card_insert_of_notMem
      (lbl_succ_not_mem_378F v0 lbl hinj h0 s _ (topFace378F_mem v0 lbl s)), ih]

private lemma card_le_succ_378F {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s : ℕ) {f : Finset V} (hf : f ∈ complex378F v0 lbl s) :
    f.card ≤ s + 1 ∧ (f.card = s + 1 → f = topFace378F v0 lbl s) := by
  induction s generalizing f with
  | zero =>
    simp only [complex378F, Finset.mem_singleton] at hf
    subst hf
    exact ⟨by simp, fun _ => rfl⟩
  | succ s ih =>
    simp only [complex378F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_powerset] at hf
    rcases hf with hf | ⟨parent, hp, face, hfp, rfl⟩
    · have hle := (ih hf).1
      exact ⟨Nat.le_succ_of_le hle, fun h => by omega⟩
    · have hnot : lbl (s + 1) parent ∉ face :=
        fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hp (hfp hm)
      rw [Finset.card_insert_of_notMem hnot]
      have hfc : face.card ≤ parent.card := Finset.card_le_card hfp
      have ⟨hpc, hpeq⟩ := ih hp
      refine ⟨by omega, fun heq => ?_⟩
      have hp_top : parent = topFace378F v0 lbl s := hpeq (by omega)
      have hfeq : face = parent := Finset.eq_of_subset_of_card_le hfp (by omega)
      subst hfeq
      subst hp_top
      rfl

private def vec378F (r : ℕ) : ℕ → ℕ := fun k => Nat.choose r k

private def stepT378F (N : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => v 0
  | k + 1 => v (k + 1) + ∑ j ∈ Finset.range (N + 1), v j * Nat.choose j k

private lemma stepT378F_mono (N : ℕ) {u v : ℕ → ℕ} (h : ∀ k, u k ≤ v k) (k : ℕ) :
    stepT378F N u k ≤ stepT378F N v k := by
  cases k with
  | zero => exact h 0
  | succ k =>
    simp only [stepT378F]
    exact Nat.add_le_add (h (k + 1))
      (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (h j))

private lemma stepT378F_strict_one (N : ℕ) {u v : ℕ → ℕ} (h : ∀ k, u k ≤ v k)
    (h1 : u 1 < v 1) :
    stepT378F N u 1 < stepT378F N v 1 := by
  simp only [stepT378F]
  exact Nat.add_lt_add_of_lt_of_le h1
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (h j))

private lemma iter_stepT378F_mono (N m : ℕ) {u v : ℕ → ℕ} (h : ∀ k, u k ≤ v k) (k : ℕ) :
    (stepT378F N)^[m] u k ≤ (stepT378F N)^[m] v k := by
  induction m generalizing k with
  | zero => exact h k
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact stepT378F_mono N ih k

private lemma iter_stepT378F_strict_one (N m : ℕ) {u v : ℕ → ℕ} (h : ∀ k, u k ≤ v k)
    (h1 : u 1 < v 1) :
    (stepT378F N)^[m] u 1 < (stepT378F N)^[m] v 1 := by
  induction m with
  | zero => exact h1
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact stepT378F_strict_one N (iter_stepT378F_mono N m h) ih

private lemma vec378F_mono {r1 r2 : ℕ} (h : r1 ≤ r2) (k : ℕ) :
    vec378F r1 k ≤ vec378F r2 k :=
  Nat.choose_le_choose k h

private lemma stepT378F_vec_zero (N : ℕ) :
    stepT378F N (vec378F 0) = vec378F 1 := by
  funext k
  cases k with
  | zero => simp [stepT378F, vec378F]
  | succ k =>
    simp only [stepT378F, vec378F]
    have hsum : ∑ j ∈ Finset.range (N + 1), Nat.choose 0 j * Nat.choose j k =
        Nat.choose 0 0 * Nat.choose 0 k := by
      rw [Finset.sum_eq_single 0]
      · intro j _ hj
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj), zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.succ_pos N)))
    rw [hsum]
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]

private lemma stepT378F_vec_ge (N r : ℕ) (k : ℕ) (hr : r ≤ N) :
    vec378F (r + 1) k ≤ stepT378F N (vec378F r) k := by
  cases k with
  | zero => simp [stepT378F, vec378F]
  | succ k =>
    simp only [stepT378F, vec378F]
    rw [Nat.choose_succ_succ, Nat.add_comm]
    apply Nat.add_le_add_left
    by_cases hk : k ≤ r
    · have hkmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun j => Nat.choose r j * Nat.choose j k)
        (fun _ _ => Nat.zero_le _) hkmem
      simpa using hle
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _

private lemma stepT378F_vec_strict_one (N r : ℕ) (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    vec378F (r + 1) 1 < stepT378F N (vec378F r) 1 := by
  simp only [stepT378F, vec378F, Nat.choose_one_right, Nat.choose_zero_right, mul_one]
  have h0mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have h1mem : 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum : Nat.choose r 0 + Nat.choose r 1 ≤
      ∑ j ∈ Finset.range (N + 1), Nat.choose r j := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => Nat.choose r j) hsub (fun _ _ _ => Nat.zero_le _)
    simpa [Finset.sum_pair] using this
  simp only [Nat.choose_zero_right, Nat.choose_one_right] at hsum
  have hc1 : r.choose (0 + 1) = r := by simp
  omega

private lemma iter_vec_step_strict (N m r : ℕ) (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    (stepT378F N)^[m] (vec378F (r + 1)) 1 <
      (stepT378F N)^[m + 1] (vec378F r) 1 := by
  rw [Function.iterate_succ_apply]
  exact iter_stepT378F_strict_one N m (fun k => stepT378F_vec_ge N r k hrN)
    (stepT378F_vec_strict_one N r hr1 hrN)

private lemma iter_vec_descent (N a b r : ℕ) (hr1 : 1 ≤ r) (hab : a < b) (hbN : r + b ≤ N) :
    (stepT378F N)^[a] (vec378F (r + (b - a))) 1 <
      (stepT378F N)^[b] (vec378F r) 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction t generalizing a r with
  | zero =>
    have hsub : a + 1 - a = 1 := by omega
    rw [hsub]
    exact iter_vec_step_strict N a r hr1 (by omega)
  | succ t ih =>
    have hstep : (stepT378F N)^[a] (vec378F (r + (a + (t + 1) + 1 - a))) 1 <
        (stepT378F N)^[a + 1] (vec378F (r + (a + (t + 1) + 1 - (a + 1)))) 1 := by
      have h1 : r + (a + (t + 1) + 1 - a) = (r + (a + (t + 1) + 1 - (a + 1))) + 1 := by omega
      rw [h1]
      exact iter_vec_step_strict N a _ (by omega) (by omega)
    have hrest := ih (a + 1) r hr1 (by omega) (by omega)
    have h2 : a + 1 + t + 1 = a + (t + 1) + 1 := by omega
    rw [h2] at hrest
    exact lt_trans hstep hrest

private def excessCount378F {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (s : ℕ) (f : Finset V) (k : ℕ) : ℕ :=
  ((complex378F v0 lbl s).filter (fun p => f ⊆ p ∧ p.card = f.card + k)).card

private lemma card_sub_filter_choose {V : Type} [DecidableEq V] (f p : Finset V)
    (hfp : f ⊆ p) (k : ℕ) :
    (p.powerset.filter (fun face => f ⊆ face ∧ face.card = f.card + k)).card =
      Nat.choose (p.card - f.card) k := by
  have hbij :
      (p.powerset.filter (fun face => f ⊆ face ∧ face.card = f.card + k)).card =
        ((p \ f).powersetCard k).card := by
    apply Finset.card_bij (fun face _ => face \ f)
    · intro face hmem
      simp only [Finset.mem_filter, Finset.mem_powerset] at hmem
      rcases hmem with ⟨hsub, hfsub, hcard⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hsub (Finset.Subset.refl _), ?_⟩
      rw [Finset.card_sdiff_of_subset hfsub, hcard]
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_powerset] at ha hb
      calc a = (a \ f) ∪ f := (Finset.sdiff_union_of_subset ha.2.1).symm
        _ = (b \ f) ∪ f := by rw [hab]
        _ = b := Finset.sdiff_union_of_subset hb.2.1
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t ∪ f, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.union_subset (Finset.Subset.trans ht.1 Finset.sdiff_subset) hfp,
          Finset.subset_union_right, ?_⟩
        have hdisj : Disjoint t f :=
          Finset.disjoint_of_subset_left ht.1 Finset.sdiff_disjoint
        rw [Finset.card_union_of_disjoint hdisj, ht.2, Nat.add_comm]
      · have hdisj : Disjoint t f :=
          Finset.disjoint_of_subset_left ht.1 Finset.sdiff_disjoint
        exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hfp]

private lemma excessCount378F_step {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0)
    (N s : ℕ) (hsN : s + 1 ≤ N) {f : Finset V} (hf : f ∈ complex378F v0 lbl s) (k : ℕ) :
    excessCount378F v0 lbl (s + 1) f k =
      stepT378F N (excessCount378F v0 lbl s f) k := by
  unfold excessCount378F
  rw [complex378F_succ, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (disjoint_complex_newFaces_378F v0 lbl hinj h0 s))]
  cases k with
  | zero =>
    simp only [stepT378F, Nat.add_zero]
    have hempty :
        ((newFaces378F v0 lbl s).filter (fun p => f ⊆ p ∧ p.card = f.card)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp ⟨hfp, hcard⟩
      have heq : p = f := (Finset.eq_of_subset_of_card_le hfp (le_of_eq hcard)).symm
      subst heq
      exact Finset.disjoint_left.mp (disjoint_complex_newFaces_378F v0 lbl hinj h0 s) hf hp
    omega
  | succ k =>
    simp only [stepT378F]
    congr 1
    -- Decompose newFaces filter by parent in complex s
    have hdisj_parents :
        Set.PairwiseDisjoint (↑(complex378F v0 lbl s) : Set (Finset V))
          (fun parent =>
            (parent.powerset.image (fun face => insert (lbl (s + 1) parent) face)).filter
              (fun p => f ⊆ p ∧ p.card = f.card + (k + 1))) := by
      intro p1 hp1 p2 hp2 hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hg1 hg2
      rcases hg1.1 with ⟨f1, _, rfl⟩
      rcases hg2.1 with ⟨f2, hf2p, heq⟩
      have hmem : lbl (s + 1) p1 ∈ insert (lbl (s + 1) p2) f2 := by
        rw [heq]; exact Finset.mem_insert_self _ _
      exact hne (mem_insert_lbl_parent_eq_378F v0 lbl hinj h0 s hp2 hf2p hmem)
    have hfilt_biUnion :
        (newFaces378F v0 lbl s).filter (fun p => f ⊆ p ∧ p.card = f.card + (k + 1)) =
          (complex378F v0 lbl s).biUnion (fun parent =>
            (parent.powerset.image (fun face => insert (lbl (s + 1) parent) face)).filter
              (fun p => f ⊆ p ∧ p.card = f.card + (k + 1))) := by
      ext p
      simp only [newFaces378F, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨a, ha, hp⟩, h1, h2⟩; exact ⟨a, ha, hp, h1, h2⟩
      · rintro ⟨a, ha, hp, h1, h2⟩; exact ⟨⟨a, ha, hp⟩, h1, h2⟩
    rw [hfilt_biUnion, Finset.card_biUnion hdisj_parents]
    -- Compute each parent's contribution
    have hparent_card : ∀ parent ∈ complex378F v0 lbl s,
        ((parent.powerset.image (fun face => insert (lbl (s + 1) parent) face)).filter
          (fun p => f ⊆ p ∧ p.card = f.card + (k + 1))).card =
          if f ⊆ parent then Nat.choose (parent.card - f.card) k else 0 := by
      intro parent hparent
      split_ifs with hfp
      · rw [← card_sub_filter_choose f parent hfp k]
        apply Finset.card_bij (fun p _ => p.erase (lbl (s + 1) parent))
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hp ⊢
          rcases hp with ⟨⟨face, hfacep, rfl⟩, hfs, hcard⟩
          have hnot : lbl (s + 1) parent ∉ face :=
            fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hfacep hm)
          rw [Finset.erase_insert hnot]
          refine ⟨hfacep, ?_, ?_⟩
          · intro x hx
            have hx' := hfs hx
            simp only [Finset.mem_insert] at hx'
            rcases hx' with rfl | hxface
            · exact False.elim (lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hf hx)
            · exact hxface
          · rw [Finset.card_insert_of_notMem hnot] at hcard
            omega
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at ha hb
          rcases ha.1 with ⟨fa, hfa, rfl⟩
          rcases hb.1 with ⟨fb, hfb, rfl⟩
          have hna : lbl (s + 1) parent ∉ fa :=
            fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hfa hm)
          have hnb : lbl (s + 1) parent ∉ fb :=
            fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hfb hm)
          rw [Finset.erase_insert hna, Finset.erase_insert hnb] at hab
          rw [hab]
        · intro face hface
          simp only [Finset.mem_filter, Finset.mem_powerset] at hface
          have hnot : lbl (s + 1) parent ∉ face :=
            fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hface.1 hm)
          refine ⟨insert (lbl (s + 1) parent) face, ?_, Finset.erase_insert hnot⟩
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
          refine ⟨⟨face, hface.1, rfl⟩,
            Finset.Subset.trans hface.2.1 (Finset.subset_insert _ _), ?_⟩
          rw [Finset.card_insert_of_notMem hnot, hface.2.2]
          omega
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp ⟨hfs, _⟩
        simp only [Finset.mem_image, Finset.mem_powerset] at hp
        rcases hp with ⟨face, hfacep, rfl⟩
        apply hfp
        intro x hx
        have hx' := hfs hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hxface
        · exact False.elim (lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hf hx)
        · exact hfacep hxface
    rw [Finset.sum_congr rfl hparent_card, ← Finset.sum_filter]
    -- Partition parents containing f by j = parent.card - f.card
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := (complex378F v0 lbl s).filter (fun p => f ⊆ p))
      (t := Finset.range (N + 1))
      (g := fun p => p.card - f.card)
      (f := fun p => Nat.choose (p.card - f.card) k)
      (by
        intro p hp
        simp only [Finset.mem_filter] at hp
        have hpc := (card_le_succ_378F v0 lbl hinj h0 s hp.1).1
        exact Finset.mem_range.mpr (by omega))
    rw [← hfiber]
    apply Finset.sum_congr rfl
    intro j _
    have hconst :
        ∑ x ∈ ((complex378F v0 lbl s).filter (fun p => f ⊆ p)).filter
            (fun p => p.card - f.card = j), Nat.choose (x.card - f.card) k =
          (((complex378F v0 lbl s).filter (fun p => f ⊆ p)).filter
            (fun p => p.card - f.card = j)).card * Nat.choose j k := by
      rw [Finset.sum_congr rfl (fun x hx => by
        simp only [Finset.mem_filter] at hx
        rw [hx.2])]
      simp
    rw [hconst]
    congr 1
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, hfp⟩, hsub⟩
      have hle : f.card ≤ p.card := Finset.card_le_card hfp
      exact ⟨hp, hfp, by omega⟩
    · rintro ⟨hp, hfp, hcard⟩
      exact ⟨⟨hp, hfp⟩, by omega⟩

private lemma excessCount378F_iter {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0)
    (N b n : ℕ) (hbn : b ≤ n) (hnN : n ≤ N) {f : Finset V}
    (hf : f ∈ complex378F v0 lbl b) :
    excessCount378F v0 lbl n f =
      (stepT378F N)^[n - b] (excessCount378F v0 lbl b f) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hbn
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : b + (m + 1) - b = (b + m - b) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply']
    funext k
    have hfm : f ∈ complex378F v0 lbl (b + m) :=
      complex378F_mono v0 lbl (Nat.le_add_right b m) hf
    rw [← Nat.add_assoc, excessCount378F_step v0 lbl hinj h0 N (b + m) (by omega) hfm k,
      ih (by omega) (by omega)]

private lemma excessCount378F_birth_zero {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V) :
    excessCount378F v0 lbl 0 {v0} = vec378F 0 := by
  funext k
  unfold excessCount378F vec378F
  cases k with
  | zero => simp [complex378F, Finset.filter_singleton]
  | succ k => simp [complex378F]

private lemma excessCount378F_birth_succ {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0)
    (s : ℕ) {parent face : Finset V}
    (hp : parent ∈ complex378F v0 lbl s) (hfp : face ⊆ parent) :
    excessCount378F v0 lbl (s + 1) (insert (lbl (s + 1) parent) face) =
      vec378F (parent.card - face.card) := by
  funext k
  unfold excessCount378F vec378F
  set f := insert (lbl (s + 1) parent) face
  have hnot : lbl (s + 1) parent ∉ face :=
    fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hp (hfp hm)
  have hfcard : f.card = face.card + 1 := Finset.card_insert_of_notMem hnot
  rw [← card_sub_filter_choose face parent hfp k]
  apply Finset.card_bij (fun p _ => p.erase (lbl (s + 1) parent))
  · intro p hp_mem
    simp only [Finset.mem_filter] at hp_mem
    rcases hp_mem with ⟨hp_comp, hfsub, hcard⟩
    rw [complex378F_succ, Finset.mem_union] at hp_comp
    rcases hp_comp with hp_old | hp_new
    · exact False.elim (lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hp_old
        (hfsub (Finset.mem_insert_self _ _)))
    · simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset] at hp_new
      rcases hp_new with ⟨p2, hp2, face2, hf2p, rfl⟩
      have hp_eq : parent = p2 :=
        mem_insert_lbl_parent_eq_378F v0 lbl hinj h0 s hp2 hf2p
          (hfsub (Finset.mem_insert_self _ _))
      subst hp_eq
      have hnot2 : lbl (s + 1) parent ∉ face2 :=
        fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hp (hf2p hm)
      rw [Finset.erase_insert hnot2]
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hf2p, ?_, ?_⟩
      · intro x hx
        have hx' := hfsub (Finset.mem_insert_of_mem hx)
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx2
        · exact False.elim (hnot hx)
        · exact hx2
      · rw [Finset.card_insert_of_notMem hnot2, hfcard] at hcard
        omega
  · intro a ha b hb hab
    simp only [Finset.mem_filter] at ha hb
    have hma : lbl (s + 1) parent ∈ a := ha.2.1 (Finset.mem_insert_self _ _)
    have hmb : lbl (s + 1) parent ∈ b := hb.2.1 (Finset.mem_insert_self _ _)
    calc a = insert (lbl (s + 1) parent) (a.erase (lbl (s + 1) parent)) :=
          (Finset.insert_erase hma).symm
      _ = insert (lbl (s + 1) parent) (b.erase (lbl (s + 1) parent)) := by rw [hab]
      _ = b := Finset.insert_erase hmb
  · intro face2 hface2
    simp only [Finset.mem_filter, Finset.mem_powerset] at hface2
    have hnot2 : lbl (s + 1) parent ∉ face2 :=
      fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hp (hface2.1 hm)
    refine ⟨insert (lbl (s + 1) parent) face2, ?_, Finset.erase_insert hnot2⟩
    simp only [Finset.mem_filter]
    refine ⟨?_, ?_, ?_⟩
    · rw [complex378F_succ, Finset.mem_union]
      right
      simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
      exact ⟨parent, hp, face2, hface2.1, rfl⟩
    · exact Finset.insert_subset_insert _ hface2.2.1
    · rw [Finset.card_insert_of_notMem hnot2, hfcard, hface2.2.2]
      omega

private lemma birth_decomp_378F {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V) (n : ℕ) {f : Finset V} (hf : f ∈ complex378F v0 lbl n) :
    f = {v0} ∨
      ∃ s < n, ∃ parent ∈ complex378F v0 lbl s, ∃ face ⊆ parent,
        f = insert (lbl (s + 1) parent) face := by
  induction n with
  | zero =>
    simp only [complex378F, Finset.mem_singleton] at hf
    exact Or.inl hf
  | succ n ih =>
    rw [complex378F_succ, Finset.mem_union] at hf
    rcases hf with hf | hnew
    · rcases ih hf with rfl | ⟨s, hsn, p, hp, face, hfp, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s, Nat.lt_succ_of_lt hsn, p, hp, face, hfp, rfl⟩
    · simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset] at hnew
      rcases hnew with ⟨p, hp, face, hfp, rfl⟩
      exact Or.inr ⟨n, Nat.lt_succ_self n, p, hp, face, hfp, rfl⟩


private lemma stepT378F_vec_one_at_one (N : ℕ) (hN : 1 ≤ N) :
    stepT378F N (vec378F 1) 1 = 3 := by
  simp only [stepT378F, vec378F, Nat.choose_zero_right, mul_one]
  have hsum : ∑ j ∈ Finset.range (N + 1), Nat.choose 1 j =
      Nat.choose 1 0 + Nat.choose 1 1 := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · simp
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hsum]
  simp

private def countCard857D {V : Type} [DecidableEq V] (v0 : V) (lbl : ℕ → Finset V → V)
    (s m : ℕ) : ℕ :=
  ((complex378F v0 lbl s).filter (fun f => f.card = m)).card

private lemma countCard857D_zero_of_gt {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s m : ℕ) (hm : s + 1 < m) :
    countCard857D v0 lbl s m = 0 := by
  unfold countCard857D
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f hf hcard
  have hle := (card_le_succ_378F v0 lbl hinj h0 s hf).1
  omega

private lemma countCard857D_top {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s : ℕ) :
    countCard857D v0 lbl s (s + 1) = 1 := by
  unfold countCard857D
  have heq : (complex378F v0 lbl s).filter (fun f => f.card = s + 1) = {topFace378F v0 lbl s} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hf, hcard⟩
      exact (card_le_succ_378F v0 lbl hinj h0 s hf).2 hcard
    · rintro rfl
      exact ⟨topFace378F_mem v0 lbl s, topFace378F_card v0 lbl hinj h0 s⟩
  rw [heq, Finset.card_singleton]

private lemma countCard857D_succ {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s m : ℕ) :
    countCard857D v0 lbl (s + 1) (m + 1) =
      countCard857D v0 lbl s (m + 1) +
        ∑ p ∈ complex378F v0 lbl s, Nat.choose p.card m := by
  unfold countCard857D
  rw [complex378F_succ, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (disjoint_complex_newFaces_378F v0 lbl hinj h0 s))]
  congr 1
  have hdisj_parents :
      Set.PairwiseDisjoint (↑(complex378F v0 lbl s) : Set (Finset V))
        (fun parent =>
          (parent.powerset.image (fun face => insert (lbl (s + 1) parent) face)).filter
            (fun p => p.card = m + 1)) := by
    intro p1 hp1 p2 hp2 hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hg1 hg2
    rcases hg1.1 with ⟨f1, _, rfl⟩
    rcases hg2.1 with ⟨f2, hf2p, heq⟩
    have hmem : lbl (s + 1) p1 ∈ insert (lbl (s + 1) p2) f2 := by
      rw [heq]; exact Finset.mem_insert_self _ _
    exact hne (mem_insert_lbl_parent_eq_378F v0 lbl hinj h0 s hp2 hf2p hmem)
  have hfilt :
      (newFaces378F v0 lbl s).filter (fun p => p.card = m + 1) =
        (complex378F v0 lbl s).biUnion (fun parent =>
          (parent.powerset.image (fun face => insert (lbl (s + 1) parent) face)).filter
            (fun p => p.card = m + 1)) := by
    ext p
    simp only [newFaces378F, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨a, ha, hp⟩, h1⟩; exact ⟨a, ha, hp, h1⟩
    · rintro ⟨a, ha, hp, h1⟩; exact ⟨⟨a, ha, hp⟩, h1⟩
  rw [hfilt, Finset.card_biUnion hdisj_parents]
  apply Finset.sum_congr rfl
  intro parent hparent
  rw [← Finset.card_powersetCard m parent]
  apply Finset.card_bij (fun p _ => p.erase (lbl (s + 1) parent))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hp
    rcases hp with ⟨⟨face, hfp, rfl⟩, hcard⟩
    have hnot : lbl (s + 1) parent ∉ face :=
      fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hfp hm)
    rw [Finset.erase_insert hnot, Finset.mem_powersetCard]
    rw [Finset.card_insert_of_notMem hnot] at hcard
    exact ⟨hfp, by omega⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at ha hb
    rcases ha.1 with ⟨fa, hfa, rfl⟩
    rcases hb.1 with ⟨fb, hfb, rfl⟩
    have hna : lbl (s + 1) parent ∉ fa :=
      fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hfa hm)
    have hnb : lbl (s + 1) parent ∉ fb :=
      fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hfb hm)
    rw [Finset.erase_insert hna, Finset.erase_insert hnb] at hab
    rw [hab]
  · intro face hface
    rw [Finset.mem_powersetCard] at hface
    have hnot : lbl (s + 1) parent ∉ face :=
      fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hface.1 hm)
    refine ⟨insert (lbl (s + 1) parent) face, ?_, Finset.erase_insert hnot⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
    exact ⟨⟨face, hface.1, rfl⟩, by rw [Finset.card_insert_of_notMem hnot, hface.2]⟩

private lemma sum_choose_by_card_857D {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s m : ℕ) :
    ∑ p ∈ complex378F v0 lbl s, Nat.choose p.card m =
      ∑ j ∈ Finset.range (s + 2), countCard857D v0 lbl s j * Nat.choose j m := by
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := complex378F v0 lbl s)
    (t := Finset.range (s + 2))
    (g := fun p : Finset V => p.card)
    (f := fun p : Finset V => Nat.choose p.card m)
    (by
      intro p hp
      exact Finset.mem_range.mpr (by have := (card_le_succ_378F v0 lbl hinj h0 s hp).1; omega))
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_congr rfl (fun p hp => by simp only [Finset.mem_filter] at hp; rw [hp.2])]
  simp [countCard857D]

private lemma countCard857D_codim1 {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s : ℕ) (hs : 1 ≤ s) :
    2 * countCard857D v0 lbl s s = s * (s + 3) := by
  induction s, hs using Nat.le_induction with
  | base =>
    rw [countCard857D_succ v0 lbl hinj h0 0 0, sum_choose_by_card_857D v0 lbl hinj h0 0 0]
    have h01 : countCard857D v0 lbl 0 1 = 1 := countCard857D_top v0 lbl hinj h0 0
    have h00 : countCard857D v0 lbl 0 0 = 0 := by
      unfold countCard857D
      simp [complex378F]
    simp [Finset.sum_range_succ, h01, h00]
  | succ s hs ih =>
    rw [countCard857D_succ v0 lbl hinj h0 s s, sum_choose_by_card_857D v0 lbl hinj h0 s s]
    have htop := countCard857D_top v0 lbl hinj h0 s
    have hsum : ∑ j ∈ Finset.range (s + 2), countCard857D v0 lbl s j * Nat.choose j s =
        countCard857D v0 lbl s s * Nat.choose s s +
          countCard857D v0 lbl s (s + 1) * Nat.choose (s + 1) s := by
      have hsub : ({s, s + 1} : Finset ℕ) ⊆ Finset.range (s + 2) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega)]
      · intro x hx hnot
        simp only [Finset.mem_range] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    rw [hsum, htop, Nat.choose_self, Nat.choose_succ_self_right]
    nlinarith

private lemma countCard857D_codim2 {V : Type} [DecidableEq V] (v0 : V)
    (lbl : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry lbl))
    (h0 : ∀ s p, lbl s p ≠ v0) (s : ℕ) (hs : 2 ≤ s) :
    24 * countCard857D v0 lbl s (s - 1) = (s - 1) * s * (s + 1) * (3 * s + 14) := by
  induction s, hs using Nat.le_induction with
  | base =>
    -- s = 2, target is 24 * countCard 2 1 = 1 * 2 * 3 * 20 = 120
    change 24 * countCard857D v0 lbl 2 1 = 120
    rw [countCard857D_succ v0 lbl hinj h0 1 0, sum_choose_by_card_857D v0 lbl hinj h0 1 0]
    have h11 : countCard857D v0 lbl 1 1 = 2 := by
      have := countCard857D_codim1 v0 lbl hinj h0 1 le_rfl; omega
    have h12 : countCard857D v0 lbl 1 2 = 1 := countCard857D_top v0 lbl hinj h0 1
    have h10 : countCard857D v0 lbl 1 0 = 0 := by
      unfold countCard857D
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f hf hcard
      have hne : f.Nonempty := by
        simp only [complex378F, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_powerset] at hf
        rcases hf with rfl | ⟨_, _, _, _, rfl⟩
        · exact Finset.singleton_nonempty v0
        · exact Finset.insert_nonempty _ _
      exact hne.ne_empty (Finset.card_eq_zero.mp hcard)
    simp [Finset.sum_range_succ, h10, h11, h12]
  | succ s hs ih =>
    have hsub1 : s + 1 - 1 = s := by omega
    rw [hsub1]
    have hss : s = (s - 1) + 1 := by omega
    have hsucc := countCard857D_succ v0 lbl hinj h0 s (s - 1)
    rw [← hss] at hsucc
    rw [hsucc, sum_choose_by_card_857D v0 lbl hinj h0 s (s - 1)]
    have htop := countCard857D_top v0 lbl hinj h0 s
    have hB := countCard857D_codim1 v0 lbl hinj h0 s (by omega)
    have hsum : ∑ j ∈ Finset.range (s + 2), countCard857D v0 lbl s j * Nat.choose j (s - 1) =
        countCard857D v0 lbl s (s - 1) * Nat.choose (s - 1) (s - 1) +
          countCard857D v0 lbl s s * Nat.choose s (s - 1) +
          countCard857D v0 lbl s (s + 1) * Nat.choose (s + 1) (s - 1) := by
      have hsub : ({s - 1, s, s + 1} : Finset ℕ) ⊆ Finset.range (s + 2) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega), Nat.add_assoc]
      · intro x hx hnot
        simp only [Finset.mem_range] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    rw [hsum, htop, Nat.choose_self]
    have hch1 : Nat.choose s (s - 1) = s := by
      calc Nat.choose s (s - 1) = Nat.choose ((s - 1) + 1) (s - 1) := by rw [← hss]
        _ = (s - 1) + 1 := Nat.choose_succ_self_right (s - 1)
        _ = s := hss.symm
    have hch2 : 2 * Nat.choose (s + 1) (s - 1) = s * (s + 1) := by
      have hsym : Nat.choose (s + 1) (s - 1) = Nat.choose (s + 1) 2 := by
        rw [← Nat.choose_symm (by omega : s - 1 ≤ s + 1)]
        congr 1; omega
      rw [hsym, Nat.choose_two_right]
      have hdvd : 2 ∣ (s + 1) * s := by
        rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      have hsub2 : s + 1 - 1 = s := by omega
      rw [hsub2, Nat.mul_div_cancel' hdvd, Nat.mul_comm]
    rw [hch1]
    set B := countCard857D v0 lbl s s
    set C := countCard857D v0 lbl s (s - 1)
    set ch2 := Nat.choose (s + 1) (s - 1)
    have hstep : 24 * (B + (C * 1 + B * s + 1 * ch2)) =
        24 * C + 12 * (2 * B) * (s + 1) + 12 * (2 * ch2) := by ring
    rw [hstep, ih, hB, hch2]
    have hs1 : 1 ≤ s := by omega
    zify [hs1]
    ring

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ v0 lbl hinj h0 n hn
  dsimp only
  rw [← complex378F_eq_rec v0 lbl n]
  set N := n + 1
  set complex := complex378F v0 lbl n
  set degree : Finset V → ℕ := fun τ =>
    (complex.filter (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card + 1)).card
  set multiplicity : ℕ → ℕ := fun k =>
    (complex.filter (fun τ => τ.card = n - 1 ∧ degree τ = k)).card
  have hdeg_eq : ∀ f : Finset V, degree f = excessCount378F v0 lbl n f 1 := fun _ => rfl
  -- Define the 6 disjoint birth sets of (n-1)-faces in complex n
  set top_n2 := topFace378F v0 lbl (n - 2)
  set top_n1 := topFace378F v0 lbl (n - 1)
  have htop_n2_mem : top_n2 ∈ complex378F v0 lbl (n - 2) := topFace378F_mem v0 lbl (n - 2)
  have htop_n2_card : top_n2.card = n - 1 := by
    change (topFace378F v0 lbl (n - 2)).card = n - 1
    rw [topFace378F_card v0 lbl hinj h0 (n - 2)]; omega
  have htop_n1_mem : top_n1 ∈ complex378F v0 lbl (n - 1) := topFace378F_mem v0 lbl (n - 1)
  have htop_n1_card : top_n1.card = n := by
    change (topFace378F v0 lbl (n - 1)).card = n
    rw [topFace378F_card v0 lbl hinj h0 (n - 1)]; omega
  set S3a : Finset (Finset V) := {top_n2}
  set S3b : Finset (Finset V) :=
    (top_n2.powersetCard (n - 2)).image (fun face => insert (lbl (n - 1) top_n2) face)
  set S2 : Finset (Finset V) :=
    (top_n1.powersetCard (n - 2)).image (fun face => insert (lbl n top_n1) face)
  set S1a : Finset (Finset V) :=
    ((complex378F v0 lbl (n - 2)).filter (fun p => p.card = n - 2)).image
      (fun p => insert (lbl (n - 1) p) p)
  set S1b : Finset (Finset V) :=
    ((complex378F v0 lbl (n - 1)).filter (fun p => p.card = n - 1)).biUnion
      (fun p => (p.powersetCard (n - 2)).image (fun face => insert (lbl n p) face))
  set S0 : Finset (Finset V) :=
    ((complex378F v0 lbl (n - 1)).filter (fun p => p.card = n - 2)).image
      (fun p => insert (lbl n p) p)
  -- Helper: step evaluations
  have hF20 : (stepT378F N)^[2] (vec378F 0) 1 = 3 := by
    rw [Function.iterate_succ_apply, stepT378F_vec_zero, Function.iterate_one]
    exact stepT378F_vec_one_at_one N (by omega)
  have hF11 : (stepT378F N)^[1] (vec378F 1) 1 = 3 := by
    rw [Function.iterate_one]
    exact stepT378F_vec_one_at_one N (by omega)
  have hF02 : (stepT378F N)^[0] (vec378F 2) 1 = 2 := by simp [vec378F]
  have hF10 : (stepT378F N)^[1] (vec378F 0) 1 = 1 := by
    rw [Function.iterate_one, stepT378F_vec_zero]; simp [vec378F]
  have hF01 : (stepT378F N)^[0] (vec378F 1) 1 = 1 := by simp [vec378F]
  have hF00 : (stepT378F N)^[0] (vec378F 0) 1 = 0 := by simp [vec378F]
  -- Complete classification of every (n-1)-face in complex n
  have hclass : ∀ f ∈ complex, f.card = n - 1 →
      (degree f = 3 ∧ f ∈ S3a ∪ S3b) ∨
      (degree f = 2 ∧ f ∈ S2) ∨
      (degree f = 1 ∧ f ∈ S1a ∪ S1b) ∨
      (degree f = 0 ∧ f ∈ S0) := by
    intro f hf hfc
    rcases birth_decomp_378F v0 lbl n hf with rfl | ⟨s, hsn, parent, hparent, face, hfp, rfl⟩
    · simp at hfc; omega
    · have hnot : lbl (s + 1) parent ∉ face :=
        fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 s parent hparent (hfp hm)
      have hface_card : face.card = n - 2 := by
        rw [Finset.card_insert_of_notMem hnot] at hfc; omega
      have hpc_le : parent.card ≤ s + 1 := (card_le_succ_378F v0 lbl hinj h0 s hparent).1
      have hfc_le : face.card ≤ parent.card := Finset.card_le_card hfp
      set r := parent.card - face.card
      have hmem_s1 : insert (lbl (s + 1) parent) face ∈ complex378F v0 lbl (s + 1) := by
        rw [complex378F_succ, Finset.mem_union]
        right
        simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
        exact ⟨parent, hparent, face, hfp, rfl⟩
      have hdeg_val : degree (insert (lbl (s + 1) parent) face) =
          (stepT378F N)^[n - (s + 1)] (vec378F r) 1 := by
        rw [hdeg_eq, excessCount378F_iter v0 lbl hinj h0 N (s + 1) n (by omega) (by omega) hmem_s1,
          excessCount378F_birth_succ v0 lbl hinj h0 s hparent hfp]
      rw [hdeg_val]
      have hs_cases : s + 1 = n - 2 ∨ s + 1 = n - 1 ∨ s + 1 = n := by omega
      rcases hs_cases with hb | hb | hb
      · -- s + 1 = n - 2 => r = 0, parent = topFace (n - 3), f = top_n2
        have hr0 : r = 0 := by omega
        have hsub : n - (s + 1) = 2 := by omega
        left
        refine ⟨by rw [hsub, hr0, hF20], Finset.mem_union_left _ ?_⟩
        have hs_eq : s = n - 3 := by omega
        have hp_top : parent = topFace378F v0 lbl s :=
          (card_le_succ_378F v0 lbl hinj h0 s hparent).2 (by omega)
        have hfeq : face = parent := Finset.eq_of_subset_of_card_le hfp (by omega)
        have htop_eq : insert (lbl (s + 1) parent) face = top_n2 := by
          subst hfeq; subst hp_top
          have hn2 : n - 2 = s + 1 := by omega
          simp only [top_n2, hn2, topFace378F]
        simp [S3a, htop_eq]
      · -- s + 1 = n - 1 => r in {0, 1}
        have hsub : n - (s + 1) = 1 := by omega
        have hs_eq : s = n - 2 := by omega
        subst hs_eq
        have hsn1 : n - 2 + 1 = n - 1 := by omega
        by_cases hr1 : r = 1
        · left
          refine ⟨by rw [hsub, hr1, hF11], Finset.mem_union_right _ ?_⟩
          have hp_top : parent = top_n2 :=
            (card_le_succ_378F v0 lbl hinj h0 (n - 2) hparent).2 (by omega)
          subst hp_top
          simp only [S3b, Finset.mem_image, Finset.mem_powersetCard, hsn1]
          exact ⟨face, ⟨hfp, hface_card⟩, rfl⟩
        · have hr0 : r = 0 := by omega
          right; right; left
          refine ⟨by rw [hsub, hr0, hF10], Finset.mem_union_left _ ?_⟩
          have hfeq : face = parent := Finset.eq_of_subset_of_card_le hfp (by omega)
          subst hfeq
          simp only [S1a, Finset.mem_image, Finset.mem_filter, hsn1]
          exact ⟨face, ⟨hparent, hface_card⟩, rfl⟩
      · -- s + 1 = n => r in {0, 1, 2}
        have hsub : n - (s + 1) = 0 := by omega
        have hs_eq : s = n - 1 := by omega
        subst hs_eq
        have hsn0 : n - 1 + 1 = n := by omega
        by_cases hr2 : r = 2
        · right; left
          refine ⟨by rw [hsub, hr2, hF02], ?_⟩
          have hp_top : parent = top_n1 :=
            (card_le_succ_378F v0 lbl hinj h0 (n - 1) hparent).2 (by omega)
          subst hp_top
          simp only [S2, Finset.mem_image, Finset.mem_powersetCard, hsn0]
          exact ⟨face, ⟨hfp, hface_card⟩, rfl⟩
        · by_cases hr1 : r = 1
          · right; right; left
            refine ⟨by rw [hsub, hr1, hF01], Finset.mem_union_right _ ?_⟩
            simp only [S1b, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
              Finset.mem_powersetCard, hsn0]
            exact ⟨parent, ⟨hparent, by omega⟩, face, ⟨hfp, hface_card⟩, rfl⟩
          · have hr0 : r = 0 := by omega
            right; right; right
            refine ⟨by rw [hsub, hr0, hF00], ?_⟩
            have hfeq : face = parent := Finset.eq_of_subset_of_card_le hfp (by omega)
            subst hfeq
            simp only [S0, Finset.mem_image, Finset.mem_filter, hsn0]
            exact ⟨face, ⟨hparent, hface_card⟩, rfl⟩
  -- Reverse inclusions & degree values for each of the 6 sets
  have hS3a_ok : ∀ f ∈ S3a, f ∈ complex ∧ f.card = n - 1 ∧ degree f = 3 := by
    intro f hf
    simp only [S3a, Finset.mem_singleton] at hf; subst hf
    refine ⟨complex378F_mono v0 lbl (by omega) htop_n2_mem, htop_n2_card, ?_⟩
    rw [hdeg_eq, excessCount378F_iter v0 lbl hinj h0 N (n - 2) n (by omega) (by omega) htop_n2_mem]
    have hn2 : n - 2 = (n - 3) + 1 := by omega
    have hsub : n - (n - 2) = 2 := by omega
    rw [hsub]
    have hbirth : excessCount378F v0 lbl (n - 2) top_n2 = vec378F 0 := by
      simp only [top_n2]
      rw [hn2]
      simp only [topFace378F]
      rw [excessCount378F_birth_succ v0 lbl hinj h0 (n - 3) (topFace378F_mem v0 lbl (n - 3))
        (Finset.Subset.refl _), Nat.sub_self]
    rw [hbirth, hF20]
  have hS3b_ok : ∀ f ∈ S3b, f ∈ complex ∧ f.card = n - 1 ∧ degree f = 3 := by
    intro f hf
    simp only [S3b, Finset.mem_image, Finset.mem_powersetCard] at hf
    rcases hf with ⟨face, ⟨hfp, hfc⟩, rfl⟩
    have hsn1 : n - 1 = (n - 2) + 1 := by omega
    have hnot : lbl (n - 1) top_n2 ∉ face := by
      rw [hsn1]
      exact fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 2) top_n2 htop_n2_mem (hfp hm)
    have hmem1 : insert (lbl (n - 1) top_n2) face ∈ complex378F v0 lbl (n - 1) := by
      rw [hsn1, complex378F_succ, Finset.mem_union]
      right
      simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
      exact ⟨top_n2, htop_n2_mem, face, hfp, rfl⟩
    refine ⟨complex378F_mono v0 lbl (by omega) hmem1,
      by rw [Finset.card_insert_of_notMem hnot, hfc]; omega, ?_⟩
    rw [hdeg_eq, excessCount378F_iter v0 lbl hinj h0 N (n - 1) n (by omega) (by omega) hmem1]
    have hsub : n - (n - 1) = 1 := by omega
    rw [hsub, hsn1, excessCount378F_birth_succ v0 lbl hinj h0 (n - 2) htop_n2_mem hfp]
    have hr : top_n2.card - face.card = 1 := by omega
    rw [hr, hF11]
  have hS2_ok : ∀ f ∈ S2, f ∈ complex ∧ f.card = n - 1 ∧ degree f = 2 := by
    intro f hf
    simp only [S2, Finset.mem_image, Finset.mem_powersetCard] at hf
    rcases hf with ⟨face, ⟨hfp, hfc⟩, rfl⟩
    have hsn0 : n = (n - 1) + 1 := by omega
    have hnot : lbl n top_n1 ∉ face := by
      rw [hsn0]
      exact fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 1) top_n1 htop_n1_mem (hfp hm)
    have hmem0 : insert (lbl n top_n1) face ∈ complex := by
      change insert (lbl n top_n1) face ∈ complex378F v0 lbl n
      rw [hsn0, complex378F_succ, Finset.mem_union]
      right
      simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
      exact ⟨top_n1, htop_n1_mem, face, hfp, rfl⟩
    refine ⟨hmem0, by rw [Finset.card_insert_of_notMem hnot, hfc]; omega, ?_⟩
    rw [hdeg_eq]
    change excessCount378F v0 lbl n (insert (lbl n top_n1) face) 1 = 2
    rw [hsn0, excessCount378F_birth_succ v0 lbl hinj h0 (n - 1) htop_n1_mem hfp]
    have hr : top_n1.card - face.card = 2 := by omega
    rw [hr]; simp [vec378F]
  have hS1a_ok : ∀ f ∈ S1a, f ∈ complex ∧ f.card = n - 1 ∧ degree f = 1 := by
    intro f hf
    simp only [S1a, Finset.mem_image, Finset.mem_filter] at hf
    rcases hf with ⟨p, ⟨hp, hpc⟩, rfl⟩
    have hsn1 : n - 1 = (n - 2) + 1 := by omega
    have hnot : lbl (n - 1) p ∉ p := by
      rw [hsn1]; exact lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 2) p hp
    have hmem1 : insert (lbl (n - 1) p) p ∈ complex378F v0 lbl (n - 1) := by
      rw [hsn1, complex378F_succ, Finset.mem_union]
      right
      simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
      exact ⟨p, hp, p, Finset.Subset.refl _, rfl⟩
    refine ⟨complex378F_mono v0 lbl (by omega) hmem1,
      by rw [Finset.card_insert_of_notMem hnot, hpc]; omega, ?_⟩
    rw [hdeg_eq, excessCount378F_iter v0 lbl hinj h0 N (n - 1) n (by omega) (by omega) hmem1]
    have hsub : n - (n - 1) = 1 := by omega
    rw [hsub, hsn1, excessCount378F_birth_succ v0 lbl hinj h0 (n - 2) hp (Finset.Subset.refl _),
      Nat.sub_self, hF10]
  have hS1b_ok : ∀ f ∈ S1b, f ∈ complex ∧ f.card = n - 1 ∧ degree f = 1 := by
    intro f hf
    simp only [S1b, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
      Finset.mem_powersetCard] at hf
    rcases hf with ⟨p, ⟨hp, hpc⟩, face, ⟨hfp, hfc⟩, rfl⟩
    have hsn0 : n = (n - 1) + 1 := by omega
    have hnot : lbl n p ∉ face := by
      rw [hsn0]; exact fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 1) p hp (hfp hm)
    have hmem0 : insert (lbl n p) face ∈ complex := by
      change insert (lbl n p) face ∈ complex378F v0 lbl n
      rw [hsn0, complex378F_succ, Finset.mem_union]
      right
      simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
      exact ⟨p, hp, face, hfp, rfl⟩
    refine ⟨hmem0, by rw [Finset.card_insert_of_notMem hnot, hfc]; omega, ?_⟩
    rw [hdeg_eq]
    change excessCount378F v0 lbl n (insert (lbl n p) face) 1 = 1
    rw [hsn0, excessCount378F_birth_succ v0 lbl hinj h0 (n - 1) hp hfp]
    have hr : p.card - face.card = 1 := by omega
    rw [hr]; simp [vec378F]
  have hS0_ok : ∀ f ∈ S0, f ∈ complex ∧ f.card = n - 1 ∧ degree f = 0 := by
    intro f hf
    simp only [S0, Finset.mem_image, Finset.mem_filter] at hf
    rcases hf with ⟨p, ⟨hp, hpc⟩, rfl⟩
    have hsn0 : n = (n - 1) + 1 := by omega
    have hnot : lbl n p ∉ p := by
      rw [hsn0]; exact lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 1) p hp
    have hmem0 : insert (lbl n p) p ∈ complex := by
      change insert (lbl n p) p ∈ complex378F v0 lbl n
      rw [hsn0, complex378F_succ, Finset.mem_union]
      right
      simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
      exact ⟨p, hp, p, Finset.Subset.refl _, rfl⟩
    refine ⟨hmem0, by rw [Finset.card_insert_of_notMem hnot, hpc]; omega, ?_⟩
    rw [hdeg_eq]
    change excessCount378F v0 lbl n (insert (lbl n p) p) 1 = 0
    rw [hsn0, excessCount378F_birth_succ v0 lbl hinj h0 (n - 1) hp (Finset.Subset.refl _),
      Nat.sub_self]
    simp [vec378F]
  -- Filter equalities
  have hfilt0 : complex.filter (fun τ => τ.card = n - 1 ∧ degree τ = 0) = S0 := by
    ext f; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf, hfc, hdeg⟩
      rcases hclass f hf hfc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hm⟩
      · omega
      · omega
      · omega
      · exact hm
    · intro hf; rcases hS0_ok f hf with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  have hfilt1 : complex.filter (fun τ => τ.card = n - 1 ∧ degree τ = 1) = S1a ∪ S1b := by
    ext f; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf, hfc, hdeg⟩
      rcases hclass f hf hfc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hm⟩ | ⟨h, _⟩
      · omega
      · omega
      · exact hm
      · omega
    · intro hf
      rcases Finset.mem_union.mp hf with h | h
      · rcases hS1a_ok f h with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
      · rcases hS1b_ok f h with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  have hfilt2 : complex.filter (fun τ => τ.card = n - 1 ∧ degree τ = 2) = S2 := by
    ext f; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf, hfc, hdeg⟩
      rcases hclass f hf hfc with ⟨h, _⟩ | ⟨_, hm⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · exact hm
      · omega
      · omega
    · intro hf; rcases hS2_ok f hf with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  have hfilt3 : complex.filter (fun τ => τ.card = n - 1 ∧ degree τ = 3) = S3a ∪ S3b := by
    ext f; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf, hfc, hdeg⟩
      rcases hclass f hf hfc with ⟨_, hm⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hm
      · omega
      · omega
      · omega
    · intro hf
      rcases Finset.mem_union.mp hf with h | h
      · rcases hS3a_ok f h with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
      · rcases hS3b_ok f h with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  -- Compute cardinalities
  have hcard_S0 : S0.card = countCard857D v0 lbl (n - 1) (n - 2) := by
    unfold countCard857D
    rw [Finset.card_image_of_injOn]
    intro p1 hp1 p2 hp2 hab
    simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
    have hsn0 : n = (n - 1) + 1 := by omega
    dsimp only at hab
    have hmem : lbl n p1 ∈ insert (lbl n p2) p2 := by rw [← hab]; exact Finset.mem_insert_self _ _
    rw [hsn0] at hmem
    exact mem_insert_lbl_parent_eq_378F v0 lbl hinj h0 (n - 1) hp2.1 (Finset.Subset.refl _) hmem
  have hcard_S1a : S1a.card = countCard857D v0 lbl (n - 2) (n - 2) := by
    unfold countCard857D
    rw [Finset.card_image_of_injOn]
    intro p1 hp1 p2 hp2 hab
    simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
    have hsn1 : n - 1 = (n - 2) + 1 := by omega
    dsimp only at hab
    have hmem : lbl (n - 1) p1 ∈ insert (lbl (n - 1) p2) p2 := by
      rw [← hab]; exact Finset.mem_insert_self _ _
    rw [hsn1] at hmem
    exact mem_insert_lbl_parent_eq_378F v0 lbl hinj h0 (n - 2) hp2.1 (Finset.Subset.refl _) hmem
  have hcard_S1b : S1b.card = countCard857D v0 lbl (n - 1) (n - 1) * (n - 1) := by
    unfold countCard857D
    have hdisj : Set.PairwiseDisjoint
        (↑((complex378F v0 lbl (n - 1)).filter (fun p => p.card = n - 1)) : Set (Finset V))
        (fun p => (p.powersetCard (n - 2)).image (fun face => insert (lbl n p) face)) := by
      intro p1 hp1 p2 hp2 hne
      simp only [Function.onFun, Finset.mem_coe, Finset.mem_filter] at hp1 hp2 ⊢
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      simp only [Finset.mem_image, Finset.mem_powersetCard] at hg1 hg2
      rcases hg1 with ⟨f1, _, rfl⟩
      rcases hg2 with ⟨f2, ⟨hf2p, _⟩, heq⟩
      have hsn0 : n = (n - 1) + 1 := by omega
      have hmem : lbl n p1 ∈ insert (lbl n p2) f2 := by
        rw [heq]; exact Finset.mem_insert_self _ _
      rw [hsn0] at hmem
      exact hne (mem_insert_lbl_parent_eq_378F v0 lbl hinj h0 (n - 1) hp2.1 hf2p hmem)
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ p ∈ (complex378F v0 lbl (n - 1)).filter (fun p => p.card = n - 1),
        ((p.powersetCard (n - 2)).image (fun face => insert (lbl n p) face)).card = n - 1 := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_powersetCard, hp.2]
        have h1 : n - 1 = (n - 2) + 1 := by omega
        conv_lhs => rw [h1]
        rw [Nat.choose_succ_self_right]
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at ha hb
        have hsn0 : n = (n - 1) + 1 := by omega
        have hna : lbl n p ∉ a := by
          rw [hsn0]; exact fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 1) p hp.1 (ha.1 hm)
        have hnb : lbl n p ∉ b := by
          rw [hsn0]; exact fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 1) p hp.1 (hb.1 hm)
        have := congrArg (fun t => t.erase (lbl n p)) hab
        simpa [Finset.erase_insert hna, Finset.erase_insert hnb] using this
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hdisj_S1 : Disjoint S1a S1b := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    simp only [S1a, Finset.mem_image, Finset.mem_filter] at hf1
    rcases hf1 with ⟨p, ⟨hp, _⟩, rfl⟩
    simp only [S1b, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
      Finset.mem_powersetCard] at hf2
    rcases hf2 with ⟨q, ⟨hq, _⟩, face, ⟨hfp, _⟩, heq⟩
    have hsn1 : n - 1 = (n - 2) + 1 := by omega
    have hsn0 : n = (n - 1) + 1 := by omega
    have hmem_s1 : insert (lbl (n - 1) p) p ∈ complex378F v0 lbl (n - 1) := by
      rw [hsn1, complex378F_succ, Finset.mem_union]
      right
      simp only [newFaces378F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
      exact ⟨p, hp, p, Finset.Subset.refl _, rfl⟩
    have hq_in : lbl n q ∈ insert (lbl (n - 1) p) p := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    rw [hsn0] at hq_in
    exact lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 1) q hmem_s1 hq_in
  have hcard_S2 : 2 * S2.card = (n - 1) * n := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, htop_n1_card]
      have hsym : Nat.choose n (n - 2) = Nat.choose n 2 := by
        rw [← Nat.choose_symm (by omega : n - 2 ≤ n)]
        congr 1; omega
      rw [hsym, Nat.choose_two_right]
      have hdvd : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (2 * k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
      rw [Nat.mul_div_cancel' hdvd, Nat.mul_comm]
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at ha hb
      have hsn0 : n = (n - 1) + 1 := by omega
      have hna : lbl n top_n1 ∉ a := by
        rw [hsn0]; exact fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 1) top_n1 htop_n1_mem (ha.1 hm)
      have hnb : lbl n top_n1 ∉ b := by
        rw [hsn0]; exact fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 1) top_n1 htop_n1_mem (hb.1 hm)
      have := congrArg (fun t => t.erase (lbl n top_n1)) hab
      simpa [Finset.erase_insert hna, Finset.erase_insert hnb] using this
  have hcard_S3b : S3b.card = n - 1 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, htop_n2_card]
      have h1 : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [h1]
      rw [Nat.choose_succ_self_right]
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at ha hb
      have hsn1 : n - 1 = (n - 2) + 1 := by omega
      have hna : lbl (n - 1) top_n2 ∉ a := by
        rw [hsn1]; exact fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 2) top_n2 htop_n2_mem (ha.1 hm)
      have hnb : lbl (n - 1) top_n2 ∉ b := by
        rw [hsn1]; exact fun hm => lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 2) top_n2 htop_n2_mem (hb.1 hm)
      have := congrArg (fun t => t.erase (lbl (n - 1) top_n2)) hab
      simpa [Finset.erase_insert hna, Finset.erase_insert hnb] using this
  have hdisj_S3 : Disjoint S3a S3b := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    simp only [S3a, Finset.mem_singleton] at hf1; subst hf1
    simp only [S3b, Finset.mem_image, Finset.mem_powersetCard] at hf2
    rcases hf2 with ⟨face, _, heq⟩
    have hsn1 : n - 1 = (n - 2) + 1 := by omega
    have hmem : lbl (n - 1) top_n2 ∈ insert (lbl (n - 1) top_n2) face := Finset.mem_insert_self _ _
    rw [heq] at hmem
    rw [hsn1] at hmem
    exact lbl_succ_not_mem_378F v0 lbl hinj h0 (n - 2) top_n2 htop_n2_mem hmem
  -- Assemble the 5 conjuncts
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- multiplicity 0
    change 24 * (complex.filter (fun τ => τ.card = n - 1 ∧ degree τ = 0)).card = _
    rw [hfilt0, hcard_S0]
    have hC := countCard857D_codim2 v0 lbl hinj h0 (n - 1) (by omega)
    have h1 : n - 1 - 1 = n - 2 := by omega
    have h2 : n - 1 + 1 = n := by omega
    have h3 : 3 * (n - 1) + 14 = 3 * n + 11 := by omega
    rw [h1, h2, h3] at hC
    exact hC
  · -- multiplicity 1
    change 2 * (complex.filter (fun τ => τ.card = n - 1 ∧ degree τ = 1)).card = _
    rw [hfilt1, Finset.card_union_of_disjoint hdisj_S1, hcard_S1a, hcard_S1b]
    have hB1 := countCard857D_codim1 v0 lbl hinj h0 (n - 2) (by omega)
    have hB2 := countCard857D_codim1 v0 lbl hinj h0 (n - 1) (by omega)
    have hstep : 2 * (countCard857D v0 lbl (n - 2) (n - 2) +
        countCard857D v0 lbl (n - 1) (n - 1) * (n - 1)) =
        2 * countCard857D v0 lbl (n - 2) (n - 2) +
        (2 * countCard857D v0 lbl (n - 1) (n - 1)) * (n - 1) := by ring
    rw [hstep, hB1, hB2]
    have hnn : 4 ≤ n ^ 2 + n := by nlinarith
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    zify [hn1, hn2, hnn]
    ring
  · -- multiplicity 2
    change 2 * (complex.filter (fun τ => τ.card = n - 1 ∧ degree τ = 2)).card = _
    rw [hfilt2, hcard_S2]
  · -- multiplicity 3
    change (complex.filter (fun τ => τ.card = n - 1 ∧ degree τ = 3)).card = n
    rw [hfilt3, Finset.card_union_of_disjoint hdisj_S3, Finset.card_singleton, hcard_S3b]
    omega
  · -- multiplicity k = 0 for k > 3
    intro k hk
    change (complex.filter (fun τ => τ.card = n - 1 ∧ degree τ = k)).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f hf ⟨hfc, hdeg⟩
    rcases hclass f hf hfc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
