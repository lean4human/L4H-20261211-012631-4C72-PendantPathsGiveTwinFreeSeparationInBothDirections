import Target

open SimpleGraph

variable {V : Type} {H : SimpleGraph V} {t : ℕ}

lemma pp_adj {a b : V} {i j : Fin (t+1)} :
    (pendantPaths H t).Adj (a,i) (b,j) ↔
    (i.val = 0 ∧ j.val = 0 ∧ H.Adj a b) ∨
    (a = b ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by
  rw [pendantPaths, fromRel_adj]
  constructor
  · rintro ⟨_, (⟨hi,hj,h⟩ | ⟨h,he⟩) | (⟨hj,hi,h⟩ | ⟨h,he⟩)⟩
    · exact .inl ⟨hi,hj,h⟩
    · exact .inr ⟨h,.inl he⟩
    · exact .inl ⟨hi,hj,h.symm⟩
    · exact .inr ⟨h.symm,.inr he⟩
  · rintro (⟨hi,hj,h⟩ | ⟨rfl,he | he⟩)
    · exact ⟨fun he => h.ne (congrArg Prod.fst he), .inl (.inl ⟨hi,hj,h⟩)⟩
    · exact ⟨fun h => by cases h; simp at he, .inl (.inr ⟨rfl,he⟩)⟩
    · exact ⟨fun h => by cases h; simp at he, .inr (.inr ⟨rfl,he⟩)⟩

def ppBound {G : SimpleGraph V} (x y : V) (n : ℕ) : Prop :=
  G.Reachable x y ∧ G.dist x y ≤ n

lemma pp_join {G : SimpleGraph V} {x y z : V} {m n : ℕ}
    (h : ppBound (G := G) x y m) (k : ppBound (G := G) y z n) :
    ppBound (G := G) x z (m+n) :=
  ⟨h.1.trans k.1, (h.1.dist_triangle_left z).trans (Nat.add_le_add h.2 k.2)⟩

lemma pp_edge {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    ppBound (G := G) x y 1 := ⟨h.reachable, (dist_eq_one_iff_adj.mpr h).le⟩

lemma pp_up (H : SimpleGraph V) (a : V) (i j : Fin (t+1)) (h : i.val ≤ j.val) :
    ppBound (G := pendantPaths H t) (a,i) (a,j) (j.val - i.val) := by
  induction j using Fin.induction with
  | zero =>
    have : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    subst i
    exact ⟨.rfl, by simp⟩
  | succ j ih =>
    by_cases he : i = j.succ
    · subst i
      exact ⟨.rfl, by simp⟩
    have hs : j.succ.val = j.castSucc.val + 1 := rfl
    have hne : i.val ≠ j.succ.val := fun h => he (Fin.ext h)
    have hj : i.val ≤ j.castSucc.val := by omega
    have e : (pendantPaths H t).Adj (a,j.castSucc) (a,j.succ) :=
      pp_adj.mpr (.inr ⟨rfl,.inl rfl⟩)
    rw [show j.succ.val - i.val = j.castSucc.val - i.val + 1 by omega]
    exact pp_join (ih hj) (pp_edge e)

def ppSmall (H : SimpleGraph V) : Prop :=
  ∀ a b, a ≠ b → ¬ H.Adj a b → ∃ c, H.Adj a c ∧ H.Adj c b

def ppD (H : SimpleGraph V) [DecidableRel H.Adj] (a b : V) : ℕ :=
  if H.Adj a b then 1 else 2

lemma pp_cross [DecidableRel H.Adj] (hh : ppSmall H) {a b : V}
    (h : a ≠ b) (i j : Fin (t+1)) :
    ppBound (G := pendantPaths H t) (a,i) (b,j) (i.val + ppD H a b + j.val) := by
  have edge : ∀ x y, H.Adj x y →
      ppBound (G := pendantPaths H t) (x,0) (y,0) 1 :=
    fun _ _ e => pp_edge (pp_adj.mpr (.inl ⟨rfl,rfl,e⟩))
  have hor : ppBound (G := pendantPaths H t) (a,0) (b,0) (ppD H a b) := by
    unfold ppD
    split
    · exact edge _ _ ‹_›
    · obtain ⟨c,p,q⟩ := hh _ _ h ‹_›
      exact pp_join (edge _ _ p) (edge _ _ q)
  have up := pp_up H a 0 i (Nat.zero_le _)
  have down := pp_up H b 0 j (Nat.zero_le _)
  simp only [Fin.val_zero, Nat.sub_zero] at up down
  exact pp_join (pp_join ⟨up.1.symm, by rw [dist_comm]; exact up.2⟩ hor) down

lemma pp_lower {G : SimpleGraph V} (f : V → ℕ)
    (step : ∀ x y, G.Adj x y → f x ≤ f y + 1)
    {x y : V} (p : G.Walk x y) : f x ≤ f y + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.length_cons, ← Nat.add_assoc]
    exact (step _ _ h).trans (Nat.add_le_add_right ih _)

def ppHeight [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V) (j : Fin (t+1)) (x : V × Fin (t+1)) : ℕ :=
  if x.1 = b then j.val - x.2.val else x.2.val + ppD H x.1 b + j.val

lemma pp_step [DecidableEq V] [DecidableRel H.Adj] (b : V) (j : Fin (t+1))
    (x y : V × Fin (t+1)) (h : (pendantPaths H t).Adj x y) :
    ppHeight H b j x ≤ ppHeight H b j y + 1 := by
  obtain ⟨a,i⟩ := x
  obtain ⟨c,k⟩ := y
  simp only [ppHeight]
  rcases pp_adj.mp h with ⟨hi,hk,ac⟩ | ⟨rfl,his⟩
  · by_cases hc : c = b
    · subst c
      simp [ac.ne, hi, hk, ppD, ac, Nat.add_comm]
    · simp only [hc, ↓reduceIte]
      unfold ppD
      split_ifs <;> omega
  · split <;> omega

lemma pp_dist [DecidableEq V] [DecidableRel H.Adj] (hh : ppSmall H)
    (a b : V) (i j : Fin (t+1)) (h : i.val ≤ j.val) :
    (pendantPaths H t).dist (a,i) (b,j) =
      if a = b then j.val - i.val else i.val + ppD H a b + j.val := by
  have up : ppBound (G := pendantPaths H t) (a,i) (b,j) (ppHeight H b j (a,i)) := by
    simp only [ppHeight]
    split
    · subst b
      exact pp_up H a i j h
    · exact pp_cross hh ‹_› i j
  obtain ⟨w,hw⟩ := up.1.exists_walk_length_eq_dist
  have low := pp_lower _ (pp_step b j) w
  rw [hw, show ppHeight H b j (b,j) = 0 by simp [ppHeight], zero_add] at low
  exact le_antisymm up.2 low

lemma pp_connected [Nonempty V] [DecidableRel H.Adj] (hh : ppSmall H) (t : ℕ) :
    (pendantPaths H t).Connected := by
  apply Connected.mk
  rintro ⟨a,i⟩ ⟨b,j⟩
  by_cases e : a = b
  · subst b
    exact (pp_up H a 0 i (Nat.zero_le _)).1.symm.trans (pp_up H a 0 j (Nat.zero_le _)).1
  · exact (pp_cross hh e i j).1

lemma pp_order [Fintype V] [Nonempty V] (H : SimpleGraph V) {s t : ℕ} (hne : s ≠ t) :
    ¬ Nonempty (pendantPaths H s ≃g pendantPaths H t) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e.toEquiv
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact hne (Nat.succ.inj (Nat.eq_of_mul_eq_mul_left Fintype.card_pos h))

-- Two landmarks witnessing different relative offsets rule out shifted profiles.
def ppProfiles [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (B : Finset V) : Prop :=
  ∀ a b, a ∉ B → b ∉ B → a ≠ b →
    ∃ c ∈ B, ∃ d ∈ B, ppD H a c + ppD H b d ≠ ppD H b c + ppD H a d

lemma pp_resolve [DecidableEq V] [DecidableRel H.Adj] (hh : ppSmall H)
    (B : Finset V) (hn : B.Nonempty) (hp : ppProfiles H B) (t : ℕ) :
    metricDimension (pendantPaths H t) ≤ B.card := by
  let L := B.image (fun b => (b,Fin.last t))
  refine le_trans (Nat.sInf_le (show L.card ∈ {n : ℕ | ∃ S : Finset (V × Fin (t+1)),
      S.card = n ∧ ∀ u v, u ≠ v → ∃ w ∈ S,
        (pendantPaths H t).dist u w ≠ (pendantPaths H t).dist v w} from ⟨L,rfl,?_⟩))
      Finset.card_image_le
  rintro ⟨a,i⟩ ⟨b,j⟩ ne
  by_contra! he
  have h : ∀ c ∈ B, (if a = c then t - i.val else i.val + ppD H a c + t) =
      (if b = c then t - j.val else j.val + ppD H b c + t) := by
    intro c hc
    have e := he (c, Fin.last t) (Finset.mem_image_of_mem _ hc)
    rwa [pp_dist hh _ _ _ _ (Nat.le_of_lt_succ i.isLt),
      pp_dist hh _ _ _ _ (Nat.le_of_lt_succ j.isLt), Fin.val_last] at e
  by_cases hab : a = b
  · subst b
    obtain ⟨c,hc⟩ := hn
    specialize h c hc
    apply ne
    have : i = j := Fin.ext (by split at h <;> omega)
    rw [this]
  have pos : ∀ u v, 0 < ppD H u v := by
    intros
    unfold ppD
    split <;> decide
  have na : a ∉ B := by
    intro ha
    have heq := h a ha
    simp only [Ne.symm hab, ↓reduceIte] at heq
    have := pos b a
    omega
  have nb : b ∉ B := by
    intro hb
    have heq := h b hb
    simp only [hab, ↓reduceIte] at heq
    have := pos a b
    omega
  obtain ⟨c,hc,d,hd,hcd⟩ := hp a b na nb hab
  have eqc := h c hc
  have eqd := h d hd
  simp only [(ne_of_mem_of_not_mem hc na).symm, (ne_of_mem_of_not_mem hc nb).symm, ↓reduceIte] at eqc
  simp only [(ne_of_mem_of_not_mem hd na).symm, (ne_of_mem_of_not_mem hd nb).symm, ↓reduceIte] at eqd
  omega

def ppClasses (H : SimpleGraph V) (f : V → Fin 3) : Prop :=
  ∀ a b c, f a = f b → a ≠ c → b ≠ c → (H.Adj a c ↔ H.Adj b c)

lemma pp_min [Fintype V] [DecidableEq V] [DecidableRel H.Adj] (hh : ppSmall H)
    (f : V → Fin 3) (hf : ppClasses H f) (t : ℕ) :
    Fintype.card V - 3 ≤ metricDimension (pendantPaths H t) := by
  have ex : ∃ n : ℕ, ∃ S : Finset (V × Fin (t+1)), S.card = n ∧
      ∀ u v, u ≠ v → ∃ w ∈ S, (pendantPaths H t).dist u w ≠
        (pendantPaths H t).dist v w := by
    refine ⟨_,Finset.univ,rfl,?_⟩
    intro u v h
    let _ : Nonempty V := ⟨u.1⟩
    refine ⟨v,Finset.mem_univ _,fun he => h ((pp_connected hh t).dist_eq_zero_iff.mp ?_)⟩
    simpa using he
  unfold metricDimension
  apply le_csInf ex
  rintro n ⟨S,rfl,hs⟩
  let B := S.image Prod.fst
  have hcard : Bᶜ.card ≤ (Finset.univ : Finset (Fin 3)).card := by
    apply Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
    intro a ha b hb hab
    have na : a ∉ B := Finset.mem_compl.mp ha
    have nb : b ∉ B := Finset.mem_compl.mp hb
    by_contra ne
    obtain ⟨⟨c,j⟩,hw,hne⟩ := hs (a,0) (b,0) (fun h => ne (congrArg Prod.fst h))
    have hc : c ∈ B := Finset.mem_image_of_mem Prod.fst hw
    have ac := (ne_of_mem_of_not_mem hc na).symm
    have bc := (ne_of_mem_of_not_mem hc nb).symm
    apply hne
    rw [pp_dist hh _ _ _ _ (Nat.zero_le _), pp_dist hh _ _ _ _ (Nat.zero_le _)]
    simp only [ac, bc, ↓reduceIte, ppD, hf a b c hab ac bc]
  rw [Finset.card_compl, Finset.card_univ, Fintype.card_fin] at hcard
  have : B.card ≤ S.card := Finset.card_image_le
  omega

instance ppDecA : DecidableRel completeTripartite133.Adj := by
  unfold completeTripartite133
  infer_instance

instance ppDecB : DecidableRel joinWithTwoEdges.Adj := by
  unfold joinWithTwoEdges
  infer_instance

lemma pp_smallA : ppSmall completeTripartite133 := by
  unfold ppSmall
  decide

lemma pp_smallB : ppSmall joinWithTwoEdges := by
  unfold ppSmall
  decide

lemma pp_metricA (t : ℕ) : metricDimension (pendantPaths completeTripartite133 t) = 4 := by
  refine le_antisymm ?_ ?_
  · refine (pp_resolve pp_smallA {1,2,4,5} (by exact ⟨1,by decide⟩) ?_ t).trans (by decide)
    unfold ppProfiles
    simp only [Finset.mem_insert, Finset.mem_singleton]
    decide
  · simpa using pp_min pp_smallA ![0,1,1,1,2,2,2] (by unfold ppClasses; decide) t

lemma pp_metricB (t : ℕ) : metricDimension (pendantPaths joinWithTwoEdges t) = 3 := by
  refine le_antisymm ?_ ?_
  · refine (pp_resolve pp_smallB {0,2,4} (by exact ⟨0,by decide⟩) ?_ t).trans (by decide)
    unfold ppProfiles
    simp only [Finset.mem_insert, Finset.mem_singleton]
    decide
  · simpa using pp_min pp_smallB ![0,0,1,1,2,2] (by unfold ppClasses; decide) t

lemma pp_distinguish (ht : 1 ≤ t) (hn : ∀ a, ∃ b, H.Adj a b)
    (a b : V) (i j : Fin (t+1)) (hij : i.val ≤ j.val) (hne : (a,i) ≠ (b,j)) :
    ∃ w, w ≠ (a,i) ∧ w ≠ (b,j) ∧ (pendantPaths H t).Adj (a,i) w ∧
      ¬ (pendantPaths H t).Adj (b,j) w := by
  by_cases hi : i.val = 0
  · by_cases ab : a = b
    · subst b
      have ij : i ≠ j := fun h => hne (by rw [h])
      have hj : j.val ≠ 0 := fun e => ij (Fin.ext (hi.trans e.symm))
      obtain ⟨c,hc⟩ := hn a
      refine ⟨(c,0), fun h => hc.ne' (congrArg Prod.fst h),
        fun h => hc.ne' (congrArg Prod.fst h), pp_adj.mpr (.inl ⟨hi,rfl,hc⟩), ?_⟩
      simp [pp_adj,hj,hc.ne]
    · let k : Fin (t+1) := ⟨1,by omega⟩
      have hk : k.val = 1 := rfl
      refine ⟨(a,k), fun h => ?_, fun h => ab (congrArg Prod.fst h),
        pp_adj.mpr (.inr ⟨rfl,.inl (by omega)⟩), ?_⟩
      · have : k = i := congrArg Prod.snd h
        omega
      · simp [pp_adj, hk, Ne.symm ab]
  · let k : Fin (t+1) := ⟨i.val - 1, by omega⟩
    have hk : k.val + 1 = i.val := by change i.val - 1 + 1 = _; omega
    refine ⟨(a,k), fun h => ?_, fun h => ?_, pp_adj.mpr (.inr ⟨rfl,.inr hk⟩), ?_⟩
    · have : k = i := congrArg Prod.snd h
      omega
    · have : k = j := congrArg Prod.snd h
      omega
    · intro e
      rcases pp_adj.mp e with ⟨hj,_,_⟩ | ⟨rfl,h⟩
      · omega
      · have e : i = j := Fin.ext (by omega)
        exact hne (by rw [e])

lemma pp_twins (ht : 1 ≤ t) (hn : ∀ a, ∃ b, H.Adj a b) :
    twinFree (pendantPaths H t) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ ne
  rcases le_total i.val j.val with h | h
  · obtain ⟨w,u,v,p,q⟩ := pp_distinguish ht hn a b i j h ne
    exact ⟨w,u,v,fun e => q (e.mp p)⟩
  · obtain ⟨w,u,v,p,q⟩ := pp_distinguish ht hn b a j i h ne.symm
    exact ⟨w,v,u,fun e => q (e.mpr p)⟩

open Matrix Polynomial
open scoped Kronecker

def ppA (H : SimpleGraph V) [DecidableRel H.Adj] (a b : V) : ℝ :=
  if H.Adj a b then 1 else 0

lemma pp_entry [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (e : ℝ) (a b : V) :
    spectralMatrix H e a b =
      (if a = b then ∑ c, ppA H a c else 0) - e * ppA H a b := by
  classical
  have h : spectralMatrix H e = H.degMatrix ℝ - e • H.adjMatrix ℝ := by
    unfold spectralMatrix
    congr 3 <;> exact Subsingleton.elim _ _
  rw [h]
  rw [Matrix.sub_apply, degMatrix, diagonal_apply, degree_eq_sum_if_adj,
    Matrix.smul_apply, smul_eq_mul, adjMatrix_apply]
  rfl

noncomputable def ppE (t : ℕ) : Matrix (Fin (t+1)) (Fin (t+1)) ℝ :=
  diagonal fun i => if i = 0 then 1 else 0

lemma pp_depth (i j : Fin (t+1)) :
    (depthPath t).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [depthPath, fromRel_adj]
  exact and_iff_right_of_imp fun h e => by subst j; omega

lemma pp_adj_split [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableRel (pendantPaths H t).Adj] [DecidableRel (depthPath t).Adj]
    (a b : V) (i j : Fin (t+1)) :
    ppA (pendantPaths H t) (a,i) (b,j) =
      ppA H a b * ppE t i j + (if a = b then ppA (depthPath t) i j else 0) := by
  unfold ppA ppE
  simp only [pp_adj, pp_depth, diagonal_apply]
  by_cases h : a = b
  · subst b
    simp
  · by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        simp [h]
      · have hj' : j.val ≠ 0 := fun e => hj (Fin.ext e)
        simp [h, hj', Ne.symm hj]
    · have hi' : i.val ≠ 0 := fun e => hi (Fin.ext e)
      simp [h,hi,hi']

lemma pp_deg_split [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableRel (pendantPaths H t).Adj] [DecidableRel (depthPath t).Adj]
    (a : V) (i : Fin (t+1)) :
    (∑ x, ppA (pendantPaths H t) (a,i) x) =
      (∑ b, ppA H a b) * ppE t i i + ∑ j, ppA (depthPath t) i j := by
  rw [Fintype.sum_prod_type]
  simp only [pp_adj_split, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp [ppE, diagonal_apply, Finset.sum_ite_irrel]

lemma pp_matrix [Fintype V] [DecidableEq V] (H : SimpleGraph V) (e : ℝ) (t : ℕ) :
    spectralMatrix (pendantPaths H t) e =
      spectralMatrix H e ⊗ₖ ppE t + (1 : Matrix V V ℝ) ⊗ₖ spectralMatrix (depthPath t) e := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [pp_entry, pp_deg_split, pp_adj_split, Matrix.add_apply, kronecker_apply,
    kronecker_apply, pp_entry, pp_entry, Matrix.one_apply]
  by_cases h : a = b
  · subst b
    by_cases hij : i = j
    · subst j
      simp
      ring
    · simp [hij,ppE]
  · simp [h]
    ring

lemma pp_char_blocks {W : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (B : V → Matrix W W ℝ) :
    (blockDiagonal B).charpoly = ∏ a, (B a).charpoly := by
  have h : (blockDiagonal B).charmatrix = blockDiagonal (fun a => (B a).charmatrix) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases hab : a = b
    · subst b
      simp [charmatrix_apply, blockDiagonal_apply, diagonal_apply]
    · simp [blockDiagonal_apply, hab]
  unfold Matrix.charpoly
  rw [h, det_blockDiagonal]

lemma pp_char_diag [Fintype V] [DecidableEq V] (d : V → ℝ) (e : ℝ) (t : ℕ) :
    (diagonal d ⊗ₖ ppE t + (1 : Matrix V V ℝ) ⊗ₖ spectralMatrix (depthPath t) e).charpoly =
      ∏ a, (pathBlock t e (d a)).charpoly := by
  let B := fun a => pathBlock t e (d a)
  have h : diagonal d ⊗ₖ ppE t + (1 : Matrix V V ℝ) ⊗ₖ spectralMatrix (depthPath t) e =
      reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (blockDiagonal B) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hab : a = b
    · subst b
      simp [B, pathBlock, ppE, diagonal_apply, blockDiagonal_apply,
        reindex_apply, mul_ite, add_comm]
    · simp [hab, blockDiagonal_apply, reindex_apply]
  rw [h, charpoly_reindex, pp_char_blocks]

structure ppBasis [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (d : V → ℝ) where
  P : Matrix V V ℝ
  Q : Matrix V V ℝ
  inv : Q * P = 1
  eig : A * P = P * diagonal d

lemma pp_conj [Fintype V] [DecidableEq V] {A D P Q : Matrix V V ℝ}
    (h : Q * P = 1) (k : A * P = P * D) : A.charpoly = D.charpoly := by
  calc
    A.charpoly = (A * P * Q).charpoly := by rw [Matrix.mul_assoc, mul_eq_one_comm.mp h, mul_one]
    _ = D.charpoly := by rw [charpoly_mul_comm, k, ← Matrix.mul_assoc, h, one_mul]

lemma pp_lift_char [Fintype V] [DecidableEq V] {e : ℝ} {d : V → ℝ}
    (p : ppBasis (spectralMatrix H e) d) (t : ℕ) :
    (spectralMatrix (pendantPaths H t) e).charpoly = ∏ a, (pathBlock t e (d a)).charpoly := by
  rw [pp_matrix, ← pp_char_diag]
  let I : Matrix (Fin (t+1)) (Fin (t+1)) ℝ := 1
  apply pp_conj (P := p.P ⊗ₖ I) (Q := p.Q ⊗ₖ I)
  · rw [← mul_kronecker_mul, p.inv]
    simp [I]
  · rw [add_mul, mul_add]
    simp only [← mul_kronecker_mul, p.eig, I, mul_one, one_mul]

lemma pp_sym [Fintype V] (H : SimpleGraph V) (e : ℝ) :
    (spectralMatrix H e).IsHermitian := by
  classical
  apply isHermitian_iff_isSymm.mpr
  apply IsSymm.ext
  intro i j
  by_cases h : i = j
  · subst j
    rfl
  · rw [pp_entry, pp_entry]
    simp [h, Ne.symm h, ppA, H.adj_comm j i]

lemma pp_herm (t : ℕ) (e μ : ℝ) : (pathBlock t e μ).IsHermitian :=
  (pp_sym (depthPath t) e).add (isHermitian_diagonal _)

lemma pp_above {e μ : ℝ} {i j : Fin (t+1)} (h : i.val < j.val) :
    pathBlock t e μ i j = if i.val + 1 = j.val then -e else 0 := by
  classical
  have ne : i ≠ j := fun he => by subst j; omega
  have no : j.val + 1 ≠ i.val := by omega
  rw [pathBlock, Matrix.add_apply, diagonal_apply_ne _ ne, pp_entry]
  simp [ne, ppA, pp_depth, no, mul_ite, neg_ite]

-- In each row the only term beyond the known coordinates is the next one.
lemma pp_unique {e μ z : ℝ} (he : e ≠ 0) {x : Fin (t+1) → ℝ}
    (hx : pathBlock t e μ *ᵥ x = z • x) (h0 : x 0 = 0) : x = 0 := by
  have h : ∀ n, ∀ i : Fin (t+1), i.val ≤ n → x i = 0 := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero hi), h0]
    | succ n ih =>
      intro j hj
      by_cases hj' : j.val ≤ n
      · exact ih j hj'
      let i : Fin (t+1) := ⟨n,by omega⟩
      have hi : i.val = n := rfl
      have row := congrFun hx i
      change (∑ k, pathBlock t e μ i k * x k) = z * x i at row
      rw [ih i hi.le, mul_zero, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at row
      · rw [pp_above (by omega), ite_eq_left (by omega)] at row
        exact (mul_eq_zero.mp row).resolve_left (neg_ne_zero.mpr he)
      · intro k _ hkj
        by_cases hk : k.val ≤ n
        · rw [ih k hk, mul_zero]
        · have hne : k.val ≠ j.val := fun e => hkj (Fin.ext e)
          rw [pp_above (by omega), ite_eq_right (by omega), zero_mul]
  exact funext fun i => h i.val i le_rfl

lemma pp_pair {e μ ν z : ℝ} {x y : Fin (t+1) → ℝ}
    (hx : pathBlock t e μ *ᵥ x = z • x) (hy : pathBlock t e ν *ᵥ y = z • y)
    (hx0 : x 0 ≠ 0) (hy0 : y 0 ≠ 0) : μ = ν := by
  have hv : y ᵥ* pathBlock t e ν = z • y := by
    have h := vecMul_transpose (pathBlock t e ν) y
    rw [(pp_herm t e ν).isSymm.eq, hy] at h
    exact h
  have hd : y ⬝ᵥ ((pathBlock t e μ - pathBlock t e ν) *ᵥ x) = 0 := by
    rw [sub_mulVec, dotProduct_sub, hx, dotProduct_mulVec, hv, smul_dotProduct,
      dotProduct_smul, sub_self]
  have heq : pathBlock t e μ - pathBlock t e ν =
      diagonal (fun i : Fin (t+1) => if i = 0 then μ - ν else 0) := by
    unfold pathBlock
    rw [add_sub_add_left_eq_sub, diagonal_sub]
    congr 1
    funext i
    split <;> simp
  rw [heq] at hd
  simp [dotProduct, mulVec_diagonal, ite_mul, mul_ite] at hd
  simp [hx0,hy0] at hd
  exact sub_eq_zero.mp hd

noncomputable def ppEig (t : ℕ) (e μ : ℝ) :=
  (pp_herm t e μ).eigenvalues

noncomputable def ppVec (t : ℕ) (e μ : ℝ) (i : Fin (t+1)) : Fin (t+1) → ℝ :=
  ⇑((pp_herm t e μ).eigenvectorBasis i)

lemma pp_eigen (e μ : ℝ) (i : Fin (t+1)) :
    pathBlock t e μ *ᵥ ppVec t e μ i = ppEig t e μ i • ppVec t e μ i :=
  (pp_herm t e μ).mulVec_eigenvectorBasis i

lemma pp_coordinate (e μ : ℝ) (i : Fin (t+1)) :
    star ((pp_herm t e μ).eigenvectorUnitary : Matrix _ _ ℝ) *ᵥ ppVec t e μ i =
      Pi.single i 1 := (pp_herm t e μ).star_eigenvectorUnitary_mulVec i

lemma pp_nonzero {e : ℝ} (he : e ≠ 0) (μ : ℝ) (i : Fin (t+1)) :
    ppVec t e μ i 0 ≠ 0 := by
  intro h
  have z := pp_unique he (pp_eigen e μ i) h
  have q := pp_coordinate e μ i
  rw [z, mulVec_zero] at q
  simpa using congrFun q i

lemma pp_injective {e : ℝ} (he : e ≠ 0) (μ : ℝ) (t : ℕ) :
    Function.Injective (ppEig t e μ) := by
  intro i j hij
  let a := ppVec t e μ j 0
  let b := ppVec t e μ i 0
  have hz : a • ppVec t e μ i - b • ppVec t e μ j = 0 := by
    apply pp_unique (μ := μ) (z := ppEig t e μ j) he
    · rw [mulVec_sub, mulVec_smul, mulVec_smul, pp_eigen, pp_eigen, hij, smul_sub,
        smul_comm a, smul_comm b]
    · simp [a,b,mul_comm]
  have eq := congrArg (fun v => star ((pp_herm t e μ).eigenvectorUnitary :
      Matrix (Fin (t+1)) (Fin (t+1)) ℝ) *ᵥ v) hz
  simp only [mulVec_sub, mulVec_smul, pp_coordinate, mulVec_zero] at eq
  by_contra ne
  have hi := congrFun eq i
  exact pp_nonzero he μ j (by simpa [ne,a] using hi)

lemma pp_product (p : V → ℝ[X]) (hn : ∀ a, p a ≠ 0) (s : Finset V) (z : ℝ) :
    (∏ a ∈ s, p a).rootMultiplicity z = ∑ a ∈ s, (p a).rootMultiplicity z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    simpa only [map_one] using rootMultiplicity_C (1 : ℝ) z
  | @insert a s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, rootMultiplicity_mul, ih]
    exact mul_ne_zero (hn a) (Finset.prod_ne_zero_iff.mpr fun b _ => hn b)

noncomputable def ppCount [Fintype V] (d : V → ℝ) (z : ℝ) :=
  ∑ a, if z = d a then (1 : ℕ) else 0

lemma pp_count [Fintype V] (d : V → ℝ) (z : ℝ) :
    (∏ a, (X - C (d a))).rootMultiplicity z = ppCount d z := by
  rw [pp_product _ (fun a => X_sub_C_ne_zero _)]
  simp only [rootMultiplicity_X_sub_C, ppCount]

lemma pp_pos [Fintype V] {d : V → ℝ} {z : ℝ} :
    0 < ppCount d z ↔ ∃ a, z = d a := by
  constructor
  · intro h
    by_contra! he
    simp [ppCount,he] at h
  · rintro ⟨a,rfl⟩
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a,Finset.mem_univ _,by simp⟩

lemma pp_block_count (t : ℕ) (e μ z : ℝ) :
    (pathBlock t e μ).charpoly.rootMultiplicity z = ppCount (ppEig t e μ) z := by
  rw [(pp_herm t e μ).charpoly_eq]
  exact pp_count (ppEig t e μ) z

lemma pp_one {e : ℝ} (he : e ≠ 0) (μ : ℝ) (j : Fin (t+1)) :
    (pathBlock t e μ).charpoly.rootMultiplicity (ppEig t e μ j) = 1 := by
  rw [pp_block_count, ppCount, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro i _ hij
    exact ite_eq_right fun h => hij ((pp_injective he μ t) h.symm)

lemma pp_separate {e μ ν z : ℝ} (he : e ≠ 0) (hne : μ ≠ ν)
    (hz : 0 < (pathBlock t e μ).charpoly.rootMultiplicity z) :
    (pathBlock t e ν).charpoly.rootMultiplicity z = 0 := by
  by_contra h
  rw [pp_block_count] at h hz
  obtain ⟨i,hi⟩ := pp_pos.mp hz
  obtain ⟨j,hj⟩ := pp_pos.mp (Nat.pos_of_ne_zero h)
  have hx := pp_eigen e μ i
  have hy := pp_eigen e ν j
  rw [← hi] at hx
  rw [← hj] at hy
  exact hne (pp_pair hx hy (pp_nonzero he μ i) (pp_nonzero he ν j))

lemma pp_mult [Fintype V] [DecidableEq V] (H : SimpleGraph V) (e z : ℝ) :
    eigenMultiplicity H e z = (spectralMatrix H e).charpoly.rootMultiplicity z := by
  unfold eigenMultiplicity
  congr 2

lemma pp_sum [Fintype V] [DecidableEq V] {e : ℝ} {d : V → ℝ}
    (p : ppBasis (spectralMatrix H e) d) (t : ℕ) (z : ℝ) :
    eigenMultiplicity (pendantPaths H t) e z =
      ∑ a, (pathBlock t e (d a)).charpoly.rootMultiplicity z := by
  rw [pp_mult, pp_lift_char p, pp_product _ (fun a => (Matrix.charpoly_monic _).ne_zero)]

lemma pp_base [Fintype V] [DecidableEq V] {e : ℝ} {d : V → ℝ}
    (p : ppBasis (spectralMatrix H e) d) (μ : ℝ) :
    eigenMultiplicity H e μ = ppCount d μ := by
  rw [pp_mult, pp_conj p.inv p.eig, charpoly_diagonal, pp_count]

lemma pp_rooted [Fintype V] [DecidableEq V] {e : ℝ} {d : V → ℝ}
    (p : ppBasis (spectralMatrix H e) d) (he : e ≠ 0) (t : ℕ) :
    rootedSpectrum H t e := by
  simp only [rootedSpectrum]
  refine ⟨?_,?_,?_,?_⟩
  · intro μ _ z
    by_cases h : 0 < (pathBlock t e μ).charpoly.rootMultiplicity z
    · rw [pp_block_count] at h
      obtain ⟨j,rfl⟩ := pp_pos.mp h
      exact (pp_one he μ j).le
    · exact le_trans (le_of_not_gt h) (Nat.zero_le _)
  · intro μ ν _ _ h z hz
    exact pp_separate he h hz
  · intro μ _ z hz
    rw [pp_sum p, pp_base p, ppCount]
    apply Finset.sum_congr rfl
    intro a _
    split
    · next h =>
        subst μ
        rw [pp_block_count] at hz
        obtain ⟨j,rfl⟩ := pp_pos.mp hz
        exact pp_one he _ j
    · exact pp_separate he ‹_› hz
  · intro z hz
    rw [pp_sum p] at hz
    by_contra h
    have h0 : ∀ a, (pathBlock t e (d a)).charpoly.rootMultiplicity z = 0 := by
      intro a
      by_contra ha
      apply h
      exact ⟨d a, (pp_base p _).symm ▸ pp_pos.mpr ⟨a,rfl⟩, Nat.pos_of_ne_zero ha⟩
    simp [h0] at hz

lemma pp_max [Fintype V] [DecidableEq V] {e : ℝ} {d : V → ℝ}
    (p : ppBasis (spectralMatrix H e) d) (he : e ≠ 0) (t : ℕ)
    (n : ℕ) (ub : ∀ a, ppCount d (d a) ≤ n) (a : V) (ha : ppCount d (d a) = n) :
    maxMultiplicity (pendantPaths H t) e = n := by
  have hr := pp_rooted p he t
  simp only [rootedSpectrum] at hr
  obtain ⟨_,_,pres,ex⟩ := hr
  have bound : ∀ m ∈ Set.range (eigenMultiplicity (pendantPaths H t) e), m ≤ n := by
    rintro _ ⟨z,rfl⟩
    by_cases h : 0 < eigenMultiplicity (pendantPaths H t) e z
    · obtain ⟨μ,hμ,hz⟩ := ex z h
      rw [pres μ hμ z hz, pp_base p]
      rw [pp_base p] at hμ
      obtain ⟨b,rfl⟩ := pp_pos.mp hμ
      exact ub b
    · exact le_trans (le_of_not_gt h) (Nat.zero_le _)
  have pos : 0 < eigenMultiplicity H e (d a) := by
    rw [pp_base p]
    exact pp_pos.mpr ⟨a,rfl⟩
  have hn : n ∈ Set.range (eigenMultiplicity (pendantPaths H t) e) := by
    refine ⟨ppEig t e (d a) 0, ?_⟩
    rw [pres _ pos _ (by rw [pp_one he]; decide), pp_base p, ha]
  exact le_antisymm (csSup_le ⟨n,hn⟩ bound) (le_csSup ⟨n,bound⟩ hn)

-- Integer eigenvectors are stored as rows. Dividing each row by its squared
-- length gives the inverse of the matrix whose columns are these vectors.
def ppZ [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (s : ℤ) (i j : V) : ℤ :=
  (if i = j then ∑ k, if H.Adj i k then 1 else 0 else 0) -
    s * (if H.Adj i j then 1 else 0)

lemma pp_cast [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (s : ℤ) (i j : V) : (ppZ H s i j : ℝ) = spectralMatrix H (s : ℝ) i j := by
  rw [pp_entry]
  simp only [ppZ, ppA, Int.cast_sub, Int.cast_mul, Int.cast_sum,
    apply_ite (fun x : ℤ => (x : ℝ)), Int.cast_zero, Int.cast_one]

def ppOrth [Fintype V] [DecidableEq V] (v : V → V → ℤ) (m : V → ℤ) : Prop :=
  ∀ i j, ∑ k, v i k * v j k = if i = j then m i else 0

def ppRows [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (s : ℤ) (v : V → V → ℤ) (d : V → ℤ) : Prop :=
  ∀ i j, ∑ k, ppZ H s i k * v j k = v j i * d j

noncomputable def ppCertified [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (s : ℤ) (v : V → V → ℤ) (d m : V → ℤ)
    (hn : ∀ i, m i ≠ 0) (ho : ppOrth v m) (hr : ppRows H s v d) :
    ppBasis (spectralMatrix H (s : ℝ)) (fun i => (d i : ℝ)) where
  P := Matrix.of fun i j => (v j i : ℝ)
  Q := Matrix.of fun i j => (m i : ℝ)⁻¹ * (v i j : ℝ)
  inv := by
    ext i j
    have h := congrArg (fun x : ℤ => (x : ℝ)) (ho i j)
    simp only [Int.cast_sum, Int.cast_mul, apply_ite (fun x : ℤ => (x : ℝ)), Int.cast_zero] at h
    simp only [Matrix.mul_apply, of_apply, mul_assoc, ← Finset.mul_sum, h, Matrix.one_apply]
    split
    · exact inv_mul_cancel₀ (by exact_mod_cast hn i)
    · exact mul_zero _
  eig := by
    ext i j
    have h := congrArg (fun x : ℤ => (x : ℝ)) (hr i j)
    simp only [Int.cast_sum, Int.cast_mul, pp_cast] at h
    rw [mul_diagonal, Matrix.mul_apply]
    exact h

def ppN [Fintype V] (d : V → ℤ) (i : V) : ℕ :=
  ∑ j, if d i = d j then 1 else 0

lemma pp_certificate [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (s : ℤ) (v : V → V → ℤ) (d m : V → ℤ) (hs : s ≠ 0)
    (hn : ∀ i, m i ≠ 0) (ho : ppOrth v m) (hr : ppRows H s v d)
    (n : ℕ) (a : V) (ub : ∀ i, ppN d i ≤ n) (attain : ppN d a = n) (t : ℕ) :
    maxMultiplicity (pendantPaths H t) (s : ℝ) = n ∧ rootedSpectrum H t (s : ℝ) := by
  let p := ppCertified H s v d m hn ho hr
  have he : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have count : ∀ i, ppCount (fun j => (d j : ℝ)) (d i) = ppN d i := by
    intro i
    simp [ppCount, ppN]
  refine ⟨pp_max p he t n ?_ a ?_, pp_rooted p he t⟩
  · intro i
    rw [count]
    exact ub i
  · rw [count, attain]

def ppVAL : Fin 7 → Fin 7 → ℤ :=
  ![![0,1,-1,0,0,0,0],
    ![0,1,1,-2,0,0,0],
    ![0,0,0,0,1,-1,0],
    ![0,0,0,0,1,1,-2],
    ![0,1,1,1,-1,-1,-1],
    ![1,1,1,1,1,1,1],
    ![-6,1,1,1,1,1,1]]

def ppDAL : Fin 7 → ℤ := ![4,4,4,4,7,0,7]

def ppMAL : Fin 7 → ℤ := ![2,6,2,6,6,7,42]

lemma ppOrthAL : ppOrth ppVAL ppMAL := by
  unfold ppOrth
  decide

lemma ppRowsAL : ppRows completeTripartite133 1 ppVAL ppDAL := by
  unfold ppRows
  decide

lemma ppAL (t : ℕ) :
    maxMultiplicity (pendantPaths completeTripartite133 t) 1 = 4 ∧
    rootedSpectrum completeTripartite133 t 1 := by
  simpa only [Int.cast_one] using
    pp_certificate completeTripartite133 1 ppVAL ppDAL ppMAL (by decide)
      (by decide) ppOrthAL ppRowsAL 4 0 (by decide) (by decide) t

def ppVAQ : Fin 7 → Fin 7 → ℤ :=
  ![![0,1,-1,0,0,0,0],
    ![0,1,1,-2,0,0,0],
    ![0,0,0,0,1,-1,0],
    ![0,0,0,0,1,1,-2],
    ![0,1,1,1,-1,-1,-1],
    ![-3,1,1,1,1,1,1],
    ![2,1,1,1,1,1,1]]

def ppDAQ : Fin 7 → ℤ := ![4,4,4,4,1,4,9]

def ppMAQ : Fin 7 → ℤ := ![2,6,2,6,6,15,10]

lemma ppOrthAQ : ppOrth ppVAQ ppMAQ := by
  unfold ppOrth
  decide

lemma ppRowsAQ : ppRows completeTripartite133 (-1) ppVAQ ppDAQ := by
  unfold ppRows
  decide

lemma ppAQ (t : ℕ) :
    maxMultiplicity (pendantPaths completeTripartite133 t) (-1) = 5 ∧
    rootedSpectrum completeTripartite133 t (-1) := by
  simpa only [Int.cast_one, Int.cast_neg] using
    pp_certificate completeTripartite133 (-1) ppVAQ ppDAQ ppMAQ (by decide)
      (by decide) ppOrthAQ ppRowsAQ 5 0 (by decide) (by decide) t

def ppVBL : Fin 6 → Fin 6 → ℤ :=
  ![![0,0,1,-1,0,0],
    ![0,0,0,0,1,-1],
    ![1,-1,0,0,0,0],
    ![0,0,1,1,-1,-1],
    ![1,1,1,1,1,1],
    ![-2,-2,1,1,1,1]]

def ppDBL : Fin 6 → ℤ := ![4,4,6,2,0,6]

def ppMBL : Fin 6 → ℤ := ![2,2,2,4,6,12]

lemma ppOrthBL : ppOrth ppVBL ppMBL := by
  unfold ppOrth
  decide

lemma ppRowsBL : ppRows joinWithTwoEdges 1 ppVBL ppDBL := by
  unfold ppRows
  decide

lemma ppBL (t : ℕ) :
    maxMultiplicity (pendantPaths joinWithTwoEdges t) 1 = 2 ∧
    rootedSpectrum joinWithTwoEdges t 1 := by
  simpa only [Int.cast_one] using
    pp_certificate joinWithTwoEdges 1 ppVBL ppDBL ppMBL (by decide)
      (by decide) ppOrthBL ppRowsBL 2 0 (by decide) (by decide) t

def ppVBQ : Fin 6 → Fin 6 → ℤ :=
  ![![0,0,1,-1,0,0],
    ![0,0,0,0,1,-1],
    ![1,-1,0,0,0,0],
    ![0,0,1,1,-1,-1],
    ![-1,-1,1,1,1,1],
    ![2,2,1,1,1,1]]

def ppDBQ : Fin 6 → ℤ := ![2,2,4,4,2,8]

def ppMBQ : Fin 6 → ℤ := ![2,2,2,4,6,12]

lemma ppOrthBQ : ppOrth ppVBQ ppMBQ := by
  unfold ppOrth
  decide

lemma ppRowsBQ : ppRows joinWithTwoEdges (-1) ppVBQ ppDBQ := by
  unfold ppRows
  decide

lemma ppBQ (t : ℕ) :
    maxMultiplicity (pendantPaths joinWithTwoEdges t) (-1) = 3 ∧
    rootedSpectrum joinWithTwoEdges t (-1) := by
  simpa only [Int.cast_one, Int.cast_neg] using
    pp_certificate joinWithTwoEdges (-1) ppVBQ ppDBQ ppMBQ (by decide)
      (by decide) ppOrthBQ ppRowsBQ 3 0 (by decide) (by decide) t

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro t ht
    refine ⟨pp_connected pp_smallA t, pp_twins ht (H := completeTripartite133) (by decide),
      pp_metricA t, (ppAL t).1, (ppAQ t).1, pp_connected pp_smallB t,
      pp_twins ht (H := joinWithTwoEdges) (by decide), pp_metricB t,
      (ppBL t).1, (ppBQ t).1, ?_⟩
    rintro e (rfl | rfl)
    · exact ⟨(ppAL t).2, (ppBL t).2⟩
    · exact ⟨(ppAQ t).2, (ppBQ t).2⟩
  · intro s t _ _ h
    exact ⟨pp_order completeTripartite133 h, pp_order joinWithTwoEdges h⟩
