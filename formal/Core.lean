module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Union

public section

/- Dense-core argument for the local transversal problem. -/
namespace Local616

open Finset
variable {α : Type*} [DecidableEq α]

structure Local (F : Finset (Finset α)) (r t : ℕ) : Prop where
  size : ∀ A ∈ F, A.card = r
  avoid : ∀ S : Finset α, S.card ≤ t → ∃ A ∈ F, Disjoint A S
  four : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
    A ∩ B ∩ C ∩ D = ∅ → 3 * r ≤ (A ∪ B ∪ C ∪ D).card + 2

omit [DecidableEq α] in
private theorem select {X : Finset α} {n : ℕ} (h : n ≤ X.card) :
    ∃ U ⊆ X, U.card = n := by
  obtain ⟨U, _, sub, size⟩ := exists_subsuperset_card_eq (empty_subset X) (by simp : (∅ : Finset α).card ≤ n) h
  exact ⟨U,sub,size⟩

private theorem prefer {X Y : Finset α} {n : ℕ} (s : Y ⊆ X) (h : n ≤ X.card) :
    ∃ U ⊆ X, U.card = n ∧ (Y \ U).card = Y.card - n := by
  rcases le_total n Y.card with e|e
  · obtain ⟨U, sub, k⟩ := select e
    exact ⟨U,Subset.trans sub s,k,by rw [card_sdiff_of_subset sub,k]⟩
  · obtain ⟨U,sub,hU,k⟩ := exists_subsuperset_card_eq s e h
    exact ⟨U,hU,k,by rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty, Nat.sub_eq_zero_of_le e]⟩

private theorem capacity (K W A B C D : Finset α) (s : W ⊆ K)
    (a : Disjoint A W) (b : Disjoint B W) (c : Disjoint C W) (d : Disjoint D W) :
    (A ∪ B ∪ C ∪ D).card + W.card + ((A ∩ B) \ K).card +
      ((A ∩ B ∩ C) \ K).card ≤ K.card + (A \ K).card + (B \ K).card +
        (C \ K).card + (D \ K).card := by
  have inside : (A ∪ B ∪ C ∪ D) ∩ K ⊆ K \ W := by
    simp only [disjoint_left,subset_iff,mem_inter,mem_union,mem_sdiff] at *
    grind
  have sc := card_le_card inside
  rw [card_sdiff_of_subset s] at sc
  have ws := card_le_card s
  have eq : (A ∪ B ∪ C ∪ D) \ K = (A \ K) ∪ (B \ K) ∪ (C \ K) ∪ (D \ K) := by
    ext x; simp only [mem_sdiff,mem_union]; grind
  have e₁ : (A ∩ B) \ K = (A \ K) ∩ (B \ K) := by
    ext x; simp only [mem_sdiff,mem_inter]; grind
  have e₂ : (A ∩ B ∩ C) \ K ⊆ ((A \ K) ∪ (B \ K)) ∩ (C \ K) := by
    simp only [subset_iff,mem_sdiff,mem_inter,mem_union]; grind
  have o := card_sdiff_add_card_inter (A ∪ B ∪ C ∪ D) K
  rw [eq] at o
  have s₂ := card_le_card e₂
  have u := card_union_le ((A \ K) ∪ (B \ K) ∪ (C \ K)) (D \ K)
  have p := card_union_add_card_inter (A \ K) (B \ K)
  have q := card_union_add_card_inter ((A \ K) ∪ (B \ K)) (C \ K)
  rw [e₁]
  omega

variable {F : Finset (Finset α)} {r t h θ : ℕ} {K A B C D : Finset α}

private theorem lowerCost (L : Local F r t) (hit : ∀ X ∈ F, h ≤ (X ∩ K).card)
    (a : A ∈ F) (b : B ∈ F) (c : C ∈ F) (W : Finset α) (s : W ⊆ K)
    (wa : Disjoint A W) (wb : Disjoint B W) (wc : Disjoint C W)
    (dis : (A ∩ B ∩ C).card + W.card ≤ t) :
    4*h + W.card + ((A ∩ B) \ K).card + ((A ∩ B ∩ C) \ K).card ≤ r+2+K.card := by
  obtain ⟨D,d,u⟩ := L.avoid _ (le_trans (card_union_le (A ∩ B ∩ C) W) dis)
  have wd : Disjoint D W := u.mono_right subset_union_right
  have ds : Disjoint D (A ∩ B ∩ C) := u.mono_right subset_union_left
  have e := L.four _ a _ b _ c _ d (disjoint_iff_inter_eq_empty.mp ds.symm)
  have q := capacity K W A B C D s wa wb wc wd
  have mx : ∀ X ∈ F, (X \ K).card + h ≤ r := by
    intro X x
    have := card_sdiff_add_card_inter X K
    have := L.size X x
    have := hit X x
    omega
  have := mx A a
  have := mx B b
  have := mx C c
  have := mx D d
  omega

private theorem hot (L : Local F r t) (hit : ∀ X ∈ F, h ≤ (X ∩ K).card)
    (k : r+3+K.card ≤ 4*h+θ) (a : A ∈ F) (b : B ∈ F) (c : C ∈ F)
    (big : θ ≤ ((A ∩ B) \ K).card) : t < (A ∩ B ∩ C).card := by
  by_contra! hsmall
  have := lowerCost L hit a b c ∅ (empty_subset _) (by simp) (by simp) (by simp) (by simpa using hsmall)
  simp only [card_empty] at this
  omega

private theorem innerBound (K A B C T U : Finset α)
    (ts : T ⊆ A ∩ K) (us : U ⊆ A ∩ K) (tu : Disjoint T U)
    (bt : Disjoint B T) (cu : Disjoint C U) :
    (A ∩ B ∩ C ∩ K).card + T.card + U.card ≤ (A ∩ K).card := by
  have sub : A ∩ B ∩ C ∩ K ⊆ (A ∩ K) \ (T ∪ U) := by
    simp only [disjoint_left,subset_iff,mem_inter,mem_union,mem_sdiff] at *
    grind
  have bound := card_le_card sub
  have join : T ∪ U ⊆ A ∩ K := union_subset ts us
  rw [card_sdiff_of_subset join] at bound
  have := card_le_card join
  have := card_union_of_disjoint tu
  omega

private theorem fan (L : Local F r t) (hit : ∀ X ∈ F, h ≤ (X ∩ K).card)
    (k : r+3+K.card ≤ 4*h+θ) (a : A ∈ F) (ha : (A ∩ K).card = h)
    (ht : θ ≤ t) (hc : 2*t ≤ h+2*θ) (hb : 3*θ+h ≤ 3*t)
    {W U : Finset α} (ws : W ⊆ K \ A) (wn : W.card = θ)
    (us : U ⊆ A ∩ K) (un : U.card = t-θ)
    (b : B ∈ F) (bu : Disjoint B (W ∪ U)) : θ ≤ ((A ∩ B) \ K).card := by
  obtain ⟨T,ts,tn⟩ := select (X := (A ∩ K) \ U)
    (show t-θ ≤ ((A ∩ K) \ U).card by rw [card_sdiff_of_subset us]; omega)
  obtain ⟨C,c,ct⟩ := L.avoid (W ∪ T) (by have := card_union_le W T; omega)
  have st : T ⊆ A ∩ K := Subset.trans ts sdiff_subset
  have dt : Disjoint U T := by
    simp only [disjoint_left, subset_iff,mem_sdiff] at ts ⊢
    grind
  have ib := innerBound K A B C U T us st dt
    (bu.mono_right subset_union_right) (ct.mono_right subset_union_right)
  have split := card_sdiff_add_card_inter (A ∩ B ∩ C) K
  have le : ((A ∩ B ∩ C) \ K).card ≤ ((A ∩ B) \ K).card := by
    apply card_le_card
    simp only [subset_iff,mem_sdiff,mem_inter];grind
  by_contra! hsmall
  obtain ⟨Z,zs,zn⟩ := select (X := W)
    (show θ - ((A ∩ B ∩ C) \ K).card ≤ W.card by omega)
  have zka := Subset.trans zs ws
  have az : Disjoint A Z := by
    simp only [disjoint_left,subset_iff,mem_sdiff] at zka ⊢
    grind
  have bz := bu.mono_right (Subset.trans zs subset_union_left)
  have cz := ct.mono_right (Subset.trans zs subset_union_left)
  have cost := lowerCost L hit a b c Z (Subset.trans zka sdiff_subset) az bz cz (by omega)
  omega

private theorem propagate (L : Local F r t) (hit : ∀ X ∈ F, h ≤ (X ∩ K).card)
    (k : r+3+K.card ≤ 4*h+θ) (a : A ∈ F) (ha : (A ∩ K).card = h)
    (ht : θ ≤ t) (hc : 2*t ≤ h+2*θ) (hb : 3*θ+h ≤ 3*t)
    (bigK : h+t ≤ K.card) {s : ℕ} (st : s ≤ t)
    (fit : 2*t ≤ h+θ+s) (small : 2*θ+h+s ≤ 3*t)
    {Q : Finset α} (qs : Q ⊆ A ∩ K) (qn : Q.card = t-s)
    (b : B ∈ F) (bq : Disjoint B Q) : θ ≤ ((A ∩ B) \ K).card := by
  obtain ⟨W,ws,wn⟩ := select (X := K \ A)
    (show θ ≤ (K \ A).card by
      have := card_sdiff_add_card_inter K A
      rw [inter_comm K A] at this
      omega)
  obtain ⟨U,us,un⟩ := select (X := (A ∩ K) \ Q)
    (show t-θ ≤ ((A ∩ K) \ Q).card by rw [card_sdiff_of_subset qs]; omega)
  obtain ⟨C,c,cu⟩ := L.avoid (W ∪ U) (by have := card_union_le W U; omega)
  have subU := Subset.trans us sdiff_subset
  have qu : Disjoint Q U := by
    simp only [disjoint_left,subset_iff,mem_sdiff] at us ⊢
    grind
  have hc' := fan L hit k a ha ht hc hb ws wn subU un c cu
  have common := hot L hit k a c b hc'
  have inside := innerBound K A C B U Q subU qs qu.symm
    (cu.mono_right subset_union_right) bq
  have split := card_sdiff_add_card_inter (A ∩ C ∩ B) K
  have le : ((A ∩ C ∩ B) \ K).card ≤ ((A ∩ B) \ K).card := by
    apply card_le_card
    simp only [subset_iff,mem_sdiff,mem_inter];grind
  omega

private theorem finishPair (L : Local F r t) (hit : ∀ X ∈ F, h ≤ (X ∩ K).card)
    (k : r+3+K.card ≤ 4*h+θ) (a : A ∈ F) (ha : (A ∩ K).card = h)
    (ht : θ ≤ t) (hc : 2*t ≤ h+2*θ) (hb : 3*θ+h ≤ 3*t)
    (bigK : h+t ≤ K.card) {s : ℕ} (st : s ≤ t) (_ht' : t ≤ h)
    (fit : 2*t ≤ h+θ+s) (small : 2*θ+h+s ≤ 3*t)
    (b : B ∈ F) (c : C ∈ F) (size : (B ∩ C).card = t+s)
    (side : 2*(B ∩ (A ∩ K)).card ≤ h + ((B ∩ C) ∩ (A ∩ K)).card) : False := by
  obtain ⟨R,rs,rn,rmiss⟩ := prefer (inter_subset_left (s₁ := B ∩ C) (s₂ := A ∩ K))
    (show s ≤ (B ∩ C).card by omega)
  obtain ⟨Q,qs,qn,qmiss⟩ := prefer
    (Subset.trans (sdiff_subset (s := B ∩ (A ∩ K)) (t := R)) inter_subset_right)
    (show t-s ≤ (A ∩ K).card by omega)
  obtain ⟨D,d,u⟩ := L.avoid (R ∪ Q) (by have := card_union_le R Q; omega)
  have bd := propagate L hit k a ha ht hc hb bigK st fit small qs qn d
    (u.mono_right subset_union_right)
  have tri := hot L hit k a d b bd
  have inside : (A ∩ D ∩ B ∩ K).card ≤ (((B ∩ (A ∩ K)) \ R) \ Q).card := by
    apply card_le_card
    simp only [disjoint_left,mem_union] at u
    simp only [subset_iff,mem_sdiff,mem_inter];grind
  have qbound : ((B ∩ C) ∩ (A ∩ K)).card ≤ (B ∩ C).card :=
    card_le_card inter_subset_left
  have sub : ((B ∩ C) ∩ (A ∩ K)) ∩ R ⊆ (B ∩ (A ∩ K)) ∩ R := by
    simp only [subset_iff,mem_inter];grind
  have le := card_le_card sub
  have rem := card_sdiff_add_card_inter ((B ∩ C) ∩ (A ∩ K)) R
  have rem' := card_sdiff_add_card_inter (B ∩ (A ∩ K)) R
  have cut : (A ∩ D ∩ B ∩ K).card + θ ≤ t := by omega
  have ext : ((A ∩ D ∩ B) \ K).card ≤ ((B ∩ D) \ K).card := by
    apply card_le_card
    simp only [subset_iff,mem_inter,mem_sdiff];grind
  have split := card_sdiff_add_card_inter (A ∩ D ∩ B) K
  have large : θ ≤ ((B ∩ D) \ K).card := by omega
  have contra := hot L hit k b d c large
  have bound : (B ∩ D ∩ C).card ≤ ((B ∩ C) \ R).card := by
    apply card_le_card
    simp only [disjoint_left,mem_union] at u
    simp only [subset_iff,mem_sdiff,mem_inter];grind
  rw [card_sdiff_of_subset rs] at bound
  omega

/-- Lemma 3 in natural-number form, allowing any threshold at least r+3+k-4h
that satisfies the cuts. The input pair has size t+s. -/
theorem core (L : Local F r t) (hit : ∀ X ∈ F, h ≤ (X ∩ K).card)
    (k : r+3+K.card ≤ 4*h+θ) (a : A ∈ F) (ha : (A ∩ K).card = h)
    (ht : θ ≤ t) (hc : 2*t ≤ h+2*θ) (hb : 3*θ+h ≤ 3*t)
    (bigK : h+t ≤ K.card) {s : ℕ} (st : s ≤ t) (ht' : t ≤ h)
    (fit : 2*t ≤ h+θ+s) (small : 2*θ+h+s ≤ 3*t)
    (b : B ∈ F) (c : C ∈ F) (size : (B ∩ C).card = t+s) : False := by
  have d := card_union_add_card_inter (B ∩ (A ∩ K)) (C ∩ (A ∩ K))
  have sub : (B ∩ (A ∩ K)) ∪ (C ∩ (A ∩ K)) ⊆ A ∩ K :=
    union_subset inter_subset_right inter_subset_right
  have e : (B ∩ (A ∩ K)) ∩ (C ∩ (A ∩ K)) = (B ∩ C) ∩ (A ∩ K) := by
    ext x; simp only [mem_inter];grind
  rw [e] at d
  have := card_le_card sub
  by_cases side : 2*(B ∩ (A ∩ K)).card ≤ h + ((B ∩ C) ∩ (A ∩ K)).card
  · exact finishPair L hit k a ha ht hc hb bigK st ht' fit small b c size side
  · apply finishPair L hit k a ha ht hc hb bigK st ht' fit small c b
    · rwa [inter_comm C B]
    · rw [inter_comm C B]; omega

/-- The span formulation of the local hypothesis. -/
structure Instance (F : Finset (Finset α)) (r t : ℕ) : Prop where
  size : ∀ X ∈ F, X.card = r
  avoid : ∀ S : Finset α, S.card ≤ t → ∃ X ∈ F, Disjoint X S
  span : ∀ S : Finset α, S.card + 3 ≤ 3*r →
    ∃ x, ∀ X ∈ F, X ⊆ S → x ∈ X

theorem toLocal (I : Instance F r t) : Local F r t := by
  refine ⟨I.size,I.avoid,?_⟩
  intro A a B b C c D d h0
  by_contra! h
  obtain ⟨x,hx⟩ := I.span (A ∪ B ∪ C ∪ D) (by omega)
  have ax := hx A a (by simp only [subset_iff,mem_union];grind)
  have bx := hx B b (by simp only [subset_iff,mem_union];grind)
  have cx := hx C c (by simp only [subset_iff,mem_union];grind)
  have dx := hx D d subset_union_right
  have xx : x ∈ A ∩ B ∩ C ∩ D := by simp [ax,bx,cx,dx]
  rw [h0] at xx
  simp at xx

private theorem meets (I : Instance F r t) (r3 : 3 ≤ r) (a : A ∈ F) (b : B ∈ F) :
    1 ≤ (A ∩ B).card := by
  obtain ⟨x,hx⟩ := I.span (A ∪ B) (by
    have := card_union_le A B
    have := I.size A a
    have := I.size B b
    omega)
  exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx A a subset_union_left,hx B b subset_union_right⟩⟩

private theorem pairLarge (I : Instance F r t) (r3 : 3 ≤ r) (a : A ∈ F) (b : B ∈ F) :
    t < (A ∩ B).card := by
  by_contra! sm
  obtain ⟨C,c,d⟩ := I.avoid (A ∩ B) sm
  have u := card_union_add_card_inter A B
  have v := card_union_add_card_inter (A ∪ B) C
  have w := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have eq : (A ∩ C) ∪ (B ∩ C) = (A ∪ B) ∩ C := by
    ext x; simp only [mem_union,mem_inter];grind
  have dj : Disjoint (A ∩ C) (B ∩ C) := by
    simp only [disjoint_left,mem_inter] at d ⊢
    grind
  have sizes := card_union_of_disjoint dj
  rw [eq] at sizes
  have := I.size A a
  have := I.size B b
  have := I.size C c
  have := meets I r3 a b
  have := meets I r3 a c
  have := meets I r3 b c
  obtain ⟨x,hx⟩ := I.span (A ∪ B ∪ C) (by omega)
  exact disjoint_left.mp d (hx C c subset_union_right)
    (mem_inter.mpr ⟨hx A a (Subset.trans subset_union_left subset_union_left),
      hx B b (Subset.trans subset_union_right subset_union_left)⟩)

private theorem addEdge (I : Instance F r t)
    (a : A ∈ F) (b : B ∈ F) (c : C ∈ F)
    (minpair : ∀ X ∈ F, ∀ Y ∈ F, (A ∩ B).card ≤ (X ∩ Y).card)
    {U T : Finset α} (hu : A ∪ B ⊆ U) (sub : T ⊆ A ∩ B) (tn : T.card = t)
    (ds : Disjoint C T) :
    (U ∪ C).card + (A ∩ B).card + t ≤ U.card + r := by
  have sub' : C ∩ (A ∩ B) ⊆ (A ∩ B) \ T := by
    simp only [disjoint_left,subset_iff,mem_sdiff,mem_inter] at ds ⊢; grind
  have cut := card_le_card sub'
  rw [card_sdiff_of_subset sub] at cut
  have p := card_le_card sub
  have s : (C ∩ A) ∪ (C ∩ B) ⊆ U ∩ C := by
    simp only [subset_iff,mem_inter,mem_union] at hu ⊢;grind
  have i : (C ∩ A) ∩ (C ∩ B) = C ∩ (A ∩ B) := by
    ext x; simp only [mem_inter];grind
  have q := card_union_add_card_inter (C ∩ A) (C ∩ B)
  rw [i] at q
  have := card_le_card s
  have := minpair C c A a
  have := minpair C c B b
  have := card_union_add_card_inter U C
  have := I.size C c
  omega

private theorem iter (I : Instance F r t) (a : A ∈ F) (b : B ∈ F)
    (minpair : ∀ X ∈ F, ∀ Y ∈ F, (A ∩ B).card ≤ (X ∩ Y).card)
    (ht : t < (A ∩ B).card) (j : ℕ) :
    ∃ U P : Finset α, A ∪ B ⊆ U ∧ P ⊆ A ∩ B ∧
      U.card + (A ∩ B).card + j * ((A ∩ B).card + t) ≤ 2*r+j*r ∧
      P.card ≤ (A ∩ B).card - j*t ∧
      ∀ x, (∀ X ∈ F, X ⊆ U → x ∈ X) → x ∈ P := by
  induction j with
  | zero =>
    refine ⟨A ∪ B, A ∩ B, Subset.rfl, Subset.rfl, ?_, by simp, ?_⟩
    · have := card_union_add_card_inter A B
      have := I.size A a
      have := I.size B b
      simp only [Nat.zero_mul];omega
    · intro x hx
      exact mem_inter.mpr ⟨hx A a subset_union_left,hx B b subset_union_right⟩
  | succ j ih =>
    obtain ⟨U,P,hu,hp,sz,szp,keep⟩ := ih
    obtain ⟨T,ts,tn,tm⟩ := prefer hp ht.le
    obtain ⟨C,c,d⟩ := I.avoid T tn.le
    have grow := addEdge I a b c minpair hu ts tn d
    refine ⟨U ∪ C,P \ T,Subset.trans hu subset_union_left,Subset.trans sdiff_subset hp,?_,?_,?_⟩
    · simp only [Nat.succ_mul];omega
    · rw [Nat.succ_mul];omega
    · intro x hx
      have xP := keep x (fun X hX sub => hx X hX (Subset.trans sub subset_union_left))
      exact mem_sdiff.mpr ⟨xP,disjoint_left.mp d (hx C c subset_union_right)⟩

theorem minimumPair (I : Instance F r t) (r3 : 3 ≤ r) (regime : 2*r ≤ 11*t+1)
    (a : A ∈ F) (b : B ∈ F)
    (minpair : ∀ X ∈ F, ∀ Y ∈ F, (A ∩ B).card ≤ (X ∩ Y).card) :
    t < (A ∩ B).card ∧ 3*(A ∩ B).card+2*t ≤ r+2 := by
  have large := pairLarge I r3 a b
  have aux (j : ℕ) (upper : (A ∩ B).card ≤ j*t) :
      3*r + (A ∩ B).card + j * ((A ∩ B).card+t) ≤ 2*r+j*r+2 := by
    obtain ⟨U,P,_,_,sz,szp,keep⟩ := iter I a b minpair large j
    by_contra! h
    obtain ⟨x,hx⟩ := I.span U (by omega)
    have pos := card_pos.mpr (show P.Nonempty from ⟨x, keep x hx⟩)
    omega
  have := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
  have := I.size A a
  have a6 := aux 6
  have a5 := aux 5
  have a4 := aux 4
  have a3 := aux 3
  have a2 := aux 2
  exact ⟨large, by omega⟩

private theorem least {p : ℕ → Prop} (e : ∃ n, p n) :
    ∃ n, p n ∧ ∀ k, p k → n ≤ k := by
  classical
  exact ⟨Nat.find e,Nat.find_spec e,fun _ h => Nat.find_min' e h⟩

private theorem closeByTrace (I : Instance F r t) (r3 : 3 ≤ r)
    (regime : 2*r ≤ 11*t+1) (K : Finset α)
    (lower : ∀ X ∈ F, t ≤ (X ∩ K).card)
    (pos : 0 < t)
    (test : ∀ h s θ : ℕ,
      (∃ X ∈ F, (X ∩ K).card = h) → 0 < s → 5*t+3*s ≤ r+2 →
      h+t ≤ K.card → 0 < θ → 4*h+θ = r+3+K.card →
      2*t ≤ h+2*θ ∧ 3*θ+h ≤ 3*t ∧ 2*θ+h+s ≤ 3*t) : False := by
  obtain ⟨X,x,_⟩ := I.avoid ∅ (by simp)
  obtain ⟨m,⟨B,b,C,c,eq⟩,lo⟩ := least
    (p := fun m => ∃ B ∈ F, ∃ C ∈ F, (B ∩ C).card = m)
    ⟨_,X,x,X,x,rfl⟩
  have minPair : ∀ U ∈ F, ∀ V ∈ F, (B ∩ C).card ≤ (U ∩ V).card := by
    intro U u V v
    rw [eq]; exact lo _ ⟨U,u,V,v,rfl⟩
  obtain ⟨large,ineq⟩ := minimumPair I r3 regime b c minPair
  let s := m-t
  have sz : (B ∩ C).card = t+s := by dsimp [s]; omega
  have st : s ≤ t := by omega
  obtain ⟨h,⟨A,a,ha⟩,la⟩ := least
    (p := fun h => ∃ A ∈ F, (A ∩ K).card = h) ⟨_,X,x,rfl⟩
  have hit : ∀ Y ∈ F, h ≤ (Y ∩ K).card := fun Y y => la _ ⟨Y,y,rfl⟩
  have ht := lower A a
  have kt : h+t ≤ K.card := by
    obtain ⟨T,ts,tn⟩ := select (X := K)
      (le_trans ht (card_le_card inter_subset_right))
    obtain ⟨Y,y,dis⟩ := I.avoid T tn.le
    have sub : Y ∩ K ⊆ K \ T := by
      simp only [disjoint_left,subset_iff,mem_sdiff,mem_inter] at dis ⊢
      grind
    have bound := card_le_card sub
    rw [card_sdiff_of_subset ts] at bound
    have := hit Y y
    have := card_le_card ts
    omega
  by_cases case0 : r+3+K.card ≤ 4*h
  · obtain ⟨T,ts,tn⟩ := select large.le
    obtain ⟨Y,y,dis⟩ := I.avoid T tn.le
    have high := hot (θ := 0) (toLocal I) hit (by omega) b c y (Nat.zero_le _)
    have sub : B ∩ C ∩ Y ⊆ (B ∩ C) \ T := by
      simp only [disjoint_left,subset_iff,mem_sdiff,mem_inter] at dis ⊢
      grind
    have bound := card_le_card sub
    rw [card_sdiff_of_subset ts] at bound
    omega
  let θ := r+3+K.card-4*h
  obtain ⟨u,v,w⟩ := test h s θ ⟨A,a,ha⟩ (by omega) (by omega) kt
    (by dsimp [θ];omega) (by dsimp [θ];omega)
  exact core (toLocal I) hit (by dsimp [θ];omega) a ha (by omega) u v kt st
    (by omega) (by dsimp [θ];omega) w b c sz

/-- Theorem 2. Finite, uniform, locally intersecting families with a dense core. -/
theorem denseCore (I : Instance F r t) (r3 : 3 ≤ r) (pos : 0 < t)
    (K : Finset α) (dense : ∀ X ∈ F, K.card+3*t+2 ≤ 3*(X ∩ K).card) :
    16*t ≤ 3*r := by
  by_contra! hr
  apply closeByTrace I r3 (by omega) K (fun X x => by have := dense X x; omega) pos
  intro h s θ e hs minimal hk hθ kd
  obtain ⟨X,x,hx⟩ := e
  have := dense X x
  omega

/-- Endgame of Theorem 1. This includes the numerical inference from the
8550 z bound. Existence of K in the unrestricted case is a written proof. -/
theorem nearCore (I : Instance F r t) (r3 : 3 ≤ r) (pos : 0 < t) (K : Finset α)
    (k : K.card = 3*t) (z : ℕ) (rz : r+2 = 5*t+z) (zt : 100000*z ≤ t)
    (dense : ∀ X ∈ F, 2*t ≤ (X ∩ K).card + 8550*z) : False := by
  apply closeByTrace I r3 (by omega) K (fun X x => by have := dense X x; omega) pos
  intro h s θ e hs minimal hk hθ kd
  obtain ⟨X,x,hx⟩ := e
  have := dense X x
  omega

end Local616
