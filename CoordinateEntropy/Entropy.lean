import CoordinateEntropy.Index

/-!
Count nonempty observed blocks with the same projected coset at each tick.
The logarithmic identity is for the equiprobable support. The logarithm is
abstract, requiring only its product law on positive integers.
-/

namespace CoordinateEntropy.Entropy
open Index Index.GroupLaws

private theorem transfer {A B : Type} {n : Nat} (f : A → B)
    (inj : ∀ {x y}, f x = f y → x = y) (onto : ∀ y, ∃ x, f x = y)
    (h : HasSize A n) : HasSize B n := by
  obtain ⟨l,hl,el,he⟩ := h
  refine ⟨l.map f,List.Pairwise.map f (fun _ _ hne hx => hne (inj hx)) hl,
    ?_,by rw [List.length_map,he]⟩
  intro y
  obtain ⟨x,rfl⟩ := onto y
  exact List.mem_map.mpr ⟨x,el x,rfl⟩

theorem words {A : Type} {b : Nat} (h : HasSize A b) (n : Nat) :
    HasSize (Fin n → A) (b ^ n) := by
  induction n with
  | zero =>
    let e : Fin 0 → A := fun i => Fin.elim0 i
    refine ⟨[e],by simp,?_,by simp⟩
    exact fun w => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    let f : A × (Fin n → A) → Fin (n+1) → A :=
      fun x i => Fin.cases (motive := fun _ => A) x.1 x.2 i
    rw [Nat.pow_succ, Nat.mul_comm]
    apply transfer f _ _ (size_product h ih)
    · intro x y he
      apply Prod.ext
      · simpa [f] using congrFun he 0
      · apply funext
        intro i
        simpa [f] using congrFun he i.succ
    · intro w
      refine ⟨(w 0, fun i => w i.succ), funext ?_⟩
      intro i
      cases i using Fin.cases <;> simp [f]

variable {X Y : Type} [GroupLaws X] [GroupLaws Y] (H : Subgroup X Y)

/-- Visible symbols with zero projected class. -/
abbrev Fresh := { x : X // ∃ y, H.mem x y }

def label (x : X) : H.Projected := Quotient.mk H.projRel x

private noncomputable def rep (q : H.Projected) : X :=
  Classical.choose (Quotient.exists_rep q)

private theorem rep_label (q : H.Projected) : label H (rep H q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

noncomputable def emit (q : H.Projected) (a : Fresh H) : X := a.val + rep H q

theorem label_emit (q : H.Projected) (a : Fresh H) : label H (emit H q a) = q := by
  calc
    _ = label H (rep H q) := by
      apply Quotient.sound (s := H.projRel)
      change ∃ y, H.mem ((a.val + rep H q) + -rep H q) y
      rw [assoc, add_neg, add_zero]
      exact a.property
    _ = _ := rep_label H q

theorem emit_injective (q : H.Projected) {a b : Fresh H}
    (h : emit H q a = emit H q b) : a = b := by
  have he := congrArg (fun x => x + -rep H q) h
  exact Subtype.ext (by simpa only [emit, assoc, add_neg, add_zero] using he)

theorem emit_onto (q : H.Projected) (x : X) (h : label H x = q) :
    ∃ a : Fresh H, emit H q a = x := by
  have hr : ∃ y, H.mem (x + -rep H q) y :=
    Quotient.exact (s := H.projRel) (h.trans (rep_label H q).symm)
  exact ⟨⟨_,hr⟩, by change (x + -rep H q) + rep H q = x; rw [assoc, neg_add, add_zero]⟩

/-- Admissibility is tested on the visible word alone. -/
abbrev Block (n : Nat) :=
  { w : Fin n → X // ∀ i j, label H (w i) = label H (w j) }

noncomputable def encode {n : Nat} (a : H.Projected × (Fin n → Fresh H)) : Block H n :=
  ⟨fun i => emit H a.1 (a.2 i), fun i j => (label_emit H _ (a.2 i)).trans (label_emit H _ (a.2 j)).symm⟩

theorem encode_injective {n : Nat} (hn : 0 < n)
    {a b : H.Projected × (Fin n → Fresh H)} (h : encode H a = encode H b) : a = b := by
  obtain ⟨q,u⟩ := a
  obtain ⟨r,v⟩ := b
  have he (i : Fin n) : emit H q (u i) = emit H r (v i) :=
    congrFun (congrArg Subtype.val h) i
  have eq : q = r := by
    simpa only [label_emit] using congrArg (label H) (he ⟨0,hn⟩)
  subst r
  exact Prod.ext rfl (funext fun i => emit_injective H _ (he i))

theorem encode_onto {n : Nat} (hn : 0 < n) (w : Block H n) :
    ∃ a, encode H a = w := by
  let q := label H (w.val ⟨0,hn⟩)
  have pick (i : Fin n) := emit_onto H q (w.val i) (w.property i ⟨0,hn⟩)
  exact ⟨(q,fun i => Classical.choose (pick i)),
    Subtype.ext (funext fun i => Classical.choose_spec (pick i))⟩

theorem block_size {p b n : Nat} (hp : HasSize H.Projected p)
    (hb : HasSize (Fresh H) b) (hn : 0 < n) : HasSize (Block H n) (p * b ^ n) :=
  transfer (encode H) (encode_injective H hn) (encode_onto H hn) (size_product hp (words hb n))

/-- Add one fresh contribution per tick to the initial information. -/
def affine {W : Type} [Add W] (initial rate : W) : Nat → W
  | 0 => initial
  | n+1 => affine initial rate n + rate

private theorem positive {A : Type} {n : Nat} (h : HasSize A n) (a : A) : 0 < n := by
  obtain ⟨l,_,hl,rfl⟩ := h
  exact List.length_pos_of_mem (hl a)

theorem block_entropy {W : Type} [Add W] (bits : Nat → W)
    (mul : ∀ x y, 0 < x → 0 < y → bits (x * y) = bits x + bits y)
    {p b n k : Nat} (hp : HasSize H.Projected p) (hb : HasSize (Fresh H) b)
    (hn : 0 < n) (hk : HasSize (Block H n) k) :
    bits k = affine (bits p) (bits b) n := by
  rw [size_unique hk (block_size H hp hb hn)]
  have bp := positive hb ⟨0,0,H.zero⟩
  have pp := positive hp (label H 0)
  clear hk hn
  induction n with
  | zero => simp [affine]
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, mul _ _ (Nat.mul_pos pp (Nat.pow_pos bp)) bp, ih]
    rfl


/-- The hidden degrees of freedom in one tick once its full coset
and its visible symbol are both given. -/
abbrev Hidden := { y : Y // H.mem 0 y }

/-- All latent outcomes above a visible word: one full class chosen once
and one hidden symbol at each tick. -/
abbrev Lifts {n : Nat} (w : Block H n) :=
  { a : H.Full × (Fin n → Y) //
    ∀ i, Quotient.mk H.fullRel (w.val i, a.2 i) = a.1 }

private theorem complete (q : H.Full) (x : X) (h : label H x = H.project q) :
    ∃ y, Quotient.mk H.fullRel (x,y) = q := by
  induction q using Quotient.inductionOn with
  | _ p =>
    have e : ∃ t, H.mem (x + -p.1) t := Quotient.exact (s := H.projRel) h
    obtain ⟨t,ht⟩ := e
    refine ⟨t + p.2,Quotient.sound (s := H.fullRel) ?_⟩
    change H.mem (x + -p.1) ((t + p.2) + -p.2)
    rwa [assoc, add_neg, add_zero]

/-- Every visible word has exactly the same number of latent outcomes.
Hence uniform sampling of latent outcomes induces uniform visible blocks. -/
theorem lift_size {s c n : Nat} (hs : HasSize H.Section s)
    (hc : HasSize (Hidden H) c) (hn : 0 < n) (w : Block H n) :
    HasSize (Lifts H w) (s * c ^ n) := by
  let u := label H (w.val ⟨0,hn⟩)
  let q := fun r : H.Section => H.join (u,r)
  have ex (r : H.Section) (i : Fin n) := complete H (q r) (w.val i)
    ((w.property i ⟨0,hn⟩).trans (H.project_join (u,r)).symm)
  let a := fun r i => Classical.choose (ex r i)
  have ha (r i) : Quotient.mk H.fullRel (w.val i, a r i) = q r :=
    Classical.choose_spec (ex r i)
  let f : H.Section × (Fin n → Hidden H) → Lifts H w := fun p =>
    ⟨(q p.1, fun i => (p.2 i).val + a p.1 i), by
      intro i
      refine Eq.trans ?_ (ha p.1 i)
      apply Quotient.sound (s := H.fullRel)
      change H.mem (w.val i + -w.val i) (((p.2 i).val + a p.1 i) + -a p.1 i)
      rw [add_neg, assoc, add_neg, add_zero]
      exact (p.2 i).property⟩
  apply transfer f _ _ (size_product hs (words hc n))
  · rintro ⟨r,z⟩ ⟨r',z'⟩ he
    have eq : q r = q r' := congrArg (fun x => x.val.1) he
    have er : r = r' := congrArg Prod.snd (H.join_injective eq)
    subst r'
    refine Prod.ext rfl ?_
    apply funext
    intro i
    have e : (z i).val + a r i = (z' i).val + a r i :=
      congrArg (fun x => x.val.2 i) he
    apply Subtype.ext
    simpa only [assoc,add_neg,add_zero] using congrArg (fun y => y + -a r i) e
  · rintro ⟨⟨k,y⟩,h⟩
    change ∀ i, Quotient.mk H.fullRel (w.val i,y i) = k at h
    let r := (H.split k).2
    have eq : q r = k := by
      have e : u = H.project k := congrArg H.project (h ⟨0,hn⟩)
      change H.join (u,(H.split k).2) = k
      rw [e, ← H.split_fst, H.join_split]
    have hm (i : Fin n) : H.mem 0 (y i + -a r i) := by
      have rel : H.mem (w.val i + -w.val i) (y i + -a r i) :=
        Quotient.exact (s := H.fullRel) ((h i).trans ((ha r i).trans eq).symm)
      rwa [add_neg] at rel
    refine ⟨(r,fun i => ⟨_,hm i⟩), Subtype.ext (Prod.ext eq (funext ?_))⟩
    intro i
    change (y i + -a r i) + a r i = y i
    rw [assoc, neg_add, add_zero]

end CoordinateEntropy.Entropy
