import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_14588

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace ForestCore

open PEqualNP.CircuitLowerBounds

abbrev Sig := BitVec 512

def zero : Sig := 0

def one : Sig := BitVec.allOnes 512

def neg (a : Sig) : Sig := ~~~a

def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b

def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one

def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)

def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d

theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))

theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]

theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)

theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩

theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩

theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val

private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]

private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp

private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]

private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]

theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a

theorem nrm_false (a : Sig) : nrm false a = a := rfl

theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]

theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]

theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]

theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']

theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])

theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h

def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b

theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]

theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v

def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this

theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)

theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl

private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))

theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r

def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank

theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl

theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩

theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))

theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _

theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩

theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩

theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]

theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]

theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h

theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩

theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩

theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl

theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 512

def observe (a : Sig) : Wire Row := fun r => bit r a

def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem restoreInput {α : Type} [DecidableEq α] (U : Finset α) (a : α) :
    (if a ∈ U then insert a (U.erase a) else U.erase a) = U := by
  by_cases ha : a ∈ U
  · rw [if_pos ha, Finset.insert_erase ha]
  · rw [if_neg ha, Finset.erase_eq_of_notMem ha]

theorem restoreInputs {α : Type} [DecidableEq α] (U : Finset α) (a b : α) (hab : a ≠ b) :
    let s := (U.erase a).erase b
    let t := if b ∈ U then insert b s else s
    (if a ∈ U then insert a t else t) = U := by
  have member : b ∈ U.erase a ↔ b ∈ U := by
    rw [Finset.mem_erase]
    exact ⟨And.right, fun h => ⟨Ne.symm hab, h⟩⟩
  have inner : (if b ∈ U then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U.erase a := by
    by_cases hb : b ∈ U
    · rw [if_pos hb, Finset.insert_erase (member.mpr hb)]
    · rw [if_neg hb, Finset.erase_eq_of_notMem (fun h => hb (member.mp h))]
  dsimp only
  rw [inner]
  exact restoreInput U a

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      simpa only [ka, kb, decide_eq_true_eq] using restoreInputs U a b hab
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)

theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]

theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [(((((((((((((((2863311530 * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530) * 4294967296 + 2863311530),(((((((((((((((3435973836 * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836) * 4294967296 + 3435973836),(((((((((((((((4042322160 * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160) * 4294967296 + 4042322160),(((((((((((((((4278255360 * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360) * 4294967296 + 4278255360),(((((((((((((((4294901760 * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760) * 4294967296 + 4294901760),(((((((((((((((4294967295 * 4294967296 + 0) * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 4294967295) * 4294967296 + 0),(((((((((((((((4294967295 * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 0),(((((((((((((((4294967295 * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0),(((((((((((((((4294967295 * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0)]

def graph : Sig := (((((((((((((((4294967295 * 4294967296 + 4294967038) * 4294967296 + 4294901758) * 4294967296 + 4277857792) * 4294967296 + 4294967295) * 4294967296 + 4294967038) * 4294967296 + 4294901758) * 4294967296 + 4277857792) * 4294967296 + 4294967295) * 4294967296 + 4294967038) * 4294967296 + 4294901758) * 4294967296 + 4277857792) * 4294967296 + 4294967295) * 4294967296 + 4294967038) * 4294967296 + 4294901758) * 4294967296 + 4277857792)

theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a

theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _

theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r

theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he

theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)

theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]

theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, Finset.erase_insert_eq_erase,
        Finset.erase_insert_of_ne (Ne.symm hab), Finset.erase_insert_eq_erase]
      simpa only [ka, kb, decide_eq_true_eq] using restoreInputs U a b hab
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d

def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig

def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2

def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))

theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h

def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d

theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

abbrev Move := Sig × Sig × Row

def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩

def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)

def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r

def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)

def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r

def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a

theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)

theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w

theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)

theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)

theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1

theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩

def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none

def vars (m : Nat) := (selected m).map Prod.snd

def typeWord (t : Nat) : Sig := bin (t/81) (inputs.getD (t/9 % 9) zero) (inputs.getD (t % 9) zero)

def varsX (m : Nat) : List Sig := if m<512 then vars m else vars m ++ [typeWord (m/512-1)]

def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero

def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6)

def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1

def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1

def cube6 : Nat → Nat
  | 0 => ((((((((((((((1 * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 0) * 4294967296 + 1)
  | 1 => ((((((((((((1 * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 1)
  | 2 => ((((((((((1 * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 0) * 4294967296 + 1)
  | 3 => ((((((((1 * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 1)
  | 4 => ((((((1 * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 0) * 4294967296 + 1)
  | 5 => ((((1 * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 1)
  | 6 => 0x10000000000000001
  | _ => 0x1

def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)

def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none

def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def supportPairs (t : Nat) (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := if t/81==2 && i==t/9 % 9 then 1 <<< (t % 9) else if t/81==2 && i==t % 9 then 1 <<< (t/9 % 9) else 0
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def properB (T : Sig) := T != zero && T != one

theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h

abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat

def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))

def chartGoal (m : Nat) : Sig := graphGoal m

def rawMask (m : Nat) (c : ColumnInfo) : Nat := m % 512+512*(c.1/512)

def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (varsX free) (varsX q) (graphGoal q) xs &&
       decide (L ≤ prior q+count))

theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)

def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (graphGoal old) && plainWord (graphGoal old) && (varsX old).all plainWord) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (varsX old) (graphGoal old) (varsX rep) (graphGoal rep)

theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (graphGoal rep) L) : Lower u (varsX old) (graphGoal old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (proper_of _ ok.1.2) h

def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0

theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2) (q : Nat) :
    Lower u (varsX q) (graphGoal q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he

abbrev BoundPool := Sig × Nat × Nat × List Sig

def BoundPool.domain (c : BoundPool) : Sig := c.1

def BoundPool.bound (c : BoundPool) : Nat := c.2.1

def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1

def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)

theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he

abbrev Bits := BitVec 663

abbrev Signals := Bits × Bits

abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn

theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]

def pairSig (r s : Fin 663 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)

def properPairs (T : Sig) (r s : Fin 663 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false

theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 663 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩

def faithful (r s : Fin 663 → Row) (x : Decor) := x.2 = pairSig r s x.1

def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b

def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]

theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)

theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp

theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)

def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])

theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 663) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])

theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel

theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel

theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel

theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel

theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel

theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel

theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel

theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel

theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel

theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r

theorem asRow_bit (cols : Nat → Bits) (i : Fin 663) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]

def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))

theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction

theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else 0
  (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6)

theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 663) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]

theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 663) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide)]

abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)

def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a

def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl

theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))

theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩

def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693921
  (n*(n+971)) % 2305843009213693921

def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

abbrev CovPair := Cov × Bool

def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)

def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _

theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)

theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))

def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 663 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst

theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 663) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 663 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true

def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]

theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]

def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))

def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]

theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)

theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)

theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p

theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

abbrev Packing := Nat × Nat × Nat × Nat × Nat × Nat × Nat × (Nat → Nat)

def emptyPacking : Packing := (0,0,0,0,0,0,0,fun _ => 0)

def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)

abbrev Forest := Nat × Nat × (Nat → Bits × Bits) × List ColumnInfo × List (List Nat) ×
  (Nat → Packing) × (Nat → Nat → Option (Nat × Nat))

def Forest.mask (g : Forest) : Nat := g.1

def Forest.mode (g : Forest) : Bool := !(g.1.testBit 10)

def Forest.cap (g : Forest) : Nat := g.2.1

def Forest.samples (g : Forest) : Nat → Bits × Bits := g.2.2.1

def Forest.cols (g : Forest) : List ColumnInfo := g.2.2.2.1

def Forest.autos (g : Forest) : List (List Nat) := g.2.2.2.2.1

def Forest.levels (g : Forest) : Nat → Packing := g.2.2.2.2.2.1

def Forest.index (g : Forest) : Nat → Nat → Option (Nat × Nat) := g.2.2.2.2.2.2

def wiresOf (g : Forest) :=
  let ws := rawDecor g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  ws

theorem wires_faithful (g : Forest) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  exact raw_faithful g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)

def targetOf (g : Forest) := chartGoal g.mask

def chartSamples (m : Nat) (v : Nat → Bits) :=
  liftGoal m v

theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 663) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i

theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 663) (hq : chartSamples m q = 0) :
    properPairs (chartGoal m) (asRow p) (asRow q) := by
  intro i
  simp only [chart_bit,hp,hq,BitVec.getLsbD_allOnes,i.isLt,decide_true,BitVec.getLsbD_zero]
  simp

def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws

theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)

def prefixWidth (d : Nat) := 10*(d-1)

def denseRowWidth (d flags : Nat) := flags % 16 + (if d=0 then 0 else 10) + flags/16

def denseRowStart (d raw dict : Nat) :=
  (dict % 65536)*prefixWidth d + (dict/65536)*(raw+d)

def forestRecord (tab : Packing) (raw i : Nat) : Nat :=
  let (_,d,_,dict,flags,_,marker,word) := tab
  let width := 10*d+raw+d
  if marker<1024 then packedAt word (i*width) width else
    let off := denseRowStart d raw dict+i*denseRowWidth d flags
    let pre := packedAt word off (flags % 16)
    let lastBits := if d=0 then 0 else 10
    let last := packedAt word (off+flags % 16) lastBits
    let mask := packedAt word (off+flags % 16+lastBits) (flags/16)
    let base := (dict % 65536)*prefixWidth d
    packedAt word (pre*prefixWidth d) (prefixWidth d) |||
      (last <<< prefixWidth d) ||| (packedAt word (base+mask*(raw+d)) (raw+d) <<< (10*d))

def storedDepth (_g : Forest) (depth : Nat) := depth

def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := forestRecord (g.levels k) raw.length i
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)

def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)

def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more

def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (g.cols[idx]?).bind fun ci =>
    materialize g.mode (varsX (rawMask g.mask ci)) (chosenSteps bank ops paid d) (subcube ci.1 ci.2.1) ci.2.2.2.2

theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool g.mode (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : g.cols[i]? with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (List.mem_of_getElem? e)

def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)

def forceDatum {α : Type} : Nat → (Nat → α) → α
  | 0, next => next 0
  | n+1, next => next (n+1)

def readSortedHints (data : Nat → Nat) (dict cw d gapBits : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | left+1,st,first =>
    forceDatum st fun pos => forceDatum first fun base =>
    forceDatum (packedAt data pos 32) fun head =>
    forceDatum (Nat.log2 (head ^^^ (head+1))) fun ones =>
    forceDatum (base+(ones <<< gapBits)+packedAt data (pos+ones+1) gapBits) fun key =>
    forceDatum (packedAt data (dict+key*(cw+d)) (cw+d)) fun pair =>
      (pair &&& ((1 <<< cw)-1),pair >>> cw) ::
        readSortedHints data dict cw d gapBits left (pos+ones+1+gapBits) (key+1)

def promoteHints {α : Type} (a b : Nat) (xs : List α) : List α :=
  let rec collect : List α → Nat → List α → List α → List α → List α
    | [],_,first,second,other => first ++ second ++ other.reverse
    | x::tail,i,first,second,other =>
      if i=a then collect tail (i+1) [x] second other
      else if i=b then collect tail (i+1) first [x] other
      else collect tail (i+1) first second (x::other)
  collect xs 0 [] [] []

def forestHints (tab : Packing) (raw i : Nat) : List (Nat × Nat) :=
  let (num,d,cw,dict,flags,ow,marker,data) := tab
  if marker<1024 then
    let start := num*(10*d+raw+d)
    let pos := start+num*ow+packedAt data (start+i*ow) ow
    getPairs data cw d (packedAt data pos 6) (pos+6+marker)
  else
    let off := denseRowStart d raw dict + num*denseRowWidth d flags
    let pairs := off+num*ow
    let priority := decide (4096≤marker)
    let pos := pairs+(marker-(if priority then 4096 else 1024))*(cw+d)+packedAt data (off+i*ow) ow
    let n := packedAt data pos 5
    let gap := packedAt data (pos+5) 3
    if !priority || decide (n≤1) then readSortedHints data pairs cw d gap n (pos+8) 0 else
      let width := (n-1).log2+1
      let a := packedAt data (pos+8) width
      let b := if n=2 then 1-a else packedAt data (pos+8+width) width
      let extra := if n=2 then width else 2*width
      let xs := readSortedHints data pairs cw d gap n (pos+8+extra) 0
      promoteHints a b xs

def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst

def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).map fun perm => (stateSet g k pair.1).map (movedWord (perm.map swapRows).reverse)

theorem linkedSet_sound (g : Forest) (k : Nat)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (earlier : ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible g.mode (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  · contradiction
  next valid =>
    cases e : g.autos[pair.2]? with
    | none => simp [e] at h
    | some perm =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst out
      exact rotate_excluded (earlier _ (by omega)) _ (names _ (List.mem_of_getElem? e))

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)

theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible g.mode (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact hT (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h

def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n

theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)

theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩

def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true

def graphValid (g : Forest) (prior : Nat → Nat) :=
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 663) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  g.cols.all (fun c => colCheck g.mask c prior) &&
  g.autos.all (fun p => autoOK (targetOf g) (p.map swapRows))

theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
      (fun _ => by simpa using ih (by omega))
    exact block_at (rows _ hk) i (by omega) (by omega)

def indexedRoot (g : Forest) (k i : Nat) (ws : List Sig) :=
  decide (i < (g.levels k).1) && sameWords (stateSet g k i) ws

theorem root_index {g top prior k i ws} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1

theorem lower_forest {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha

def Known (u : Bool) (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2

def extendKnown (old : List (Nat × Nat)) (L : Nat) (carries : List (Nat × List Nat)) :=
  carries.map (fun v => (v.1,L)) ++ old

theorem extend_ok {u old L m carries} (previous : Known u old)
    (main : Lower u (varsX m) (graphGoal m) L)
    (ok : carries.all (fun v => carryOK v.1 m v.2) = true) :
    Known u (extendKnown old L carries) := by
  intro e he
  rcases List.mem_append.mp he with hx | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact carry_of (List.all_eq_true.mp ok _ hv) main
  · exact previous e h

theorem baseKnown : Known true [] := by simp [Known]

def g42Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((3914683 * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683), ((((((((((((((((((((7340272 * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880)),
    (0x0, 0x0),
    (((((((((((((((((((((6151645 * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989), ((((((((((((((((((((3840 * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080)),
    (0x0, 0x0),
    (((((((((((((((((((((7270126 * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142), ((((((((((((((((((((61440 * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280)),
    (0x0, 0x0)]

def g42C : List ColumnInfo := []

def g42D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0

def g42L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g42D3)
  | _ => emptyPacking

def g42I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g42 : Forest := ⟨42, 3, fun i => (g42Y[i]?).getD (0,0), g42C, [[]], g42L, g42I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g42P3n0 : block g42 3 0 1 = true := by decide +kernel

theorem g42B3 : block g42 3 0 1 = true := g42P3n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g42T : checkedTables g42 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g42 0 0 0 = true)
  · exact (rfl : block g42 1 0 0 = true)
  · exact (rfl : block g42 2 0 0 = true)
  · exact g42B3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g42G : graphValid g42 (boundsBefore []) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low42 : Lower true (varsX 42) (graphGoal 42) 4 := lower_forest (g:=g42) (i:=0) (hints:=1052720) (before_sound [] baseKnown) g42G g42T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K42 := extendKnown [] 4 [(42,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V42 : Known true K42 := extend_ok (m:=42) baseKnown low42 (by decide +kernel)

def g84Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    (((((((((((((((((((((3914683 * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683), ((((((((((((((((((((7340272 * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880)),
    (0x0, 0x0),
    (((((((((((((((((((((6151645 * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989), ((((((((((((((((((((3840 * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080)),
    (0x0, 0x0),
    (((((((((((((((((((((7270126 * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142), ((((((((((((((((((((61440 * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280))]

def g84C : List ColumnInfo := []

def g84D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0

def g84L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g84D3)
  | _ => emptyPacking

def g84I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g84 : Forest := ⟨84, 3, fun i => (g84Y[i]?).getD (0,0), g84C, [[]], g84L, g84I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g84P3n0 : block g84 3 0 1 = true := by decide +kernel

theorem g84B3 : block g84 3 0 1 = true := g84P3n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g84T : checkedTables g84 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g84 0 0 0 = true)
  · exact (rfl : block g84 1 0 0 = true)
  · exact (rfl : block g84 2 0 0 = true)
  · exact g84B3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g84G : graphValid g84 (boundsBefore K42) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low84 : Lower true (varsX 84) (graphGoal 84) 4 := lower_forest (g:=g84) (i:=0) (hints:=33686528) (before_sound K42 V42) g84G g84T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K84 := extendKnown K42 4 [(84,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V84 : Known true K84 := extend_ok (m:=84) V42 low84 (by decide +kernel)

def g98Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((3914683 * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683), ((((((((((((((((((((7340272 * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880)),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    (((((((((((((((((((((6151645 * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989), ((((((((((((((((((((3840 * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080)),
    (((((((((((((((((((((7270126 * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142), ((((((((((((((((((((61440 * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280))]

def g98C : List ColumnInfo := []

def g98D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0

def g98L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g98D3)
  | _ => emptyPacking

def g98I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g98 : Forest := ⟨98, 3, fun i => (g98Y[i]?).getD (0,0), g98C, [[]], g98L, g98I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g98P3n0 : block g98 3 0 1 = true := by decide +kernel

theorem g98B3 : block g98 3 0 1 = true := g98P3n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g98T : checkedTables g98 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g98 0 0 0 = true)
  · exact (rfl : block g98 1 0 0 = true)
  · exact (rfl : block g98 2 0 0 = true)
  · exact g98B3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g98G : graphValid g98 (boundsBefore K84) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low98 : Lower true (varsX 98) (graphGoal 98) 4 := lower_forest (g:=g98) (i:=0) (hints:=17825872) (before_sound K84 V84) g98G g98T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K98 := extendKnown K84 4 [(98,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V98 : Known true K98 := extend_ok (m:=98) V84 low98 (by decide +kernel)

def g100Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    (((((((((((((((((((((3914683 * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683) * 4294967296 + 3149642683), ((((((((((((((((((((7340272 * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880) * 4294967296 + 15728880)),
    (0x0, 0x0),
    (0x0, 0x0),
    (((((((((((((((((((((6151645 * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989) * 4294967296 + 3722304989), ((((((((((((((((((((3840 * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080) * 4294967296 + 251662080)),
    (((((((((((((((((((((7270126 * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142) * 4294967296 + 4008636142), ((((((((((((((((((((61440 * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280) * 4294967296 + 4026593280))]

def g100C : List ColumnInfo := []

def g100D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0

def g100L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g100D3)
  | _ => emptyPacking

def g100I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g100 : Forest := ⟨100, 3, fun i => (g100Y[i]?).getD (0,0), g100C, [[]], g100L, g100I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g100P3n0 : block g100 3 0 1 = true := by decide +kernel

theorem g100B3 : block g100 3 0 1 = true := g100P3n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g100T : checkedTables g100 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g100 0 0 0 = true)
  · exact (rfl : block g100 1 0 0 = true)
  · exact (rfl : block g100 2 0 0 = true)
  · exact g100B3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g100G : graphValid g100 (boundsBefore K98) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low100 : Lower true (varsX 100) (graphGoal 100) 4 := lower_forest (g:=g100) (i:=0) (hints:=35652864) (before_sound K98 V98) g100G g100T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K100 := extendKnown K98 4 [(100,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V100 : Known true K100 := extend_ok (m:=100) V98 low100 (by decide +kernel)

def g46Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((3102635 * 4294967296 + 3588945274) * 4294967296 + 3177099095) * 4294967296 + 2882923253) * 4294967296 + 2059230895) * 4294967296 + 1470879210) * 4294967296 + 4118461790) * 4294967296 + 2941758421) * 4294967296 + 3941956285) * 4294967296 + 1588549547) * 4294967296 + 3588945274) * 4294967296 + 3177099095) * 4294967296 + 2882923253) * 4294967296 + 2059230895) * 4294967296 + 1470879210) * 4294967296 + 4118461790) * 4294967296 + 2941758421) * 4294967296 + 3941956285) * 4294967296 + 1588549547) * 4294967296 + 3588945274) * 4294967296 + 3177099095), ((((((((((((((((((((8257791 * 4294967296 + 2147483648) * 4294967296 + 133956095) * 4294967296 + 0) * 4294967296 + 267912190) * 4294967296 + 0) * 4294967296 + 535824380) * 4294967296 + 0) * 4294967296 + 1071648760) * 4294967296 + 0) * 4294967296 + 2143297520) * 4294967296 + 0) * 4294967296 + 4286595040) * 4294967296 + 1) * 4294967296 + 4278222784) * 4294967296 + 3) * 4294967296 + 4261478272) * 4294967296 + 7) * 4294967296 + 4227989248) * 4294967296 + 15) * 4294967296 + 4161011200)),
    (((((((((((((((((((((3513037 * 4294967296 + 1723029932) * 4294967296 + 3597350298) * 4294967296 + 3446059865) * 4294967296 + 2899733301) * 4294967296 + 2597152435) * 4294967296 + 1504499307) * 4294967296 + 899337574) * 4294967296 + 3008998614) * 4294967296 + 1798675149) * 4294967296 + 1723029932) * 4294967296 + 3597350298) * 4294967296 + 3446059865) * 4294967296 + 2899733301) * 4294967296 + 2597152435) * 4294967296 + 1504499307) * 4294967296 + 899337574) * 4294967296 + 3008998614) * 4294967296 + 1798675149) * 4294967296 + 1723029932) * 4294967296 + 3597350298), ((((((((((((((((((((8388352 * 4294967296 + 8176) * 4294967296 + 134217216) * 4294967296 + 16352) * 4294967296 + 268434432) * 4294967296 + 32704) * 4294967296 + 536868864) * 4294967296 + 65408) * 4294967296 + 1073737728) * 4294967296 + 130816) * 4294967296 + 2147475456) * 4294967296 + 261632) * 4294967296 + 4294950912) * 4294967296 + 523265) * 4294967296 + 4294934528) * 4294967296 + 1046531) * 4294967296 + 4294901760) * 4294967296 + 2093063) * 4294967296 + 4294836224) * 4294967296 + 4186127) * 4294967296 + 4294705152)),
    (((((((((((((((((((((4711409 * 4294967296 + 4177296959) * 4294967296 + 529516515) * 4294967296 + 4059626622) * 4294967296 + 1059033031) * 4294967296 + 3824285948) * 4294967296 + 2118066063) * 4294967296 + 3353604600) * 4294967296 + 4236132127) * 4294967296 + 2412241905) * 4294967296 + 4177296959) * 4294967296 + 529516515) * 4294967296 + 4059626622) * 4294967296 + 1059033031) * 4294967296 + 3824285948) * 4294967296 + 2118066063) * 4294967296 + 3353604600) * 4294967296 + 4236132127) * 4294967296 + 2412241905) * 4294967296 + 4177296959) * 4294967296 + 529516515), (((((((((((((((((((8191 * 4294967296 + 4160749568) * 4294967296 + 16383) * 4294967296 + 4026531840) * 4294967296 + 32767) * 4294967296 + 3758096384) * 4294967296 + 65535) * 4294967296 + 3221225472) * 4294967296 + 131071) * 4294967296 + 2147483648) * 4294967296 + 262143) * 4294967296 + 0) * 4294967296 + 524286) * 4294967296 + 0) * 4294967296 + 1048572) * 4294967296 + 0) * 4294967296 + 2097144) * 4294967296 + 0) * 4294967296 + 4194288) * 4294967296 + 0)),
    (0x0, 0x0),
    (((((((((((((((((((((7994622 * 4294967296 + 2134876111) * 4294967296 + 3891526140) * 4294967296 + 4269752223) * 4294967296 + 3488084985) * 4294967296 + 4244537151) * 4294967296 + 2681202675) * 4294967296 + 4194107007) * 4294967296 + 1067438055) * 4294967296 + 4093246718) * 4294967296 + 2134876111) * 4294967296 + 3891526140) * 4294967296 + 4269752223) * 4294967296 + 3488084985) * 4294967296 + 4244537151) * 4294967296 + 2681202675) * 4294967296 + 4194107007) * 4294967296 + 1067438055) * 4294967296 + 4093246718) * 4294967296 + 2134876111) * 4294967296 + 3891526140), (((((((((((((((((((4186112 * 4294967296 + 0) * 4294967296 + 8372224) * 4294967296 + 0) * 4294967296 + 16744448) * 4294967296 + 0) * 4294967296 + 33488896) * 4294967296 + 0) * 4294967296 + 66977792) * 4294967296 + 0) * 4294967296 + 133955584) * 4294967296 + 0) * 4294967296 + 267911168) * 4294967296 + 0) * 4294967296 + 535822336) * 4294967296 + 0) * 4294967296 + 1071644672) * 4294967296 + 0) * 4294967296 + 2143289344) * 4294967296 + 0)),
    (0x0, 0x0)]

def g46C : List ColumnInfo := [(4,0,42,0,4)]

def g46D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0

def g46L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g46D4)
  | _ => emptyPacking

def g46I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g46 : Forest := ⟨46, 4, fun i => (g46Y[i]?).getD (0,0), g46C, [[]], g46L, g46I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g46P4n0 : block g46 4 0 1 = true := by decide +kernel

theorem g46B4 : block g46 4 0 1 = true := g46P4n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g46T : checkedTables g46 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g46 0 0 0 = true)
  · exact (rfl : block g46 1 0 0 = true)
  · exact (rfl : block g46 2 0 0 = true)
  · exact (rfl : block g46 3 0 0 = true)
  · exact g46B4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g46G : graphValid g46 (boundsBefore K100) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low46 : Lower true (varsX 46) (graphGoal 46) 5 := lower_forest (g:=g46) (i:=0) (hints:=1054000) (before_sound K100 V100) g46G g46T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K46 := extendKnown K100 5 [(46,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V46 : Known true K46 := extend_ok (m:=46) V100 low46 (by decide +kernel)

def g54Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((3585718 * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638) * 4294967296 + 3065427638), ((((((((((((((((((((65280 * 4294967296 + 65280) * 4294967296 + 4278255360) * 4294967296 + 65280) * 4294967296 + 4278255360) * 4294967296 + 65280) * 4294967296 + 4278255360) * 4294967296 + 65280) * 4294967296 + 4278255360) * 4294967296 + 65280) * 4294967296 + 4278255360) * 4294967296 + 65280) * 4294967296 + 4278255360) * 4294967296 + 65280) * 4294967296 + 4278255360) * 4294967296 + 65280) * 4294967296 + 4278255360) * 4294967296 + 65280) * 4294967296 + 4278255360) * 4294967296 + 65280) * 4294967296 + 4278255360)),
    (((((((((((((((((((((6020059 * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971) * 4294967296 + 3688618971), ((((((((((((((((((((8323072 * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760)),
    (0x0, 0x0),
    (((((((((((((((((((((6546403 * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043), (((((((((((((((((((4278255615 * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0)),
    (((((((((((((((((((((8191228 * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268), (((((((((((((((((((4294901760 * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0)),
    (0x0, 0x0)]

def g54C : List ColumnInfo := []

def g54D3 (j : Nat) : Nat := if j = 0 then 0xf else 0

def g54L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g54D3)
  | _ => emptyPacking

def g54I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g54 : Forest := ⟨54, 3, fun i => (g54Y[i]?).getD (0,0), g54C, [[]], g54L, g54I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g54P3n0 : block g54 3 0 1 = true := by decide +kernel

theorem g54B3 : block g54 3 0 1 = true := g54P3n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g54T : checkedTables g54 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g54 0 0 0 = true)
  · exact (rfl : block g54 1 0 0 = true)
  · exact (rfl : block g54 2 0 0 = true)
  · exact g54B3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g54G : graphValid g54 (boundsBefore K46) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low54 : Lower true (varsX 54) (graphGoal 54) 4 := lower_forest (g:=g54) (i:=0) (hints:=1180752) (before_sound K46 V46) g54G g54T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K54 := extendKnown K46 4 [(54,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V54 : Known true K54 := extend_ok (m:=54) V46 low54 (by decide +kernel)

def g60Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    (((((((((((((((((((((3651511 * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647), ((((((((((((((((((((65280 * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360)),
    (((((((((((((((((((((5954266 * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962), ((((((((((((((((((((8323072 * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760)),
    (((((((((((((((((((((6546403 * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043), (((((((((((((((((((4278255615 * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0)),
    (((((((((((((((((((((8191228 * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268), (((((((((((((((((((4294901760 * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0)),
    (0x0, 0x0)]

def g60C : List ColumnInfo := []

def g60D3 (j : Nat) : Nat := if j = 0 then 0xf else 0

def g60L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g60D3)
  | _ => emptyPacking

def g60I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g60 : Forest := ⟨60, 3, fun i => (g60Y[i]?).getD (0,0), g60C, [[]], g60L, g60I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g60P3n0 : block g60 3 0 1 = true := by decide +kernel

theorem g60B3 : block g60 3 0 1 = true := g60P3n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g60T : checkedTables g60 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g60 0 0 0 = true)
  · exact (rfl : block g60 1 0 0 = true)
  · exact (rfl : block g60 2 0 0 = true)
  · exact g60B3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g60G : graphValid g60 (boundsBefore K54) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low60 : Lower true (varsX 60) (graphGoal 60) 4 := lower_forest (g:=g60) (i:=0) (hints:=2249728) (before_sound K54 V54) g60G g60T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K60 := extendKnown K54 4 [(60,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V60 : Known true K60 := extend_ok (m:=60) V54 low60 (by decide +kernel)

def g78Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((3651511 * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647) * 4294967296 + 3082270647), ((((((((((((((((((((65280 * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360) * 4294967296 + 0) * 4294967296 + 4278255360)),
    (((((((((((((((((((((5954266 * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962) * 4294967296 + 3671775962), ((((((((((((((((((((8323072 * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760)),
    (((((((((((((((((((((6546403 * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043) * 4294967296 + 3823363043), (((((((((((((((((((4278255615 * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0) * 4294967296 + 4278255615) * 4294967296 + 0)),
    (0x0, 0x0),
    (0x0, 0x0),
    (((((((((((((((((((((8191228 * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268), (((((((((((((((((((4294901760 * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0))]

def g78C : List ColumnInfo := []

def g78D3 (j : Nat) : Nat := if j = 0 then 0xf else 0

def g78L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g78D3)
  | _ => emptyPacking

def g78I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g78 : Forest := ⟨78, 3, fun i => (g78Y[i]?).getD (0,0), g78C, [[]], g78L, g78I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g78P3n0 : block g78 3 0 1 = true := by decide +kernel

theorem g78B3 : block g78 3 0 1 = true := g78P3n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g78T : checkedTables g78 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g78 0 0 0 = true)
  · exact (rfl : block g78 1 0 0 = true)
  · exact (rfl : block g78 2 0 0 = true)
  · exact g78B3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g78G : graphValid g78 (boundsBefore K60) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low78 : Lower true (varsX 78) (graphGoal 78) 4 := lower_forest (g:=g78) (i:=0) (hints:=16782896) (before_sound K60 V60) g78G g78T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K78 := extendKnown K60 4 [(78,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V78 : Known true K78 := extend_ok (m:=78) V60 low78 (by decide +kernel)

def g86Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((2971307 * 4294967296 + 1437259114) * 4294967296 + 3042618710) * 4294967296 + 2874518229) * 4294967296 + 1790270125) * 4294967296 + 1454069162) * 4294967296 + 3580540250) * 4294967296 + 2908138325) * 4294967296 + 2866113205) * 4294967296 + 1521309355) * 4294967296 + 1437259114) * 4294967296 + 3042618710) * 4294967296 + 2874518229) * 4294967296 + 1790270125) * 4294967296 + 1454069162) * 4294967296 + 3580540250) * 4294967296 + 2908138325) * 4294967296 + 2866113205) * 4294967296 + 1521309355) * 4294967296 + 1437259114) * 4294967296 + 3042618710), ((((((((((((((((((((8257791 * 4294967296 + 2147491824) * 4294967296 + 133956095) * 4294967296 + 16352) * 4294967296 + 267912190) * 4294967296 + 32704) * 4294967296 + 535824380) * 4294967296 + 65408) * 4294967296 + 1071648760) * 4294967296 + 130816) * 4294967296 + 2143297520) * 4294967296 + 261632) * 4294967296 + 4286595040) * 4294967296 + 523265) * 4294967296 + 4278222784) * 4294967296 + 1046531) * 4294967296 + 4261478272) * 4294967296 + 2093063) * 4294967296 + 4227989248) * 4294967296 + 4186127) * 4294967296 + 4161011200)),
    (((((((((((((((((((((3644365 * 4294967296 + 3874716092) * 4294967296 + 3731830683) * 4294967296 + 3454464889) * 4294967296 + 3168694071) * 4294967296 + 2613962483) * 4294967296 + 2042420847) * 4294967296 + 932957670) * 4294967296 + 4084841694) * 4294967296 + 1865915341) * 4294967296 + 3874716092) * 4294967296 + 3731830683) * 4294967296 + 3454464889) * 4294967296 + 3168694071) * 4294967296 + 2613962483) * 4294967296 + 2042420847) * 4294967296 + 932957670) * 4294967296 + 4084841694) * 4294967296 + 1865915341) * 4294967296 + 3874716092) * 4294967296 + 3731830683), ((((((((((((((((((((8388352 * 4294967296 + 0) * 4294967296 + 134217216) * 4294967296 + 0) * 4294967296 + 268434432) * 4294967296 + 0) * 4294967296 + 536868864) * 4294967296 + 0) * 4294967296 + 1073737728) * 4294967296 + 0) * 4294967296 + 2147475456) * 4294967296 + 0) * 4294967296 + 4294950912) * 4294967296 + 1) * 4294967296 + 4294934528) * 4294967296 + 3) * 4294967296 + 4294901760) * 4294967296 + 7) * 4294967296 + 4294836224) * 4294967296 + 15) * 4294967296 + 4294705152)),
    (0x0, 0x0),
    (((((((((((((((((((((4711409 * 4294967296 + 4177296959) * 4294967296 + 529516515) * 4294967296 + 4059626622) * 4294967296 + 1059033031) * 4294967296 + 3824285948) * 4294967296 + 2118066063) * 4294967296 + 3353604600) * 4294967296 + 4236132127) * 4294967296 + 2412241905) * 4294967296 + 4177296959) * 4294967296 + 529516515) * 4294967296 + 4059626622) * 4294967296 + 1059033031) * 4294967296 + 3824285948) * 4294967296 + 2118066063) * 4294967296 + 3353604600) * 4294967296 + 4236132127) * 4294967296 + 2412241905) * 4294967296 + 4177296959) * 4294967296 + 529516515), (((((((((((((((((((8191 * 4294967296 + 4160749568) * 4294967296 + 16383) * 4294967296 + 4026531840) * 4294967296 + 32767) * 4294967296 + 3758096384) * 4294967296 + 65535) * 4294967296 + 3221225472) * 4294967296 + 131071) * 4294967296 + 2147483648) * 4294967296 + 262143) * 4294967296 + 0) * 4294967296 + 524286) * 4294967296 + 0) * 4294967296 + 1048572) * 4294967296 + 0) * 4294967296 + 2097144) * 4294967296 + 0) * 4294967296 + 4194288) * 4294967296 + 0)),
    (0x0, 0x0),
    (((((((((((((((((((((7994622 * 4294967296 + 2134876111) * 4294967296 + 3891526140) * 4294967296 + 4269752223) * 4294967296 + 3488084985) * 4294967296 + 4244537151) * 4294967296 + 2681202675) * 4294967296 + 4194107007) * 4294967296 + 1067438055) * 4294967296 + 4093246718) * 4294967296 + 2134876111) * 4294967296 + 3891526140) * 4294967296 + 4269752223) * 4294967296 + 3488084985) * 4294967296 + 4244537151) * 4294967296 + 2681202675) * 4294967296 + 4194107007) * 4294967296 + 1067438055) * 4294967296 + 4093246718) * 4294967296 + 2134876111) * 4294967296 + 3891526140), (((((((((((((((((((4186112 * 4294967296 + 0) * 4294967296 + 8372224) * 4294967296 + 0) * 4294967296 + 16744448) * 4294967296 + 0) * 4294967296 + 33488896) * 4294967296 + 0) * 4294967296 + 66977792) * 4294967296 + 0) * 4294967296 + 133955584) * 4294967296 + 0) * 4294967296 + 267911168) * 4294967296 + 0) * 4294967296 + 535822336) * 4294967296 + 0) * 4294967296 + 1071644672) * 4294967296 + 0) * 4294967296 + 2143289344) * 4294967296 + 0))]

def g86C : List ColumnInfo := [(2,0,84,0,4)]

def g86D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0

def g86L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g86D4)
  | _ => emptyPacking

def g86I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g86 : Forest := ⟨86, 4, fun i => (g86Y[i]?).getD (0,0), g86C, [[]], g86L, g86I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86P4n0 : block g86 4 0 1 = true := by decide +kernel

theorem g86B4 : block g86 4 0 1 = true := g86P4n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86T : checkedTables g86 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g86 0 0 0 = true)
  · exact (rfl : block g86 1 0 0 = true)
  · exact (rfl : block g86 2 0 0 = true)
  · exact (rfl : block g86 3 0 0 = true)
  · exact g86B4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86G : graphValid g86 (boundsBefore K78) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low86 : Lower true (varsX 86) (graphGoal 86) 5 := lower_forest (g:=g86) (i:=0) (hints:=16909408) (before_sound K78 V78) g86G g86T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K86 := extendKnown K78 5 [(86,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V86 : Known true K86 := extend_ok (m:=86) V78 low86 (by decide +kernel)

def g90Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((3125167 * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575) * 4294967296 + 2947526575), ((((((((((((((((((((65280 * 4294967296 + 255) * 4294967296 + 65280) * 4294967296 + 255) * 4294967296 + 65280) * 4294967296 + 255) * 4294967296 + 65280) * 4294967296 + 255) * 4294967296 + 65280) * 4294967296 + 255) * 4294967296 + 65280) * 4294967296 + 255) * 4294967296 + 65280) * 4294967296 + 255) * 4294967296 + 65280) * 4294967296 + 255) * 4294967296 + 65280) * 4294967296 + 255) * 4294967296 + 65280) * 4294967296 + 255) * 4294967296 + 65280)),
    (0x0, 0x0),
    (((((((((((((((((((((4967371 * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827) * 4294967296 + 3419130827), ((((((((((((((((((((8323072 * 4294967296 + 4278255360) * 4294967296 + 16711680) * 4294967296 + 4278255360) * 4294967296 + 16711680) * 4294967296 + 4278255360) * 4294967296 + 16711680) * 4294967296 + 4278255360) * 4294967296 + 16711680) * 4294967296 + 4278255360) * 4294967296 + 16711680) * 4294967296 + 4278255360) * 4294967296 + 16711680) * 4294967296 + 4278255360) * 4294967296 + 16711680) * 4294967296 + 4278255360) * 4294967296 + 16711680) * 4294967296 + 4278255360) * 4294967296 + 16711680) * 4294967296 + 4278255360) * 4294967296 + 16711680)),
    (((((((((((((((((((((7533298 * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178) * 4294967296 + 4076008178), (((((((((((((((((((65535 * 4294967296 + 4278190080) * 4294967296 + 65535) * 4294967296 + 4278190080) * 4294967296 + 65535) * 4294967296 + 4278190080) * 4294967296 + 65535) * 4294967296 + 4278190080) * 4294967296 + 65535) * 4294967296 + 4278190080) * 4294967296 + 65535) * 4294967296 + 4278190080) * 4294967296 + 65535) * 4294967296 + 4278190080) * 4294967296 + 65535) * 4294967296 + 4278190080) * 4294967296 + 65535) * 4294967296 + 4278190080) * 4294967296 + 65535) * 4294967296 + 4278190080)),
    (0x0, 0x0),
    (((((((((((((((((((((8191228 * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268), (((((((((((((((((((4294901760 * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0))]

def g90C : List ColumnInfo := []

def g90D3 (j : Nat) : Nat := if j = 0 then 0xf else 0

def g90L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g90D3)
  | _ => emptyPacking

def g90I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g90 : Forest := ⟨90, 3, fun i => (g90Y[i]?).getD (0,0), g90C, [[]], g90L, g90I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g90P3n0 : block g90 3 0 1 = true := by decide +kernel

theorem g90B3 : block g90 3 0 1 = true := g90P3n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g90T : checkedTables g90 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g90 0 0 0 = true)
  · exact (rfl : block g90 1 0 0 = true)
  · exact (rfl : block g90 2 0 0 = true)
  · exact g90B3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g90G : graphValid g90 (boundsBefore K86) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low90 : Lower true (varsX 90) (graphGoal 90) 4 := lower_forest (g:=g90) (i:=0) (hints:=17174576) (before_sound K86 V86) g90G g90T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K90 := extendKnown K86 4 [(90,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V90 : Known true K90 := extend_ok (m:=90) V86 low90 (by decide +kernel)

def g102Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((5945005 * 4294967296 + 2875906742) * 4294967296 + 2913692378) * 4294967296 + 3064834922) * 4294967296 + 3669405099) * 4294967296 + 1792718509) * 4294967296 + 2875906742) * 4294967296 + 2913692378) * 4294967296 + 3064834922) * 4294967296 + 3669405099) * 4294967296 + 1792718509) * 4294967296 + 2875906742) * 4294967296 + 2913692378) * 4294967296 + 3064834922) * 4294967296 + 3669405099) * 4294967296 + 1792718509) * 4294967296 + 2875906742) * 4294967296 + 2913692378) * 4294967296 + 3064834922) * 4294967296 + 3669405099) * 4294967296 + 1792718509), (((((((((((((((((((4290777084 * 4294967296 + 15) * 4294967296 + 4227923904) * 4294967296 + 255) * 4294967296 + 3222273024) * 4294967296 + 4092) * 4294967296 + 16760832) * 4294967296 + 65472) * 4294967296 + 268173312) * 4294967296 + 1047552) * 4294967296 + 4290772992) * 4294967296 + 16760847) * 4294967296 + 4227858432) * 4294967296 + 268173567) * 4294967296 + 3221225472) * 4294967296 + 4290777084) * 4294967296 + 15) * 4294967296 + 4227923904) * 4294967296 + 255) * 4294967296 + 3222273024)),
    (((((((((((((((((((((7134006 * 4294967296 + 3451088091) * 4294967296 + 919450476) * 4294967296 + 3677801907) * 4294967296 + 1826305741) * 4294967296 + 3010255670) * 4294967296 + 3451088091) * 4294967296 + 919450476) * 4294967296 + 3677801907) * 4294967296 + 1826305741) * 4294967296 + 3010255670) * 4294967296 + 3451088091) * 4294967296 + 919450476) * 4294967296 + 3677801907) * 4294967296 + 1826305741) * 4294967296 + 3010255670) * 4294967296 + 3451088091) * 4294967296 + 919450476) * 4294967296 + 3677801907) * 4294967296 + 1826305741) * 4294967296 + 3010255670), (((((((((((((((((((4294963200 * 4294967296 + 15) * 4294967296 + 4294901760) * 4294967296 + 255) * 4294967296 + 4293918720) * 4294967296 + 4095) * 4294967296 + 4278190080) * 4294967296 + 65535) * 4294967296 + 4026531840) * 4294967296 + 1048575) * 4294967296 + 0) * 4294967296 + 16777200) * 4294967296 + 0) * 4294967296 + 268435200) * 4294967296 + 0) * 4294967296 + 4294963200) * 4294967296 + 15) * 4294967296 + 4294901760) * 4294967296 + 255) * 4294967296 + 4293918720)),
    (0x0, 0x0),
    (0x0, 0x0),
    (((((((((((((((((((((8331207 * 4294967296 + 4059856671) * 4294967296 + 3354524799) * 4294967296 + 533197308) * 4294967296 + 2132789233) * 4294967296 + 4236189639) * 4294967296 + 4059856671) * 4294967296 + 3354524799) * 4294967296 + 533197308) * 4294967296 + 2132789233) * 4294967296 + 4236189639) * 4294967296 + 4059856671) * 4294967296 + 3354524799) * 4294967296 + 533197308) * 4294967296 + 2132789233) * 4294967296 + 4236189639) * 4294967296 + 4059856671) * 4294967296 + 3354524799) * 4294967296 + 533197308) * 4294967296 + 2132789233) * 4294967296 + 4236189639), ((((((((((((((((((((1023 * 4294967296 + 0) * 4294967296 + 16368) * 4294967296 + 0) * 4294967296 + 261888) * 4294967296 + 0) * 4294967296 + 4190208) * 4294967296 + 0) * 4294967296 + 67043328) * 4294967296 + 0) * 4294967296 + 1072693248) * 4294967296 + 3) * 4294967296 + 4278190080) * 4294967296 + 63) * 4294967296 + 4026531840) * 4294967296 + 1023) * 4294967296 + 0) * 4294967296 + 16368) * 4294967296 + 0) * 4294967296 + 261888) * 4294967296 + 0)),
    (((((((((((((((((((((1041400 * 4294967296 + 4265578467) * 4294967296 + 4177411983) * 4294967296 + 3824746047) * 4294967296 + 2414082302) * 4294967296 + 1066394616) * 4294967296 + 4265578467) * 4294967296 + 4177411983) * 4294967296 + 3824746047) * 4294967296 + 2414082302) * 4294967296 + 1066394616) * 4294967296 + 4265578467) * 4294967296 + 4177411983) * 4294967296 + 3824746047) * 4294967296 + 2414082302) * 4294967296 + 1066394616) * 4294967296 + 4265578467) * 4294967296 + 4177411983) * 4294967296 + 3824746047) * 4294967296 + 2414082302) * 4294967296 + 1066394616), ((((((((((((((((((((1047552 * 4294967296 + 0) * 4294967296 + 16760832) * 4294967296 + 0) * 4294967296 + 268173312) * 4294967296 + 0) * 4294967296 + 4290772992) * 4294967296 + 15) * 4294967296 + 4227858432) * 4294967296 + 255) * 4294967296 + 3221225472) * 4294967296 + 4092) * 4294967296 + 0) * 4294967296 + 65472) * 4294967296 + 0) * 4294967296 + 1047552) * 4294967296 + 0) * 4294967296 + 16760832) * 4294967296 + 0) * 4294967296 + 268173312) * 4294967296 + 0))]

def g102C : List ColumnInfo := [(2,0,100,0,4)]

def g102D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0

def g102L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g102D4)
  | _ => emptyPacking

def g102I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g102 : Forest := ⟨102, 4, fun i => (g102Y[i]?).getD (0,0), g102C, [[]], g102L, g102I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102P4n0 : block g102 4 0 1 = true := by decide +kernel

theorem g102B4 : block g102 4 0 1 = true := g102P4n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102T : checkedTables g102 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g102 0 0 0 = true)
  · exact (rfl : block g102 1 0 0 = true)
  · exact (rfl : block g102 2 0 0 = true)
  · exact (rfl : block g102 3 0 0 = true)
  · exact g102B4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102G : graphValid g102 (boundsBefore K90) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low102 : Lower true (varsX 102) (graphGoal 102) 5 := lower_forest (g:=g102) (i:=0) (hints:=17827152) (before_sound K90 V90) g102G g102T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K102 := extendKnown K90 5 [(102,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V102 : Known true K102 := extend_ok (m:=102) V90 low102 (by decide +kernel)

def g106Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((3862203 * 4294967296 + 2934684398) * 4294967296 + 3148803002) * 4294967296 + 4005277419) * 4294967296 + 3136207790) * 4294967296 + 3954896571) * 4294967296 + 2934684398) * 4294967296 + 3148803002) * 4294967296 + 4005277419) * 4294967296 + 3136207790) * 4294967296 + 3954896571) * 4294967296 + 2934684398) * 4294967296 + 3148803002) * 4294967296 + 4005277419) * 4294967296 + 3136207790) * 4294967296 + 3954896571) * 4294967296 + 2934684398) * 4294967296 + 3148803002) * 4294967296 + 4005277419) * 4294967296 + 3136207790) * 4294967296 + 3954896571), (((((((((((((((((((4092 * 4294967296 + 0) * 4294967296 + 65472) * 4294967296 + 0) * 4294967296 + 1047552) * 4294967296 + 0) * 4294967296 + 16760832) * 4294967296 + 0) * 4294967296 + 268173312) * 4294967296 + 0) * 4294967296 + 4290772992) * 4294967296 + 15) * 4294967296 + 4227858432) * 4294967296 + 255) * 4294967296 + 3221225472) * 4294967296 + 4092) * 4294967296 + 0) * 4294967296 + 65472) * 4294967296 + 0) * 4294967296 + 1047552)),
    (0x0, 0x0),
    (((((((((((((((((((((6076205 * 4294967296 + 3413302455) * 4294967296 + 768307932) * 4294967296 + 3073231730) * 4294967296 + 3702992331) * 4294967296 + 1927067437) * 4294967296 + 3413302455) * 4294967296 + 768307932) * 4294967296 + 3073231730) * 4294967296 + 3702992331) * 4294967296 + 1927067437) * 4294967296 + 3413302455) * 4294967296 + 768307932) * 4294967296 + 3073231730) * 4294967296 + 3702992331) * 4294967296 + 1927067437) * 4294967296 + 3413302455) * 4294967296 + 768307932) * 4294967296 + 3073231730) * 4294967296 + 3702992331) * 4294967296 + 1927067437), ((((((((((((((((((((1047552 * 4294967296 + 4190208) * 4294967296 + 16760832) * 4294967296 + 67043328) * 4294967296 + 268173312) * 4294967296 + 1072693248) * 4294967296 + 4290772995) * 4294967296 + 4278190095) * 4294967296 + 4227858495) * 4294967296 + 4026532095) * 4294967296 + 3221226495) * 4294967296 + 4092) * 4294967296 + 16368) * 4294967296 + 65472) * 4294967296 + 261888) * 4294967296 + 1047552) * 4294967296 + 4190208) * 4294967296 + 16760832) * 4294967296 + 67043328) * 4294967296 + 268173312) * 4294967296 + 1072693248)),
    (0x0, 0x0),
    (((((((((((((((((((((7289806 * 4294967296 + 4089245499) * 4294967296 + 3472080111) * 4294967296 + 1003418556) * 4294967296 + 4013674227) * 4294967296 + 3169795022) * 4294967296 + 4089245499) * 4294967296 + 3472080111) * 4294967296 + 1003418556) * 4294967296 + 4013674227) * 4294967296 + 3169795022) * 4294967296 + 4089245499) * 4294967296 + 3472080111) * 4294967296 + 1003418556) * 4294967296 + 4013674227) * 4294967296 + 3169795022) * 4294967296 + 4089245499) * 4294967296 + 3472080111) * 4294967296 + 1003418556) * 4294967296 + 4013674227) * 4294967296 + 3169795022), (((((((((((((((((((4290772992 * 4294967296 + 15) * 4294967296 + 4227858432) * 4294967296 + 255) * 4294967296 + 3221225472) * 4294967296 + 4092) * 4294967296 + 0) * 4294967296 + 65472) * 4294967296 + 0) * 4294967296 + 1047552) * 4294967296 + 0) * 4294967296 + 16760832) * 4294967296 + 0) * 4294967296 + 268173312) * 4294967296 + 0) * 4294967296 + 4290772992) * 4294967296 + 15) * 4294967296 + 4227858432) * 4294967296 + 255) * 4294967296 + 3221225472)),
    (((((((((((((((((((((1033200 * 4294967296 + 4231991235) * 4294967296 + 4043063055) * 4294967296 + 3287350335) * 4294967296 + 264499452) * 4294967296 + 1057997808) * 4294967296 + 4231991235) * 4294967296 + 4043063055) * 4294967296 + 3287350335) * 4294967296 + 264499452) * 4294967296 + 1057997808) * 4294967296 + 4231991235) * 4294967296 + 4043063055) * 4294967296 + 3287350335) * 4294967296 + 264499452) * 4294967296 + 1057997808) * 4294967296 + 4231991235) * 4294967296 + 4043063055) * 4294967296 + 3287350335) * 4294967296 + 264499452) * 4294967296 + 1057997808), ((((((((((((((((((((1048575 * 4294967296 + 0) * 4294967296 + 16777200) * 4294967296 + 0) * 4294967296 + 268435200) * 4294967296 + 0) * 4294967296 + 4294963200) * 4294967296 + 15) * 4294967296 + 4294901760) * 4294967296 + 255) * 4294967296 + 4293918720) * 4294967296 + 4095) * 4294967296 + 4278190080) * 4294967296 + 65535) * 4294967296 + 4026531840) * 4294967296 + 1048575) * 4294967296 + 0) * 4294967296 + 16777200) * 4294967296 + 0) * 4294967296 + 268435200) * 4294967296 + 0))]

def g106C : List ColumnInfo := [(8,0,98,0,4)]

def g106D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0

def g106L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g106D4)
  | _ => emptyPacking

def g106I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g106 : Forest := ⟨106, 4, fun i => (g106Y[i]?).getD (0,0), g106C, [[]], g106L, g106I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106P4n0 : block g106 4 0 1 = true := by decide +kernel

theorem g106B4 : block g106 4 0 1 = true := g106P4n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106T : checkedTables g106 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g106 0 0 0 = true)
  · exact (rfl : block g106 1 0 0 = true)
  · exact (rfl : block g106 2 0 0 = true)
  · exact (rfl : block g106 3 0 0 = true)
  · exact g106B4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106G : graphValid g106 (boundsBefore K102) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low106 : Lower true (varsX 106) (graphGoal 106) 5 := lower_forest (g:=g106) (i:=0) (hints:=17829936) (before_sound K102 V102) g106G g106T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K106 := extendKnown K102 5 [(106,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V106 : Known true K106 := extend_ok (m:=106) V102 low106 (by decide +kernel)

def g108Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    (((((((((((((((((((((3890606 * 4294967296 + 3614160346) * 4294967296 + 3983981405) * 4294967296 + 2933353397) * 4294967296 + 3672995515) * 4294967296 + 1571739499) * 4294967296 + 3051023734) * 4294967296 + 3143478999) * 4294967296 + 1807080173) * 4294967296 + 1991990702) * 4294967296 + 3614160346) * 4294967296 + 3983981405) * 4294967296 + 2933353397) * 4294967296 + 3672995515) * 4294967296 + 1571739499) * 4294967296 + 3051023734) * 4294967296 + 3143478999) * 4294967296 + 1807080173) * 4294967296 + 1991990702) * 4294967296 + 3614160346) * 4294967296 + 3983981405), ((((((((((((((((((((8257791 * 4294967296 + 2147483648) * 4294967296 + 133956095) * 4294967296 + 0) * 4294967296 + 267912190) * 4294967296 + 0) * 4294967296 + 535824380) * 4294967296 + 0) * 4294967296 + 1071648760) * 4294967296 + 0) * 4294967296 + 2143297520) * 4294967296 + 0) * 4294967296 + 4286595040) * 4294967296 + 1) * 4294967296 + 4278222784) * 4294967296 + 3) * 4294967296 + 4261478272) * 4294967296 + 7) * 4294967296 + 4227989248) * 4294967296 + 15) * 4294967296 + 4161011200)),
    (((((((((((((((((((((2987723 * 4294967296 + 1706219884) * 4294967296 + 3059428758) * 4294967296 + 3412439769) * 4294967296 + 1823890221) * 4294967296 + 2529912242) * 4294967296 + 3647780443) * 4294967296 + 764857189) * 4294967296 + 3000593590) * 4294967296 + 1529714379) * 4294967296 + 1706219884) * 4294967296 + 3059428758) * 4294967296 + 3412439769) * 4294967296 + 1823890221) * 4294967296 + 2529912242) * 4294967296 + 3647780443) * 4294967296 + 764857189) * 4294967296 + 3000593590) * 4294967296 + 1529714379) * 4294967296 + 1706219884) * 4294967296 + 3059428758), ((((((((((((((((((((8388352 * 4294967296 + 4186112) * 4294967296 + 134217216) * 4294967296 + 8372224) * 4294967296 + 268434432) * 4294967296 + 16744448) * 4294967296 + 536868864) * 4294967296 + 33488896) * 4294967296 + 1073737728) * 4294967296 + 66977792) * 4294967296 + 2147475456) * 4294967296 + 133955584) * 4294967296 + 4294950912) * 4294967296 + 267911169) * 4294967296 + 4294934528) * 4294967296 + 535822339) * 4294967296 + 4294901760) * 4294967296 + 1071644679) * 4294967296 + 4294836224) * 4294967296 + 2143289359) * 4294967296 + 4294705152)),
    (0x0, 0x0),
    (((((((((((((((((((((5236723 * 4294967296 + 4194107007) * 4294967296 + 1067438055) * 4294967296 + 4093246718) * 4294967296 + 2134876111) * 4294967296 + 3891526140) * 4294967296 + 4269752223) * 4294967296 + 3488084985) * 4294967296 + 4244537151) * 4294967296 + 2681202675) * 4294967296 + 4194107007) * 4294967296 + 1067438055) * 4294967296 + 4093246718) * 4294967296 + 2134876111) * 4294967296 + 3891526140) * 4294967296 + 4269752223) * 4294967296 + 3488084985) * 4294967296 + 4244537151) * 4294967296 + 2681202675) * 4294967296 + 4194107007) * 4294967296 + 1067438055), (((((((((((((((((((15 * 4294967296 + 4160749568) * 4294967296 + 31) * 4294967296 + 4026531840) * 4294967296 + 63) * 4294967296 + 3758096384) * 4294967296 + 127) * 4294967296 + 3221225472) * 4294967296 + 255) * 4294967296 + 2147483648) * 4294967296 + 511) * 4294967296 + 0) * 4294967296 + 1022) * 4294967296 + 0) * 4294967296 + 2044) * 4294967296 + 0) * 4294967296 + 4088) * 4294967296 + 0) * 4294967296 + 8176) * 4294967296 + 0)),
    (((((((((((((((((((((7469308 * 4294967296 + 2118066063) * 4294967296 + 3353604600) * 4294967296 + 4236132127) * 4294967296 + 2412241905) * 4294967296 + 4177296959) * 4294967296 + 529516515) * 4294967296 + 4059626622) * 4294967296 + 1059033031) * 4294967296 + 3824285948) * 4294967296 + 2118066063) * 4294967296 + 3353604600) * 4294967296 + 4236132127) * 4294967296 + 2412241905) * 4294967296 + 4177296959) * 4294967296 + 529516515) * 4294967296 + 4059626622) * 4294967296 + 1059033031) * 4294967296 + 3824285948) * 4294967296 + 2118066063) * 4294967296 + 3353604600), (((((((((((((((((((4194288 * 4294967296 + 0) * 4294967296 + 8388576) * 4294967296 + 0) * 4294967296 + 16777152) * 4294967296 + 0) * 4294967296 + 33554304) * 4294967296 + 0) * 4294967296 + 67108608) * 4294967296 + 0) * 4294967296 + 134217216) * 4294967296 + 0) * 4294967296 + 268434432) * 4294967296 + 0) * 4294967296 + 536868864) * 4294967296 + 0) * 4294967296 + 1073737728) * 4294967296 + 0) * 4294967296 + 2147475456) * 4294967296 + 0))]

def g108C : List ColumnInfo := [(8,0,100,0,4)]

def g108D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0

def g108L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g108D4)
  | _ => emptyPacking

def g108I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g108 : Forest := ⟨108, 4, fun i => (g108Y[i]?).getD (0,0), g108C, [[]], g108L, g108I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g108P4n0 : block g108 4 0 1 = true := by decide +kernel

theorem g108B4 : block g108 4 0 1 = true := g108P4n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g108T : checkedTables g108 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g108 0 0 0 = true)
  · exact (rfl : block g108 1 0 0 = true)
  · exact (rfl : block g108 2 0 0 = true)
  · exact (rfl : block g108 3 0 0 = true)
  · exact g108B4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g108G : graphValid g108 (boundsBefore K106) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low108 : Lower true (varsX 108) (graphGoal 108) 5 := lower_forest (g:=g108) (i:=0) (hints:=35673344) (before_sound K106 V106) g108G g108T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K108 := extendKnown K106 5 [(108,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V108 : Known true K108 := extend_ok (m:=108) V106 low108 (by decide +kernel)

def g114Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((3102635 * 4294967296 + 3588945274) * 4294967296 + 3177099095) * 4294967296 + 2882923253) * 4294967296 + 2059230895) * 4294967296 + 1470879210) * 4294967296 + 4118461790) * 4294967296 + 2941758421) * 4294967296 + 3941956285) * 4294967296 + 1588549547) * 4294967296 + 3588945274) * 4294967296 + 3177099095) * 4294967296 + 2882923253) * 4294967296 + 2059230895) * 4294967296 + 1470879210) * 4294967296 + 4118461790) * 4294967296 + 2941758421) * 4294967296 + 3941956285) * 4294967296 + 1588549547) * 4294967296 + 3588945274) * 4294967296 + 3177099095), ((((((((((((((((((((8257791 * 4294967296 + 2147483648) * 4294967296 + 133956095) * 4294967296 + 0) * 4294967296 + 267912190) * 4294967296 + 0) * 4294967296 + 535824380) * 4294967296 + 0) * 4294967296 + 1071648760) * 4294967296 + 0) * 4294967296 + 2143297520) * 4294967296 + 0) * 4294967296 + 4286595040) * 4294967296 + 1) * 4294967296 + 4278222784) * 4294967296 + 3) * 4294967296 + 4261478272) * 4294967296 + 7) * 4294967296 + 4227989248) * 4294967296 + 15) * 4294967296 + 4161011200)),
    (0x0, 0x0),
    (0x0, 0x0),
    (((((((((((((((((((((3513037 * 4294967296 + 1723029932) * 4294967296 + 3597350298) * 4294967296 + 3446059865) * 4294967296 + 2899733301) * 4294967296 + 2597152435) * 4294967296 + 1504499307) * 4294967296 + 899337574) * 4294967296 + 3008998614) * 4294967296 + 1798675149) * 4294967296 + 1723029932) * 4294967296 + 3597350298) * 4294967296 + 3446059865) * 4294967296 + 2899733301) * 4294967296 + 2597152435) * 4294967296 + 1504499307) * 4294967296 + 899337574) * 4294967296 + 3008998614) * 4294967296 + 1798675149) * 4294967296 + 1723029932) * 4294967296 + 3597350298), ((((((((((((((((((((8388352 * 4294967296 + 8176) * 4294967296 + 134217216) * 4294967296 + 16352) * 4294967296 + 268434432) * 4294967296 + 32704) * 4294967296 + 536868864) * 4294967296 + 65408) * 4294967296 + 1073737728) * 4294967296 + 130816) * 4294967296 + 2147475456) * 4294967296 + 261632) * 4294967296 + 4294950912) * 4294967296 + 523265) * 4294967296 + 4294934528) * 4294967296 + 1046531) * 4294967296 + 4294901760) * 4294967296 + 2093063) * 4294967296 + 4294836224) * 4294967296 + 4186127) * 4294967296 + 4294705152)),
    (((((((((((((((((((((4711409 * 4294967296 + 4177296959) * 4294967296 + 529516515) * 4294967296 + 4059626622) * 4294967296 + 1059033031) * 4294967296 + 3824285948) * 4294967296 + 2118066063) * 4294967296 + 3353604600) * 4294967296 + 4236132127) * 4294967296 + 2412241905) * 4294967296 + 4177296959) * 4294967296 + 529516515) * 4294967296 + 4059626622) * 4294967296 + 1059033031) * 4294967296 + 3824285948) * 4294967296 + 2118066063) * 4294967296 + 3353604600) * 4294967296 + 4236132127) * 4294967296 + 2412241905) * 4294967296 + 4177296959) * 4294967296 + 529516515), (((((((((((((((((((8191 * 4294967296 + 4160749568) * 4294967296 + 16383) * 4294967296 + 4026531840) * 4294967296 + 32767) * 4294967296 + 3758096384) * 4294967296 + 65535) * 4294967296 + 3221225472) * 4294967296 + 131071) * 4294967296 + 2147483648) * 4294967296 + 262143) * 4294967296 + 0) * 4294967296 + 524286) * 4294967296 + 0) * 4294967296 + 1048572) * 4294967296 + 0) * 4294967296 + 2097144) * 4294967296 + 0) * 4294967296 + 4194288) * 4294967296 + 0)),
    (((((((((((((((((((((7994622 * 4294967296 + 2134876111) * 4294967296 + 3891526140) * 4294967296 + 4269752223) * 4294967296 + 3488084985) * 4294967296 + 4244537151) * 4294967296 + 2681202675) * 4294967296 + 4194107007) * 4294967296 + 1067438055) * 4294967296 + 4093246718) * 4294967296 + 2134876111) * 4294967296 + 3891526140) * 4294967296 + 4269752223) * 4294967296 + 3488084985) * 4294967296 + 4244537151) * 4294967296 + 2681202675) * 4294967296 + 4194107007) * 4294967296 + 1067438055) * 4294967296 + 4093246718) * 4294967296 + 2134876111) * 4294967296 + 3891526140), (((((((((((((((((((4186112 * 4294967296 + 0) * 4294967296 + 8372224) * 4294967296 + 0) * 4294967296 + 16744448) * 4294967296 + 0) * 4294967296 + 33488896) * 4294967296 + 0) * 4294967296 + 66977792) * 4294967296 + 0) * 4294967296 + 133955584) * 4294967296 + 0) * 4294967296 + 267911168) * 4294967296 + 0) * 4294967296 + 535822336) * 4294967296 + 0) * 4294967296 + 1071644672) * 4294967296 + 0) * 4294967296 + 2143289344) * 4294967296 + 0))]

def g114C : List ColumnInfo := [(16,0,98,0,4)]

def g114D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0

def g114L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g114D4)
  | _ => emptyPacking

def g114I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g114 : Forest := ⟨114, 4, fun i => (g114Y[i]?).getD (0,0), g114C, [[]], g114L, g114I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g114P4n0 : block g114 4 0 1 = true := by decide +kernel

theorem g114B4 : block g114 4 0 1 = true := g114P4n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g114T : checkedTables g114 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g114 0 0 0 = true)
  · exact (rfl : block g114 1 0 0 = true)
  · exact (rfl : block g114 2 0 0 = true)
  · exact (rfl : block g114 3 0 0 = true)
  · exact g114B4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g114G : graphValid g114 (boundsBefore K108) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low114 : Lower true (varsX 114) (graphGoal 114) 5 := lower_forest (g:=g114) (i:=0) (hints:=18219088) (before_sound K108 V108) g114G g114T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K114 := extendKnown K108 5 [(114,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V114 : Known true K114 := extend_ok (m:=114) V108 low114 (by decide +kernel)

def g116Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    (((((((((((((((((((((8044207 * 4294967296 + 2884303550) * 4294967296 + 2947279610) * 4294967296 + 3199183850) * 4294967296 + 4206800811) * 4294967296 + 3942301359) * 4294967296 + 2884303550) * 4294967296 + 2947279610) * 4294967296 + 3199183850) * 4294967296 + 4206800811) * 4294967296 + 3942301359) * 4294967296 + 2884303550) * 4294967296 + 2947279610) * 4294967296 + 3199183850) * 4294967296 + 4206800811) * 4294967296 + 3942301359) * 4294967296 + 2884303550) * 4294967296 + 2947279610) * 4294967296 + 3199183850) * 4294967296 + 4206800811) * 4294967296 + 3942301359), (((((((((((((((((((4092 * 4294967296 + 0) * 4294967296 + 65472) * 4294967296 + 0) * 4294967296 + 1047552) * 4294967296 + 0) * 4294967296 + 16760832) * 4294967296 + 0) * 4294967296 + 268173312) * 4294967296 + 0) * 4294967296 + 4290772992) * 4294967296 + 15) * 4294967296 + 4227858432) * 4294967296 + 255) * 4294967296 + 3221225472) * 4294967296 + 4092) * 4294967296 + 0) * 4294967296 + 65472) * 4294967296 + 0) * 4294967296 + 1047552)),
    (0x0, 0x0),
    (((((((((((((((((((((6084405 * 4294967296 + 3446889687) * 4294967296 + 902656860) * 4294967296 + 3610627443) * 4294967296 + 1557607885) * 4294967296 + 1935464245) * 4294967296 + 3446889687) * 4294967296 + 902656860) * 4294967296 + 3610627443) * 4294967296 + 1557607885) * 4294967296 + 1935464245) * 4294967296 + 3446889687) * 4294967296 + 902656860) * 4294967296 + 3610627443) * 4294967296 + 1557607885) * 4294967296 + 1935464245) * 4294967296 + 3446889687) * 4294967296 + 902656860) * 4294967296 + 3610627443) * 4294967296 + 1557607885) * 4294967296 + 1935464245), ((((((((((((((((((((1023 * 4294967296 + 4190208) * 4294967296 + 16368) * 4294967296 + 67043328) * 4294967296 + 261888) * 4294967296 + 1072693248) * 4294967296 + 4190211) * 4294967296 + 4278190080) * 4294967296 + 67043391) * 4294967296 + 4026531840) * 4294967296 + 1072694271) * 4294967296 + 3) * 4294967296 + 4278206448) * 4294967296 + 63) * 4294967296 + 4026793728) * 4294967296 + 1023) * 4294967296 + 4190208) * 4294967296 + 16368) * 4294967296 + 67043328) * 4294967296 + 261888) * 4294967296 + 1072693248)),
    (((((((((((((((((((((7281606 * 4294967296 + 4055658267) * 4294967296 + 3337731183) * 4294967296 + 466022844) * 4294967296 + 1864091377) * 4294967296 + 3161398214) * 4294967296 + 4055658267) * 4294967296 + 3337731183) * 4294967296 + 466022844) * 4294967296 + 1864091377) * 4294967296 + 3161398214) * 4294967296 + 4055658267) * 4294967296 + 3337731183) * 4294967296 + 466022844) * 4294967296 + 1864091377) * 4294967296 + 3161398214) * 4294967296 + 4055658267) * 4294967296 + 3337731183) * 4294967296 + 466022844) * 4294967296 + 1864091377) * 4294967296 + 3161398214), ((((((((((((((((((((1023 * 4294967296 + 4290772992) * 4294967296 + 16383) * 4294967296 + 4227858432) * 4294967296 + 262143) * 4294967296 + 3221225472) * 4294967296 + 4194300) * 4294967296 + 0) * 4294967296 + 67108800) * 4294967296 + 0) * 4294967296 + 1073740800) * 4294967296 + 3) * 4294967296 + 4294950912) * 4294967296 + 63) * 4294967296 + 4294705152) * 4294967296 + 1023) * 4294967296 + 4290772992) * 4294967296 + 16383) * 4294967296 + 4227858432) * 4294967296 + 262143) * 4294967296 + 3221225472)),
    (((((((((((((((((((((1041400 * 4294967296 + 4265578467) * 4294967296 + 4177411983) * 4294967296 + 3824746047) * 4294967296 + 2414082302) * 4294967296 + 1066394616) * 4294967296 + 4265578467) * 4294967296 + 4177411983) * 4294967296 + 3824746047) * 4294967296 + 2414082302) * 4294967296 + 1066394616) * 4294967296 + 4265578467) * 4294967296 + 4177411983) * 4294967296 + 3824746047) * 4294967296 + 2414082302) * 4294967296 + 1066394616) * 4294967296 + 4265578467) * 4294967296 + 4177411983) * 4294967296 + 3824746047) * 4294967296 + 2414082302) * 4294967296 + 1066394616), ((((((((((((((((((((1047552 * 4294967296 + 0) * 4294967296 + 16760832) * 4294967296 + 0) * 4294967296 + 268173312) * 4294967296 + 0) * 4294967296 + 4290772992) * 4294967296 + 15) * 4294967296 + 4227858432) * 4294967296 + 255) * 4294967296 + 3221225472) * 4294967296 + 4092) * 4294967296 + 0) * 4294967296 + 65472) * 4294967296 + 0) * 4294967296 + 1047552) * 4294967296 + 0) * 4294967296 + 16760832) * 4294967296 + 0) * 4294967296 + 268173312) * 4294967296 + 0))]

def g116C : List ColumnInfo := [(16,0,100,0,4)]

def g116D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0

def g116L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g116D4)
  | _ => emptyPacking

def g116I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g116 : Forest := ⟨116, 4, fun i => (g116Y[i]?).getD (0,0), g116C, [[]], g116L, g116I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g116P4n0 : block g116 4 0 1 = true := by decide +kernel

theorem g116B4 : block g116 4 0 1 = true := g116P4n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g116T : checkedTables g116 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g116 0 0 0 = true)
  · exact (rfl : block g116 1 0 0 = true)
  · exact (rfl : block g116 2 0 0 = true)
  · exact (rfl : block g116 3 0 0 = true)
  · exact g116B4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g116G : graphValid g116 (boundsBefore K114) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low116 : Lower true (varsX 116) (graphGoal 116) 5 := lower_forest (g:=g116) (i:=0) (hints:=35783680) (before_sound K114 V114) g116G g116T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K116 := extendKnown K114 5 [(116,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V116 : Known true K116 := extend_ok (m:=116) V114 low116 (by decide +kernel)

def g120Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    (((((((((((((((((((((2861995 * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539) * 4294967296 + 2880154539), ((((((((((((((((((((65280 * 4294967296 + 4278190080) * 4294967296 + 4278255360) * 4294967296 + 4278190080) * 4294967296 + 4278255360) * 4294967296 + 4278190080) * 4294967296 + 4278255360) * 4294967296 + 4278190080) * 4294967296 + 4278255360) * 4294967296 + 4278190080) * 4294967296 + 4278255360) * 4294967296 + 4278190080) * 4294967296 + 4278255360) * 4294967296 + 4278190080) * 4294967296 + 4278255360) * 4294967296 + 4278190080) * 4294967296 + 4278255360) * 4294967296 + 4278190080) * 4294967296 + 4278255360) * 4294967296 + 4278190080) * 4294967296 + 4278255360)),
    (((((((((((((((((((((5164750 * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854) * 4294967296 + 3469659854), ((((((((((((((((((((8323072 * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760) * 4294967296 + 65280) * 4294967296 + 4294901760)),
    (((((((((((((((((((((7599091 * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187) * 4294967296 + 4092851187), (((((((((((((((((((65535 * 4294967296 + 0) * 4294967296 + 65535) * 4294967296 + 0) * 4294967296 + 65535) * 4294967296 + 0) * 4294967296 + 65535) * 4294967296 + 0) * 4294967296 + 65535) * 4294967296 + 0) * 4294967296 + 65535) * 4294967296 + 0) * 4294967296 + 65535) * 4294967296 + 0) * 4294967296 + 65535) * 4294967296 + 0) * 4294967296 + 65535) * 4294967296 + 0) * 4294967296 + 65535) * 4294967296 + 0)),
    (((((((((((((((((((((8191228 * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268) * 4294967296 + 4244438268), (((((((((((((((((((4294901760 * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 4294901760) * 4294967296 + 0))]

def g120C : List ColumnInfo := []

def g120D3 (j : Nat) : Nat := if j = 0 then 0xf else 0

def g120L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g120D3)
  | _ => emptyPacking

def g120I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g120 : Forest := ⟨120, 3, fun i => (g120Y[i]?).getD (0,0), g120C, [[]], g120L, g120I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g120P3n0 : block g120 3 0 1 = true := by decide +kernel

theorem g120B3 : block g120 3 0 1 = true := g120P3n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g120T : checkedTables g120 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g120 0 0 0 = true)
  · exact (rfl : block g120 1 0 0 = true)
  · exact (rfl : block g120 2 0 0 = true)
  · exact g120B3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g120G : graphValid g120 (boundsBefore K116) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low120 : Lower true (varsX 120) (graphGoal 120) 4 := lower_forest (g:=g120) (i:=0) (hints:=70668288) (before_sound K116 V116) g120G g120T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K120 := extendKnown K116 4 [(120,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V120 : Known true K120 := extend_ok (m:=120) V116 low120 (by decide +kernel)

def g62Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((5692762 * 4294967296 + 3068843447) * 4294967296 + 1454226101) * 4294967296 + 1842719598) * 4294967296 + 2908452202) * 4294967296 + 3685439197) * 4294967296 + 1521937109) * 4294967296 + 3075911098) * 4294967296 + 3043874219) * 4294967296 + 1856854901) * 4294967296 + 1792781142) * 4294967296 + 3713709802) * 4294967296 + 3585562285) * 4294967296 + 3132452309) * 4294967296 + 2876157275) * 4294967296 + 1969937323) * 4294967296 + 1457347254) * 4294967296 + 3939874646) * 4294967296 + 2914694509) * 4294967296 + 3584781997) * 4294967296 + 1534421723), (((((((((((((((((((4194302 * 4294967296 + 0) * 4294967296 + 3) * 4294967296 + 4294959104) * 4294967296 + 16777208) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 32767) * 4294967296 + 4227858432) * 4294967296 + 0) * 4294967296 + 134217664) * 4294967296 + 131071) * 4294967296 + 4026531840) * 4294967296 + 0) * 4294967296 + 255) * 4294967296 + 4294443008) * 4294967296 + 0) * 4294967296 + 1048575) * 4294967296 + 2147484671) * 4294967296 + 4292870144)),
    (((((((((((((((((((((1799788 * 4294967296 + 3685967581) * 4294967296 + 2604068057) * 4294967296 + 3076967867) * 4294967296 + 913168819) * 4294967296 + 1858968438) * 4294967296 + 1826337638) * 4294967296 + 3717936876) * 4294967296 + 3652675277) * 4294967296 + 3140906457) * 4294967296 + 3010383259) * 4294967296 + 1986845619) * 4294967296 + 1725799222) * 4294967296 + 3973691238) * 4294967296 + 3451598445) * 4294967296 + 3652415181) * 4294967296 + 2608229595) * 4294967296 + 3009863067) * 4294967296 + 921491895) * 4294967296 + 1724758838) * 4294967296 + 1842983790), ((((((((((((((((((4095 * 4294967296 + 4286578691) * 4294967296 + 4294967295) * 4294967296 + 4278190080) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 31) * 4294967296 + 4294901760) * 4294967296 + 134217727) * 4294967296 + 4294836224) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 1073741312) * 4294967296 + 1048575) * 4294967296 + 4294966272) * 4294967296 + 0)),
    (((((((((((((((((((((6528911 * 4294967296 + 486308071) * 4294967296 + 3821485854) * 4294967296 + 972616143) * 4294967296 + 3348004412) * 4294967296 + 1945232287) * 4294967296 + 2401041528) * 4294967296 + 3890464575) * 4294967296 + 507115761) * 4294967296 + 3485961854) * 4294967296 + 1014231523) * 4294967296 + 2676956412) * 4294967296 + 2028463047) * 4294967296 + 1058945528) * 4294967296 + 4056926094) * 4294967296 + 2117891057) * 4294967296 + 3818884892) * 4294967296 + 4235782115) * 4294967296 + 3342802489) * 4294967296 + 4176596935) * 4294967296 + 2390637683), ((((((((((((((((((((2047 * 4294967296 + 4290772992) * 4294967296 + 4095) * 4294967296 + 4294967292) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 15) * 4294967296 + 4294934528) * 4294967296 + 31) * 4294967296 + 4294967295) * 4294967296 + 4160749568) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 536870656) * 4294967296 + 0) * 4294967296 + 1073741823) * 4294967296 + 4293918720) * 4294967296 + 0) * 4294967296 + 0)),
    (((((((((((((((((((((255984 * 4294967296 + 524255481) * 4294967296 + 4228370400) * 4294967296 + 1048510963) * 4294967296 + 4161773504) * 4294967296 + 2097021927) * 4294967296 + 4028579712) * 4294967296 + 4194043855) * 4294967296 + 3762192129) * 4294967296 + 4093120415) * 4294967296 + 3229416963) * 4294967296 + 3891273535) * 4294967296 + 2163866631) * 4294967296 + 3487579775) * 4294967296 + 32765967) * 4294967296 + 2680192254) * 4294967296 + 65531935) * 4294967296 + 1065417212) * 4294967296 + 131063870) * 4294967296 + 2130834424) * 4294967296 + 262127740), ((((((((((((((((((((2047 * 4294967296 + 4294967295) * 4294967296 + 4294963200) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 16383) * 4294967296 + 4261412879) * 4294967296 + 4294967295) * 4294967296 + 4294967264) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 127) * 4294967296 + 4294705152) * 4294967296 + 536870911) * 4294967296 + 4294967295) * 4294967296 + 3221225472) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0)),
    (((((((((((((((((((((8128511 * 4294967296 + 3762290433) * 4294967296 + 4294447103) * 4294967296 + 3229613571) * 4294967296 + 4293926911) * 4294967296 + 2164259847) * 4294967296 + 4292886527) * 4294967296 + 33552399) * 4294967296 + 4290805758) * 4294967296 + 67104799) * 4294967296 + 4286644220) * 4294967296 + 134209599) * 4294967296 + 4278321144) * 4294967296 + 268419199) * 4294967296 + 4261674992) * 4294967296 + 536838399) * 4294967296 + 4228382688) * 4294967296 + 1073676799) * 4294967296 + 4161798080) * 4294967296 + 2147353599) * 4294967296 + 4028628864), ((((((((((((((((((((8386560 * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 16383) * 4294967296 + 4294967280) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 127) * 4294967296 + 4294967295) * 4294967296 + 3758096384) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0)),
    (0x0, 0x0)]

def g62C : List ColumnInfo := [(0,16,42,4,5), (2,0,60,0,4), (4,0,42,0,4), (4,16,42,0,4), (8,0,54,0,4), (16,0,46,0,5)]

def g62D4 (j : Nat) : Nat := if j = 0 then 0xc2f40a925b89504 else 0

def g62D5 (j : Nat) : Nat := if j = 0 then (((((80 * 4294967296 + 138498057) * 4294967296 + 17853577) * 4294967296 + 1115749924) * 4294967296 + 4247059972) * 4294967296 + 4244962562) else 0

def g62D6 (j : Nat) : Nat := if j = 0 then 0x2c68819f else 0

def g62L : Nat → Packing
  | 4 => (2, 2, 3, 0, 0, 3, 0, g62D4)
  | 5 => (5, 1, 3, 0, 0, 6, 0, g62D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g62D6)
  | _ => emptyPacking

def g62I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => some ((0x1 >>> (1 * (tag % 2))) &&& 1, 0)
  | 6, tag => some ((0x888c0 >>> (3 * (tag % 9))) &&& 7, 0)
  | _, _ => none

def g62 : Forest := ⟨62, 6, fun i => (g62Y[i]?).getD (0,0), g62C, [[]], g62L, g62I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P4n0 : block g62 4 0 2 = true := by decide +kernel

theorem g62B4 : block g62 4 0 2 = true := g62P4n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P5n0 : block g62 5 0 2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P5n2 : block g62 5 2 2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P5n4 : block g62 5 4 1 = true := by decide +kernel

theorem g62B5 : block g62 5 0 5 = true := (@block_merge g62 5 0 2 3 g62P5n0 (@block_merge g62 5 2 2 1 g62P5n2 g62P5n4))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P6n0 : block g62 6 0 1 = true := by decide +kernel

theorem g62B6 : block g62 6 0 1 = true := g62P6n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62T : checkedTables g62 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g62 0 0 0 = true)
  · exact (rfl : block g62 1 0 0 = true)
  · exact (rfl : block g62 2 0 0 = true)
  · exact (rfl : block g62 3 0 0 = true)
  · exact g62B4
  · exact g62B5
  · exact g62B6

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62G : graphValid g62 (boundsBefore K120) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low62 : Lower true (varsX 62) (graphGoal 62) 7 := lower_forest (g:=g62) (i:=0) (hints:=1184816) (before_sound K120 V120) g62G g62T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K62 := extendKnown K120 7 [(62,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V62 : Known true K62 := extend_ok (m:=62) V120 low62 (by decide +kernel)

def g94Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((3595605 * 4294967296 + 3068833207) * 4294967296 + 1433254571) * 4294967296 + 1842699118) * 4294967296 + 2866509142) * 4294967296 + 3685398237) * 4294967296 + 1438050989) * 4294967296 + 3075829178) * 4294967296 + 2876101979) * 4294967296 + 1856691061) * 4294967296 + 1457236662) * 4294967296 + 3713382122) * 4294967296 + 2914473325) * 4294967296 + 3131796949) * 4294967296 + 1533979355) * 4294967296 + 1968626602) * 4294967296 + 3067958710) * 4294967296 + 3937253205) * 4294967296 + 1840950125) * 4294967296 + 3579539114) * 4294967296 + 3681900251), (((((((((((((((((((4194302 * 4294967296 + 0) * 4294967296 + 3) * 4294967296 + 4294959104) * 4294967296 + 16777208) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 32767) * 4294967296 + 4227858432) * 4294967296 + 0) * 4294967296 + 134217664) * 4294967296 + 131071) * 4294967296 + 4026531840) * 4294967296 + 0) * 4294967296 + 255) * 4294967296 + 4294443008) * 4294967296 + 0) * 4294967296 + 1048575) * 4294967296 + 2147484671) * 4294967296 + 4292870144)),
    (((((((((((((((((((((5994086 * 4294967296 + 3685955293) * 4294967296 + 2578902221) * 4294967296 + 3076943291) * 4294967296 + 862837147) * 4294967296 + 1858919286) * 4294967296 + 1725674294) * 4294967296 + 3717838572) * 4294967296 + 3451348589) * 4294967296 + 3140709849) * 4294967296 + 2607729883) * 4294967296 + 1986452403) * 4294967296 + 920492470) * 4294967296 + 3972904806) * 4294967296 + 1840984941) * 4294967296 + 3650842316) * 4294967296 + 3681969883) * 4294967296 + 3006717337) * 4294967296 + 3068972471) * 4294967296 + 1718467379) * 4294967296 + 1842977646), ((((((((((((((((((4095 * 4294967296 + 4286578691) * 4294967296 + 4294967295) * 4294967296 + 4278190080) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 31) * 4294967296 + 4294901760) * 4294967296 + 134217727) * 4294967296 + 4294836224) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 1073741312) * 4294967296 + 1048575) * 4294967296 + 4294966272) * 4294967296 + 0)),
    (((((((((((((((((((((6528903 * 4294967296 + 486291687) * 4294967296 + 3787931406) * 4294967296 + 972583375) * 4294967296 + 3280895516) * 4294967296 + 1945166751) * 4294967296 + 2266823736) * 4294967296 + 3890333503) * 4294967296 + 238680177) * 4294967296 + 3485699710) * 4294967296 + 477360355) * 4294967296 + 2676432124) * 4294967296 + 954720711) * 4294967296 + 1057896952) * 4294967296 + 1909441422) * 4294967296 + 2115793904) * 4294967296 + 3818882844) * 4294967296 + 4231587809) * 4294967296 + 3342798393) * 4294967296 + 4168208323) * 4294967296 + 2390629491), ((((((((((((((((((((2047 * 4294967296 + 4290772992) * 4294967296 + 4095) * 4294967296 + 4294967292) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 16383) * 4294967296 + 4261412879) * 4294967296 + 4294934528) * 4294967296 + 31) * 4294967296 + 4294967295) * 4294967296 + 4160749568) * 4294967296 + 0) * 4294967296 + 127) * 4294967296 + 4294705152) * 4294967296 + 536870656) * 4294967296 + 0) * 4294967296 + 1073741823) * 4294967296 + 4293918720) * 4294967296 + 0) * 4294967296 + 0)),
    (((((((((((((((((((((255992 * 4294967296 + 524271865) * 4294967296 + 4261924848) * 4294967296 + 1048543731) * 4294967296 + 4228882400) * 4294967296 + 2097087463) * 4294967296 + 4162797504) * 4294967296 + 4194174927) * 4294967296 + 4030627713) * 4294967296 + 4093382559) * 4294967296 + 3766288131) * 4294967296 + 3891797823) * 4294967296 + 3237608967) * 4294967296 + 3488628351) * 4294967296 + 2180250639) * 4294967296 + 2682289407) * 4294967296 + 65533983) * 4294967296 + 1069611518) * 4294967296 + 131067966) * 4294967296 + 2139223036) * 4294967296 + 262135932), ((((((((((((((((((((2047 * 4294967296 + 4294967295) * 4294967296 + 4294963200) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 15) * 4294967296 + 4294967295) * 4294967296 + 4294967264) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 536870911) * 4294967296 + 4294967295) * 4294967296 + 3221225472) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0)),
    (0x0, 0x0),
    (((((((((((((((((((((8128511 * 4294967296 + 3762290433) * 4294967296 + 4294447103) * 4294967296 + 3229613571) * 4294967296 + 4293926911) * 4294967296 + 2164259847) * 4294967296 + 4292886527) * 4294967296 + 33552399) * 4294967296 + 4290805758) * 4294967296 + 67104799) * 4294967296 + 4286644220) * 4294967296 + 134209599) * 4294967296 + 4278321144) * 4294967296 + 268419199) * 4294967296 + 4261674992) * 4294967296 + 536838399) * 4294967296 + 4228382688) * 4294967296 + 1073676799) * 4294967296 + 4161798080) * 4294967296 + 2147353599) * 4294967296 + 4028628864), ((((((((((((((((((((8386560 * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 16383) * 4294967296 + 4294967280) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 127) * 4294967296 + 4294967295) * 4294967296 + 3758096384) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0))]

def g94C : List ColumnInfo := [(0,8,84,2,5), (2,0,84,0,4), (2,8,84,0,4), (4,0,90,0,4), (8,0,86,0,5), (16,0,78,0,4)]

def g94D4 (j : Nat) : Nat := if j = 0 then 0xc2ec2a9a578d514 else 0

def g94D5 (j : Nat) : Nat := if j = 0 then (((((64 * 4294967296 + 146882569) * 4294967296 + 1093692553) * 4294967296 + 1115749940) * 4294967296 + 4248108564) * 4294967296 + 4246011155) else 0

def g94D6 (j : Nat) : Nat := if j = 0 then 0x2c68819f else 0

def g94L : Nat → Packing
  | 4 => (2, 2, 3, 0, 0, 3, 0, g94D4)
  | 5 => (5, 1, 3, 0, 0, 6, 0, g94D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g94D6)
  | _ => emptyPacking

def g94I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => some ((0x10 >>> (1 * (tag % 5))) &&& 1, 0)
  | 6, tag => some ((0x1a220 >>> (3 * (tag % 6))) &&& 7, 0)
  | _, _ => none

def g94 : Forest := ⟨94, 6, fun i => (g94Y[i]?).getD (0,0), g94C, [[]], g94L, g94I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94P4n0 : block g94 4 0 2 = true := by decide +kernel

theorem g94B4 : block g94 4 0 2 = true := g94P4n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94P5n0 : block g94 5 0 2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94P5n2 : block g94 5 2 2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94P5n4 : block g94 5 4 1 = true := by decide +kernel

theorem g94B5 : block g94 5 0 5 = true := (@block_merge g94 5 0 2 3 g94P5n0 (@block_merge g94 5 2 2 1 g94P5n2 g94P5n4))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94P6n0 : block g94 6 0 1 = true := by decide +kernel

theorem g94B6 : block g94 6 0 1 = true := g94P6n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94T : checkedTables g94 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g94 0 0 0 = true)
  · exact (rfl : block g94 1 0 0 = true)
  · exact (rfl : block g94 2 0 0 = true)
  · exact (rfl : block g94 3 0 0 = true)
  · exact g94B4
  · exact g94B5
  · exact g94B6

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94G : graphValid g94 (boundsBefore K62) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low94 : Lower true (varsX 94) (graphGoal 94) 7 := lower_forest (g:=g94) (i:=0) (hints:=16913456) (before_sound K62 V62) g94G g94T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def K94 := extendKnown K62 7 [(94,[])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V94 : Known true K94 := extend_ok (m:=94) V62 low94 (by decide +kernel)

def g110Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (((((((((((((((((((((5617018 * 4294967296 + 2875913558) * 4294967296 + 3588926891) * 4294967296 + 3579533226) * 4294967296 + 3064943981) * 4294967296 + 1588255421) * 4294967296 + 1437956779) * 4294967296 + 1794463445) * 4294967296 + 3937250261) * 4294967296 + 1532471990) * 4294967296 + 2941611358) * 4294967296 + 2866462037) * 4294967296 + 3044715370) * 4294967296 + 4116108778) * 4294967296 + 2913719643) * 4294967296 + 1470805679) * 4294967296 + 1433231018) * 4294967296 + 3669841333) * 4294967296 + 2058054389) * 4294967296 + 1456859821) * 4294967296 + 2882886487), ((((((((((((((((((((8388592 * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 67108856) * 4294967296 + 4095) * 4294967296 + 4292870144) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 2047) * 4294967296 + 4293918720) * 4294967296 + 536870848) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 268435424) * 4294967296 + 16383) * 4294967296 + 4286578688)),
    (((((((((((((((((((((6740396 * 4294967296 + 3451083163) * 4294967296 + 1723021005) * 4294967296 + 1718459084) * 4294967296 + 3677723062) * 4294967296 + 1798532310) * 4294967296 + 1725541581) * 4294967296 + 3008994150) * 4294967296 + 3006713190) * 4294967296 + 1838861531) * 4294967296 + 899266155) * 4294967296 + 862770790) * 4294967296 + 3651980723) * 4294967296 + 1503356595) * 4294967296 + 919430765) * 4294967296 + 2597116725) * 4294967296 + 2578869043) * 4294967296 + 1825990361) * 4294967296 + 2899161945) * 4294967296 + 2607199030) * 4294967296 + 3446042010), (((((((((((((((((255 * 4294967296 + 4294836224) * 4294967296 + 67108863) * 4294967296 + 4294963200) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 33554428) * 4294967296 + 2047) * 4294967296 + 4294967295) * 4294967296 + 3758096384) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 1023) * 4294967296 + 4294443008) * 4294967296 + 268435455) * 4294967296 + 4294950912) * 4294967296 + 0)),
    (((((((((((((((((((((466495 * 4294967296 + 238845468) * 4294967296 + 2029795569) * 4294967296 + 4168213488) * 4294967296 + 3821527495) * 4294967296 + 2411958047) * 4294967296 + 2266906382) * 4294967296 + 1014897784) * 4294967296 + 4231590392) * 4294967296 + 1910763747) * 4294967296 + 3353462671) * 4294967296 + 3280936839) * 4294967296 + 507448892) * 4294967296 + 2115795196) * 4294967296 + 955381873) * 4294967296 + 3824214983) * 4294967296 + 3787952067) * 4294967296 + 2401208094) * 4294967296 + 1057897598) * 4294967296 + 477690936) * 4294967296 + 4059591139), (((((((((((((((((((8191 * 4294967296 + 4290772992) * 4294967296 + 255) * 4294967296 + 4294967295) * 4294967296 + 4227858432) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 1073741696) * 4294967296 + 0) * 4294967296 + 33554431) * 4294967296 + 4294965248) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 32767) * 4294967296 + 4278190080) * 4294967296 + 1023) * 4294967296 + 4294967295) * 4294967296 + 4026531840) * 4294967296 + 0) * 4294967296 + 0)),
    (0x0, 0x0),
    (((((((((((((((((((((7872463 * 4294967296 + 4030701536) * 4294967296 + 2134884606) * 4294967296 + 2139225343) * 4294967296 + 66715143) * 4294967296 + 4093382631) * 4294967296 + 4162834416) * 4294967296 + 1067442303) * 4294967296 + 1069612671) * 4294967296 + 2180841219) * 4294967296 + 4194174963) * 4294967296 + 4228900856) * 4294967296 + 533721151) * 4294967296 + 2682289983) * 4294967296 + 3237904257) * 4294967296 + 4244571129) * 4294967296 + 4261934076) * 4294967296 + 266860575) * 4294967296 + 3488628639) * 4294967296 + 3766435776) * 4294967296 + 4269769212), (((((((((((((((((2147483392 * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 65535) * 4294967296 + 4261412864) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 1) * 4294967296 + 4294966272) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0)),
    (((((((((((((((((((((8380431 * 4294967296 + 4290781183) * 4294967296 + 2151677696) * 4294967296 + 2147352831) * 4294967296 + 4227989496) * 4294967296 + 67104775) * 4294967296 + 4292874239) * 4294967296 + 3223322496) * 4294967296 + 1073676415) * 4294967296 + 4261478396) * 4294967296 + 33552387) * 4294967296 + 4293920767) * 4294967296 + 3759144896) * 4294967296 + 536838207) * 4294967296 + 4278222846) * 4294967296 + 16776193) * 4294967296 + 4294444031) * 4294967296 + 4027056096) * 4294967296 + 268419103) * 4294967296 + 4286595071) * 4294967296 + 8388096), (((((((((((((((((((8191 * 4294967296 + 4294967295) * 4294967296 + 2147483648) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 1073741823) * 4294967296 + 4294901760) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 32767) * 4294967296 + 4294967294) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0) * 4294967296 + 0))]

def g110C : List ColumnInfo := [(2,0,108,0,5), (4,0,106,0,5), (8,0,102,0,5), (64,0,46,0,5)]

def g110D6 (j : Nat) : Nat := if j = 0 then 0xe411f else 0

def g110L : Nat → Packing
  | 6 => (1, 0, 2, 0, 0, 1, 0, g110D6)
  | _ => emptyPacking

def g110I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none

def g110 : Forest := ⟨110, 6, fun i => (g110Y[i]?).getD (0,0), g110C, [[]], g110L, g110I⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110P6n0 : block g110 6 0 1 = true := by decide +kernel

theorem g110B6 : block g110 6 0 1 = true := g110P6n0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110T : checkedTables g110 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g110 0 0 0 = true)
  · exact (rfl : block g110 1 0 0 = true)
  · exact (rfl : block g110 2 0 0 = true)
  · exact (rfl : block g110 3 0 0 = true)
  · exact (rfl : block g110 4 0 0 = true)
  · exact (rfl : block g110 5 0 0 = true)
  · exact g110B6

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110G : graphValid g110 (boundsBefore K94) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low110 : Lower true (varsX 110) (graphGoal 110) 7 := lower_forest (g:=g110) (i:=0) (hints:=17831216) (before_sound K94 V94) g110G g110T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ForestCore

open ForestCore

def graph (x : Fin 8 → Bool) : Bool := (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 5 && x 6) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)

def coding : Fin 8 → Nat := ![3, 0, 2, 4, 7, 1, 5, 6]

def roots : List Sig := List.ofFn (fun i : Fin 8 => inputs.getD (coding i) zero)

def codedGraph : Sig := (((((((((((((((4294967295 * 4294967296 + 4294967295) * 4294967296 + 4294901758) * 4294967296 + 3431517320) * 4294967296 + 4294967295) * 4294967296 + 4294966524) * 4294967296 + 4294901758) * 4294967296 + 3431517320) * 4294967296 + 4294967295) * 4294967296 + 4294967295) * 4294967296 + 4294901758) * 4294967296 + 3431517320) * 4294967296 + 4294967295) * 4294967296 + 4294966524) * 4294967296 + 4294901758) * 4294967296 + 3431517320)

def pins : Finset Sig := {inputs.getD 0 zero, inputs.getD 4 zero, inputs.getD 7 zero}

def pinRow (r : Row) : Row := Fin.ofNat 512 (r.val &&& 110)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem wholeBound : Lower true roots codedGraph 10 := by
  have card : 7 + pins.card = 10 := by decide +kernel
  rw [← card]
  refine lower_slice (T := codedGraph) (G := graphGoal 110) (roots := roots)
    (other := varsX 110) (singles := pins) (by unfold proper; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold proper; decide +kernel) pinRow (by decide +kernel) ?_ ?_ ?_ 7 low110

  · intro a ha
    change a ∈ [inputs.getD 3 zero, inputs.getD 0 zero, inputs.getD 2 zero, inputs.getD 4 zero, inputs.getD 7 zero, inputs.getD 1 zero, inputs.getD 5 zero, inputs.getD 6 zero] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have he : rename pinRow (inputs.getD 3 zero) = (inputs.getD 3 zero) := by decide +kernel
      rw [he]
      exact Or.inl (List.mem_map_of_mem (by decide +kernel : (inputs.getD 3 zero) ∈ varsX 110))
    · have he : rename pinRow (inputs.getD 0 zero) = zero := by decide +kernel
      rw [he]
      exact Or.inr (Or.inl ⟨false, funext bit_zero⟩)
    · have he : rename pinRow (inputs.getD 2 zero) = (inputs.getD 2 zero) := by decide +kernel
      rw [he]
      exact Or.inl (List.mem_map_of_mem (by decide +kernel : (inputs.getD 2 zero) ∈ varsX 110))
    · have he : rename pinRow (inputs.getD 4 zero) = zero := by decide +kernel
      rw [he]
      exact Or.inr (Or.inl ⟨false, funext bit_zero⟩)
    · have he : rename pinRow (inputs.getD 7 zero) = zero := by decide +kernel
      rw [he]
      exact Or.inr (Or.inl ⟨false, funext bit_zero⟩)
    · have he : rename pinRow (inputs.getD 1 zero) = (inputs.getD 1 zero) := by decide +kernel
      rw [he]
      exact Or.inl (List.mem_map_of_mem (by decide +kernel : (inputs.getD 1 zero) ∈ varsX 110))
    · have he : rename pinRow (inputs.getD 5 zero) = (inputs.getD 5 zero) := by decide +kernel
      rw [he]
      exact Or.inl (List.mem_map_of_mem (by decide +kernel : (inputs.getD 5 zero) ∈ varsX 110))
    · have he : rename pinRow (inputs.getD 6 zero) = (inputs.getD 6 zero) := by decide +kernel
      rw [he]
      exact Or.inl (List.mem_map_of_mem (by decide +kernel : (inputs.getD 6 zero) ∈ varsX 110))
  · intro a ha
    simp only [pins, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · refine ⟨2, 3, by decide +kernel, ?_⟩
      have h : ∀ j : Fin 8, inputs.getD (coding j) zero ≠ inputs.getD 0 zero →
          bit 2 (inputs.getD (coding j) zero) = bit 3 (inputs.getD (coding j) zero) := by decide +kernel
      intro v hv hn
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
      exact h j hn
    · refine ⟨64, 80, by decide +kernel, ?_⟩
      have h : ∀ j : Fin 8, inputs.getD (coding j) zero ≠ inputs.getD 4 zero →
          bit 64 (inputs.getD (coding j) zero) = bit 80 (inputs.getD (coding j) zero) := by decide +kernel
      intro v hv hn
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
      exact h j hn
    · refine ⟨64, 192, by decide +kernel, ?_⟩
      have h : ∀ j : Fin 8, inputs.getD (coding j) zero ≠ inputs.getD 7 zero →
          bit 64 (inputs.getD (coding j) zero) = bit 192 (inputs.getD (coding j) zero) := by decide +kernel
      intro v hv hn
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
      exact h j hn
  · intro a ha
    simp only [pins, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · have he : rename pinRow (inputs.getD 0 zero) = zero := by decide +kernel
      rw [he]
      exact ⟨false, funext bit_zero⟩
    · have he : rename pinRow (inputs.getD 4 zero) = zero := by decide +kernel
      rw [he]
      exact ⟨false, funext bit_zero⟩
    · have he : rename pinRow (inputs.getD 7 zero) = zero := by decide +kernel
      rw [he]
      exact ⟨false, funext bit_zero⟩

def sampleInput (r : Row) (i : Fin 8) : Bool := bit r (inputs.getD (coding i) zero)

theorem sampledInput (r : Row) : List.ofFn (sampleInput r) = roots.map (bit r) := by
  rw [roots, List.map_ofFn]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem sampleCorrect : ∀ r : Row, bit r codedGraph = graph (sampleInput r) := by decide +kernel

def signedNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

theorem binaryLower (C : Circuit) (fit : FanInTwo C)
    (comp : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = graph x) :
    10 ≤ C.gates.countP (fun g => !signedNot g) := by
  have goalEq : (execute C.gates roots).getD C.output zero = codedGraph := by
    apply bit_ext
    intro r
    rw [← b_read, execute_bits _ _ _ (fun g hg => (fit g hg).1), ← sampledInput]
    exact (comp (sampleInput r)).trans (sampleCorrect r).symm
  have out := get_rep (u := true) (execute C.gates roots) C.output
  rw [goalEq] at out
  unfold ForestCore.Repr at out
  have pg : bit 0 codedGraph = false := by decide +kernel
  rw [nrm_id pg] at out
  have properGoal : proper codedGraph := by unfold proper; decide +kernel
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := true) C.gates roots fit (by simp) properGoal
    (out.resolve_right (fun h => h properGoal))
  change k ≤ C.gates.countP (fun g => !signedNot g) at hk
  rw [nrm_map (by decide +kernel : roots.all plainWord = true)] at sub
  have step := list_run run S.toList (Finset.nodup_toList _) (by simp)
  have ready : supply true (roots.map observe) (S.toList.map observe) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, bank, reach, hit, paid⟩ := contraction (observe_proper properGoal) step _ Reach.start ready
  have lower := wholeBound q bank reach hit
  omega

def witness : List Gate := [⟨.or, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [7, 14]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [12, 17]⟩]

theorem witnessBasis : ∀ g ∈ witness,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨witness, 18⟩ (List.ofFn x) = graph x := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem graph_correct : ∀ x : Fin 8 → Bool, graph x = decide (∃ i < ([0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 5, 6, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 5, 6, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 5, 6, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  decide +kernel

end PEqualNP.Outside.L_meta_14588

open PEqualNP.Outside.L_meta_14588 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_14588 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 5, 6, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 5, 6, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 5, 6, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 5, 6, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 5, 6, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 5, 6, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o legal _oneNot computes
  by_cases hnot : ∃ g ∈ gates, g.op = GateOp.not
  · have fit : FanInTwo ⟨gates, o⟩ := by
      intro g hg
      exact (legal g hg)
    have paid := binaryLower ⟨gates, o⟩ fit (fun x => (computes x).trans (graph_correct x).symm)
    change 10 ≤ gates.countP (fun g => !signedNot g) at paid
    obtain ⟨g, hg, hop⟩ := hnot
    have extra : gates.countP (fun t => !signedNot t) < gates.length := by
      by_contra! large
      have allNot := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length large) g hg
      simp [signedNot, hop] at allNot
    have hw : witness.length = 11 := rfl
    exact ⟨witness, 18, witnessBasis, by omega, fun x => (witnessCorrect x).trans (graph_correct x)⟩
  · refine ⟨gates, o, ?_, le_rfl, computes⟩
    intro g hg
    obtain ⟨ops, hlen⟩ := legal g hg
    exact ⟨ops.imp_right (fun h => h.resolve_right (fun hn => hnot ⟨g, hg, hn⟩)), hlen⟩
