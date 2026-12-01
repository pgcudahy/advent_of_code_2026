import Std.Data.HashMap

def parseInput (input : String) : List Nat := input
  |>.split '\n'
  |>.filterMap (fun s => s.toString.toNat?)
  |>.toList

-- Part 1
-- What do you get if you multiply together the three IDs
-- which appear most often?

def countIds (ids : List Nat) : Std.HashMap Nat Nat := ids
  |>.foldl (fun (acc : Std.HashMap Nat Nat) id =>
  acc.insert id ((acc.getD id 0) + 1))
  {}

def counts (input : String) : Nat := input
  |> parseInput
  |> countIds
  |>.toArray
  |>.qsort (fun a b => a.2 > b.2)
  |>.toList
  |>.take 3
  |>.map (fun x => x.1)
  |>.foldl (init := 1) (fun acc id => acc * id)

#eval show IO Unit from do
  let path : System.FilePath := "AdventOfCode2026/input/day_1.txt"
  if ← path.pathExists then
    (← IO.FS.readFile path)
      |> counts
      |> IO.println
  else
    IO.println "Skipping evaluation: no puzzle input"

-- Part 2
-- What do you get if you multiply together the three IDs
-- which appear least often?

def counts2 (input : String) : Nat := input
  |> parseInput
  |> countIds
  |>.toArray
  |>.qsort (fun a b => a.2 < b.2)
  |>.toList
  |>.take 3
  |>.map (fun x => x.1)
  |>.foldl (init := 1) (fun acc id => acc * id)

#eval show IO Unit from do
  let path : System.FilePath := "AdventOfCode2026/input/day_1.txt"
  if ← path.pathExists then
    (← IO.FS.readFile path)
      |> counts2
      |> IO.println
  else
    IO.println "Skipping evaluation: no puzzle input"

-- Prove it!
-- Specify that the count is how many times an ID appears in a list
def frequency (ids : List Nat) (id : Nat) : Nat :=
  (ids.filter (· == id)).length

-- An empty list has a count of 0
theorem frequency_empty (id : Nat) :
  frequency [] id = 0 := by
  rfl

-- Adding a Nat id to a list increments its frequency by 1
theorem frequency_cons_same (ids : List Nat) (id : Nat) :
  frequency (id :: ids) id = frequency ids id + 1 := by
  unfold frequency
  -- ⊢ (List.filter (fun x => x == id) (id :: ids)).length =
  --   (List.filter (fun x => x == id) ids).length + 1
  -- lemma 1: filtering a non-empty list is the same as filtering its tail and prepending the head if predicate is true
  simp only [List.filter_cons]
  -- ⊢ (if (id == id) = true then
  --   id :: List.filter (fun x => x == id) ids else List.filter (fun x => x == id) ids).length =
  --   (List.filter (fun x => x == id) ids).length + 1
  -- lemma 2: (id == id) = true and "if true" only evaluates to the first branch
  simp only [beq_self_eq_true]
  simp only [ite_true]
  -- ⊢ (id :: List.filter (fun x => x == id) ids).length = (List.filter (fun x => x == id) ids).length + 1
  -- lemma 3: prepending an element to a list has the same length as the length of the list plus 1
  simp only [List.length_cons]

-- Adding a Nat to the list that is not equal to id does not change the frequency count of id
theorem frequency_cons_different (ids : List Nat) (id x : Nat) (h : x ≠ id) :
  frequency (x :: ids) id = frequency ids id := by
  unfold frequency
  -- ⊢ (List.filter (fun x => x == id) (x :: ids)).length = (List.filter (fun x => x == id) ids).length
  -- lemma 1: filtering a non-empty list is the same as filtering its tail and prepending the head if predicate is true
  simp only [List.filter_cons]
  -- ⊢ (if (x == id) = true then
  --   x :: List.filter (fun x => x == id) ids else List.filter (fun x => x == id) ids).length =
  --   (List.filter (fun x => x == id) ids).length
  -- lemma 2: the propositional inequality of x ≠ id implies that Boolean equality is false
  have hFalse : (x == id) = false :=
    beq_eq_false_iff_ne.mpr h
  simp only [hFalse]
  -- ⊢ (if false = true then
  --   x :: List.filter (fun x => x == id) ids else List.filter (fun x => x == id) ids).length =
  --   (List.filter (fun x => x == id) ids).length
  -- lemma 3: the preposition (false = true) is False : Prop
  simp only [Bool.false_eq_true]
  -- ⊢ (if False then
  --   x :: List.filter (fun x => x == id) ids
  --   else List.filter (fun x => x == id) ids).length = (List.filter (fun x => x == id) ids).length
  -- lemma 4: "if false" only evaluates to the else branch and
  --   List.filter (fun x => x == id) ids).length = (List.filter (fun x => x == id) ids).length
  --   holds by reflexivity
  simp only [ite_false]

-- For all list of Nats called ids and any element id,
-- the foldl in CountIds increases correctly
theorem countIds_acc_correct (ids : List Nat) (id : Nat) (acc : Std.HashMap Nat Nat) :
  (ids.foldl (fun m x => m.insert x (m.getD x 0 + 1)) acc).getD id 0 =
  acc.getD id 0 + frequency ids id := by
  -- break it into cases where the accumulator starts at nil, or not
  induction ids generalizing acc with
    | nil =>
      -- ⊢ (List.foldl (fun m x => m.insert x (m.getD x 0 + 1)) acc []).getD id 0 = acc.getD id 0 + frequency [] id
      -- lemma 1: We've already proved above that frequency [] id = 0
      simp only [frequency_empty]
      -- ⊢ (List.foldl (fun m x => m.insert x (m.getD x 0 + 1)) acc []).getD id 0 = acc.getD id 0 + 0
      -- lemma 2: a left fold over an empty list returns the initial value of the accumulator
      simp only [List.foldl_nil]
      -- ⊢ acc.getD id 0 = acc.getD id 0 + 0
      -- lemma 3: (n: Nat + 0) = n
      simp only [Nat.add_zero]
    | cons x xs ih =>
      -- ⊢ (List.foldl (fun m x => m.insert x (m.getD x 0 + 1)) acc (x :: xs)).getD id 0 =
      --   acc.getD id 0 + frequency (x :: xs) id
      by_cases h : x = id
      · -- Case 1: h : x = id
        -- ⊢ (List.foldl (fun m x => m.insert x (m.getD x 0 + 1)) acc (x :: xs)).getD id 0 =
        --   acc.getD id 0 + frequency (x :: xs) id
        -- lemma 4: rewrite x as id
        rw [h]
        -- ⊢ (List.foldl (fun m x => m.insert x (m.getD x 0 + 1)) acc (id :: xs)).getD id 0 =
        --   acc.getD id 0 + frequency (id :: xs) id
        -- lemma 5: we already showed that frequency (id :: ids) id = frequency ids id + 1
        simp only [frequency_cons_same]
        -- ⊢ (List.foldl (fun m x => m.insert x (m.getD x 0 + 1)) acc (id :: xs)).getD id 0 =
        --   acc.getD id 0 + (frequency xs id + 1)
        -- lemma 6: represent the left fold as after the first step with the initial accumulator now
        --  the same as if the function was applied once and folding over the tail of the list
        simp only [List.foldl_cons]
        -- ⊢ (List.foldl (fun m x => m.insert x (m.getD x 0 + 1)) (acc.insert id (acc.getD id 0 + 1)) xs).getD id 0 =
        --   acc.getD id 0 + (frequency xs id + 1)
        -- lemma 7: rewrite using the induction hypothesis
        rw [ih (acc.insert id (acc.getD id 0 + 1))]
        -- ⊢ (acc.insert id (acc.getD id 0 + 1)).getD id 0 + frequency xs id = acc.getD id 0 + (frequency xs id + 1)
        -- lemma 8: inserting then getting value v into a hashmap equals v
        --   acc.insert id (acc.getD id 0 + 1)).getD id 0 reduces to acc.getD id 0 + 1, overall becomes
        --   acc.getD id 0 + 1 + frequency xs id = acc.getD id 0 + (frequency xs id + 1)
        simp only [Std.HashMap.getD_insert_self]
        -- ⊢ acc.getD id 0 + 1 + frequency xs id = acc.getD id 0 + (frequency xs id + 1)
        -- lemma 9: rewrite with associative and communitive properties
        rw [Nat.add_assoc]
        rw [Nat.add_comm (frequency xs id)]
      · -- Case 2: h : x ≠ id
        -- ⊢ (List.foldl (fun m x => m.insert x (m.getD x 0 + 1)) acc (x :: xs)).getD id 0 =
        --   acc.getD id 0 + frequency (x :: xs) id
        -- lemma 10: we've proven that frequency (x :: ids) id = frequency ids id
        rw [frequency_cons_different xs id x h]
        -- ⊢ (List.foldl (fun m x => m.insert x (m.getD x 0 + 1)) acc (x :: xs)).getD id 0 =
        --   acc.getD id 0 + frequency xs id
        -- lemma 11: represent the left fold as after the first step with the initial accumulator now
        --  the same as if the function was applied once and folding over the tail of the list
        simp only [List.foldl_cons]
        -- ⊢ (List.foldl (fun m x => m.insert x (m.getD x 0 + 1)) (acc.insert x (acc.getD x 0 + 1)) xs).getD id 0 =
        --   acc.getD id 0 + frequency xs id
        -- lemma 12: rewrite using the induction hypothesis
        rw [ih (acc.insert x (acc.getD x 0 + 1))]
        -- ⊢ (acc.insert x (acc.getD x 0 + 1)).getD id 0 + frequency xs id =
        --   acc.getD id 0 + frequency xs id
        -- lemma 8: frequency xs id on both sides cancels
        simp only [Nat.add_right_cancel_iff]
        -- ⊢ (acc.insert x (acc.getD x 0 + 1)).getD id 0 = acc.getD id 0
        -- lemma 9: if you insert key x, then get y, if x == y you get x, else y
        simp only [Std.HashMap.getD_insert]
        -- ⊢ (if (x == id) = true then acc.getD x 0 + 1 else acc.getD id 0) = acc.getD id 0
        -- lemma 10: we've already declared x ≠ id, turn it into a boolean false
        have hFalse : (x == id) = false :=
          beq_eq_false_iff_ne.mpr h
        simp only [hFalse]
        -- ⊢ (if false = true then acc.getD x 0 + 1 else acc.getD id 0) = acc.getD id 0
        -- lemma 11: the preposition (false = true) is False : Prop
        simp only [Bool.false_eq_true]
        -- ⊢ (if False then acc.getD x 0 + 1 else acc.getD id 0) = acc.getD id 0
        -- lemma 12: "if false" only evaluates to the else branch and
        --   List.filter (fun x => x == id) ids).length = (List.filter (fun x => x == id) ids).length
        --   holds by reflexivity
        simp only [ite_false]

-- For all list of Nats called ids and any element id,
-- countIDs produces a hash map with key id and value of its frequency in the original list
theorem countIds_correct (ids : List Nat) (id : Nat) :
  (countIds ids).getD id 0 = frequency ids id := by
  unfold countIds
  -- ⊢ (List.foldl (fun acc id => acc.insert id (acc.getD id 0 + 1)) ∅ ids).getD id 0 = frequency ids id
  -- lemma 1: rewrite using the more general countIds_acc_correct
  rw [countIds_acc_correct ids id ∅]
  -- ⊢ ∅.getD id 0 + frequency ids id = frequency ids id
  -- lemma 2: getD from an empty hashmap returns the fallback
  simp only [Std.HashMap.getD_empty]
  -- ⊢ 0 + frequency ids id = frequency ids id
  -- lemma 3: 0 + n = n
  simp only [Nat.zero_add]

#print axioms countIds_correct
