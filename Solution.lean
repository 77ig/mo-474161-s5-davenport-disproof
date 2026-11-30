/-
SPDX-License-Identifier: MIT
-/
module

public import Init

@[expose] public section

namespace Mo474161

/-- A permutation of `Fin 5`, given by a function together with its two-sided inverse. -/
structure Perm5 where
  toFun : Fin 5 → Fin 5
  invFun : Fin 5 → Fin 5
  left_inv : ∀ x : Fin 5, invFun (toFun x) = x
  right_inv : ∀ x : Fin 5, toFun (invFun x) = x

/-- The identity permutation on `Fin 5`. -/
def Perm5.id : Perm5 where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition of two permutations: `(Perm5.mul p q).toFun x = p.toFun (q.toFun x)`. -/
def Perm5.mul (p q : Perm5) : Perm5 where
  toFun := fun x => p.toFun (q.toFun x)
  invFun := fun x => q.invFun (p.invFun x)
  left_inv := fun x => by simp [p.left_inv, q.left_inv]
  right_inv := fun x => by simp [p.right_inv, q.right_inv]

/-- Product of a list of permutations. -/
def Perm5.prod : List Perm5 → Perm5
  | [] => Perm5.id
  | g :: gs => Perm5.mul g (Perm5.prod gs)

/-- Number of inversions `(i, j)` with `i < j` and `p.toFun j < p.toFun i`. -/
def Perm5.inversions (p : Perm5) : Nat :=
  ((List.finRange 5).map fun i =>
    ((List.finRange 5).filter fun j => decide (i < j ∧ p.toFun j < p.toFun i)).length).sum

/-- Sign of a permutation: `1` if it has an even number of inversions, `-1` if odd. -/
def Perm5.sign (p : Perm5) : Int :=
  if p.inversions % 2 = 0 then 1 else -1

/-- `b` is a subpermutation of `a` if `b` is a permutation of some sublist of `a`. -/
def Subperm {α : Type} (b a : List α) : Prop :=
  ∃ l : List α, List.Perm b l ∧ List.Sublist l a

end Mo474161

end

namespace Mo474161

private def f0 : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩ => ⟨3, by decide⟩

private def f0Inv : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩ => ⟨3, by decide⟩

private def f1 : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩ => ⟨1, by decide⟩

private def f1Inv : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨4, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩ | ⟨4, _⟩ => ⟨3, by decide⟩

private def f2 : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨4, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨1, by decide⟩

private def f2Inv : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨4, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨0, by decide⟩

private def f3 : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩ | ⟨4, _⟩ => ⟨4, by decide⟩

private def f3Inv : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩ | ⟨4, _⟩ => ⟨4, by decide⟩

private def f4 : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨3, by decide⟩

private def f4Inv : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩ => ⟨2, by decide⟩

private def lehmer4 (a b c d : Fin 5) : Nat :=
  let d0 := a.val
  let d1 := b.val - (if a.val < b.val then 1 else 0)
  let d2 := c.val - (if a.val < c.val then 1 else 0) - (if b.val < c.val then 1 else 0)
  let d3 := d.val - (if a.val < d.val then 1 else 0) - (if b.val < d.val then 1 else 0) - (if c.val < d.val then 1 else 0)
  d0 * 24 + d1 * 6 + d2 * 2 + d3

private def stateOf (c0 c1 c2 c3 c4 : Nat) : Nat :=
  c0 + 6 * (c1 + 2 * (c2 + 2 * (c3 + 2 * c4)))

private def dup4 (a b c d : Fin 5) : Bool :=
  a == b || a == c || a == d || b == c || b == d || c == d

private def validMask0 : Nat := 38985286316542769292061308895

private def validMask1 : Nat := 1218894807911759039900676159

private def validMask2 : Nat := 19338091899991295482925055

private def validMask3 : Nat := 4722366201394685280255

private def validMask4 : Nat := 281474976710655

private def mulG0 : Nat → Nat
  | 0 => 31
  | 1 => 30
  | 2 => 34
  | 3 => 35
  | 4 => 32
  | 5 => 33
  | 6 => 25
  | 7 => 24
  | 8 => 28
  | 9 => 29
  | 10 => 26
  | 11 => 27
  | 12 => 44
  | 13 => 45
  | 14 => 42
  | 15 => 43
  | 16 => 47
  | 17 => 46
  | 18 => 38
  | 19 => 39
  | 20 => 36
  | 21 => 37
  | 22 => 41
  | 23 => 40
  | 24 => 55
  | 25 => 54
  | 26 => 58
  | 27 => 59
  | 28 => 56
  | 29 => 57
  | 30 => 49
  | 31 => 48
  | 32 => 52
  | 33 => 53
  | 34 => 50
  | 35 => 51
  | 36 => 68
  | 37 => 69
  | 38 => 66
  | 39 => 67
  | 40 => 71
  | 41 => 70
  | 42 => 62
  | 43 => 63
  | 44 => 60
  | 45 => 61
  | 46 => 65
  | 47 => 64
  | 48 => 1
  | 49 => 0
  | 50 => 4
  | 51 => 5
  | 52 => 2
  | 53 => 3
  | 54 => 7
  | 55 => 6
  | 56 => 10
  | 57 => 11
  | 58 => 8
  | 59 => 9
  | 60 => 18
  | 61 => 19
  | 62 => 20
  | 63 => 21
  | 64 => 22
  | 65 => 23
  | 66 => 12
  | 67 => 13
  | 68 => 14
  | 69 => 15
  | 70 => 16
  | 71 => 17
  | 72 => 104
  | 73 => 105
  | 74 => 102
  | 75 => 103
  | 76 => 107
  | 77 => 106
  | 78 => 110
  | 79 => 111
  | 80 => 108
  | 81 => 109
  | 82 => 113
  | 83 => 112
  | 84 => 96
  | 85 => 97
  | 86 => 98
  | 87 => 99
  | 88 => 100
  | 89 => 101
  | 90 => 117
  | 91 => 116
  | 92 => 119
  | 93 => 118
  | 94 => 114
  | 95 => 115
  | 96 => 80
  | 97 => 81
  | 98 => 78
  | 99 => 79
  | 100 => 83
  | 101 => 82
  | 102 => 86
  | 103 => 87
  | 104 => 84
  | 105 => 85
  | 106 => 89
  | 107 => 88
  | 108 => 72
  | 109 => 73
  | 110 => 74
  | 111 => 75
  | 112 => 76
  | 113 => 77
  | 114 => 93
  | 115 => 92
  | 116 => 95
  | 117 => 94
  | 118 => 90
  | 119 => 91
  | _ => 0

private def mulG1 : Nat → Nat
  | 0 => 75
  | 1 => 74
  | 2 => 77
  | 3 => 76
  | 4 => 72
  | 5 => 73
  | 6 => 85
  | 7 => 84
  | 8 => 88
  | 9 => 89
  | 10 => 86
  | 11 => 87
  | 12 => 91
  | 13 => 90
  | 14 => 94
  | 15 => 95
  | 16 => 92
  | 17 => 93
  | 18 => 78
  | 19 => 79
  | 20 => 80
  | 21 => 81
  | 22 => 82
  | 23 => 83
  | 24 => 15
  | 25 => 14
  | 26 => 17
  | 27 => 16
  | 28 => 12
  | 29 => 13
  | 30 => 9
  | 31 => 8
  | 32 => 11
  | 33 => 10
  | 34 => 6
  | 35 => 7
  | 36 => 23
  | 37 => 22
  | 38 => 21
  | 39 => 20
  | 40 => 19
  | 41 => 18
  | 42 => 2
  | 43 => 3
  | 44 => 0
  | 45 => 1
  | 46 => 5
  | 47 => 4
  | 48 => 61
  | 49 => 60
  | 50 => 64
  | 51 => 65
  | 52 => 62
  | 53 => 63
  | 54 => 51
  | 55 => 50
  | 56 => 53
  | 57 => 52
  | 58 => 48
  | 59 => 49
  | 60 => 70
  | 61 => 71
  | 62 => 67
  | 63 => 66
  | 64 => 69
  | 65 => 68
  | 66 => 56
  | 67 => 57
  | 68 => 54
  | 69 => 55
  | 70 => 59
  | 71 => 58
  | 72 => 115
  | 73 => 114
  | 74 => 118
  | 75 => 119
  | 76 => 116
  | 77 => 117
  | 78 => 101
  | 79 => 100
  | 80 => 99
  | 81 => 98
  | 82 => 97
  | 83 => 96
  | 84 => 112
  | 85 => 113
  | 86 => 109
  | 87 => 108
  | 88 => 111
  | 89 => 110
  | 90 => 106
  | 91 => 107
  | 92 => 103
  | 93 => 102
  | 94 => 105
  | 95 => 104
  | 96 => 36
  | 97 => 37
  | 98 => 38
  | 99 => 39
  | 100 => 40
  | 101 => 41
  | 102 => 26
  | 103 => 27
  | 104 => 24
  | 105 => 25
  | 106 => 29
  | 107 => 28
  | 108 => 32
  | 109 => 33
  | 110 => 30
  | 111 => 31
  | 112 => 35
  | 113 => 34
  | 114 => 46
  | 115 => 47
  | 116 => 43
  | 117 => 42
  | 118 => 45
  | 119 => 44
  | _ => 0

private def mulG2 : Nat → Nat
  | 0 => 101
  | 1 => 100
  | 2 => 99
  | 3 => 98
  | 4 => 97
  | 5 => 96
  | 6 => 115
  | 7 => 114
  | 8 => 118
  | 9 => 119
  | 10 => 116
  | 11 => 117
  | 12 => 109
  | 13 => 108
  | 14 => 112
  | 15 => 113
  | 16 => 110
  | 17 => 111
  | 18 => 103
  | 19 => 102
  | 20 => 106
  | 21 => 107
  | 22 => 104
  | 23 => 105
  | 24 => 23
  | 25 => 22
  | 26 => 21
  | 27 => 20
  | 28 => 19
  | 29 => 18
  | 30 => 17
  | 31 => 16
  | 32 => 15
  | 33 => 14
  | 34 => 13
  | 35 => 12
  | 36 => 11
  | 37 => 10
  | 38 => 9
  | 39 => 8
  | 40 => 7
  | 41 => 6
  | 42 => 5
  | 43 => 4
  | 44 => 3
  | 45 => 2
  | 46 => 1
  | 47 => 0
  | 48 => 91
  | 49 => 90
  | 50 => 94
  | 51 => 95
  | 52 => 92
  | 53 => 93
  | 54 => 77
  | 55 => 76
  | 56 => 75
  | 57 => 74
  | 58 => 73
  | 59 => 72
  | 60 => 88
  | 61 => 89
  | 62 => 85
  | 63 => 84
  | 64 => 87
  | 65 => 86
  | 66 => 82
  | 67 => 83
  | 68 => 79
  | 69 => 78
  | 70 => 81
  | 71 => 80
  | 72 => 67
  | 73 => 66
  | 74 => 70
  | 75 => 71
  | 76 => 68
  | 77 => 69
  | 78 => 53
  | 79 => 52
  | 80 => 51
  | 81 => 50
  | 82 => 49
  | 83 => 48
  | 84 => 64
  | 85 => 65
  | 86 => 61
  | 87 => 60
  | 88 => 63
  | 89 => 62
  | 90 => 58
  | 91 => 59
  | 92 => 55
  | 93 => 54
  | 94 => 57
  | 95 => 56
  | 96 => 43
  | 97 => 42
  | 98 => 46
  | 99 => 47
  | 100 => 44
  | 101 => 45
  | 102 => 29
  | 103 => 28
  | 104 => 27
  | 105 => 26
  | 106 => 25
  | 107 => 24
  | 108 => 40
  | 109 => 41
  | 110 => 37
  | 111 => 36
  | 112 => 39
  | 113 => 38
  | 114 => 34
  | 115 => 35
  | 116 => 31
  | 117 => 30
  | 118 => 33
  | 119 => 32
  | _ => 0

private def mulG3 : Nat → Nat
  | 0 => 24
  | 1 => 25
  | 2 => 26
  | 3 => 27
  | 4 => 28
  | 5 => 29
  | 6 => 30
  | 7 => 31
  | 8 => 32
  | 9 => 33
  | 10 => 34
  | 11 => 35
  | 12 => 36
  | 13 => 37
  | 14 => 38
  | 15 => 39
  | 16 => 40
  | 17 => 41
  | 18 => 42
  | 19 => 43
  | 20 => 44
  | 21 => 45
  | 22 => 46
  | 23 => 47
  | 24 => 0
  | 25 => 1
  | 26 => 2
  | 27 => 3
  | 28 => 4
  | 29 => 5
  | 30 => 6
  | 31 => 7
  | 32 => 8
  | 33 => 9
  | 34 => 10
  | 35 => 11
  | 36 => 12
  | 37 => 13
  | 38 => 14
  | 39 => 15
  | 40 => 16
  | 41 => 17
  | 42 => 18
  | 43 => 19
  | 44 => 20
  | 45 => 21
  | 46 => 22
  | 47 => 23
  | 48 => 54
  | 49 => 55
  | 50 => 56
  | 51 => 57
  | 52 => 58
  | 53 => 59
  | 54 => 48
  | 55 => 49
  | 56 => 50
  | 57 => 51
  | 58 => 52
  | 59 => 53
  | 60 => 62
  | 61 => 63
  | 62 => 60
  | 63 => 61
  | 64 => 65
  | 65 => 64
  | 66 => 68
  | 67 => 69
  | 68 => 66
  | 69 => 67
  | 70 => 71
  | 71 => 70
  | 72 => 78
  | 73 => 79
  | 74 => 80
  | 75 => 81
  | 76 => 82
  | 77 => 83
  | 78 => 72
  | 79 => 73
  | 80 => 74
  | 81 => 75
  | 82 => 76
  | 83 => 77
  | 84 => 86
  | 85 => 87
  | 86 => 84
  | 87 => 85
  | 88 => 89
  | 89 => 88
  | 90 => 92
  | 91 => 93
  | 92 => 90
  | 93 => 91
  | 94 => 95
  | 95 => 94
  | 96 => 102
  | 97 => 103
  | 98 => 104
  | 99 => 105
  | 100 => 106
  | 101 => 107
  | 102 => 96
  | 103 => 97
  | 104 => 98
  | 105 => 99
  | 106 => 100
  | 107 => 101
  | 108 => 110
  | 109 => 111
  | 110 => 108
  | 111 => 109
  | 112 => 113
  | 113 => 112
  | 114 => 116
  | 115 => 117
  | 116 => 114
  | 117 => 115
  | 118 => 119
  | 119 => 118
  | _ => 0

private def mulG4 : Nat → Nat
  | 0 => 28
  | 1 => 29
  | 2 => 25
  | 3 => 24
  | 4 => 27
  | 5 => 26
  | 6 => 42
  | 7 => 43
  | 8 => 44
  | 9 => 45
  | 10 => 46
  | 11 => 47
  | 12 => 31
  | 13 => 30
  | 14 => 34
  | 15 => 35
  | 16 => 32
  | 17 => 33
  | 18 => 37
  | 19 => 36
  | 20 => 40
  | 21 => 41
  | 22 => 38
  | 23 => 39
  | 24 => 4
  | 25 => 5
  | 26 => 1
  | 27 => 0
  | 28 => 3
  | 29 => 2
  | 30 => 18
  | 31 => 19
  | 32 => 20
  | 33 => 21
  | 34 => 22
  | 35 => 23
  | 36 => 7
  | 37 => 6
  | 38 => 10
  | 39 => 11
  | 40 => 8
  | 41 => 9
  | 42 => 13
  | 43 => 12
  | 44 => 16
  | 45 => 17
  | 46 => 14
  | 47 => 15
  | 48 => 102
  | 49 => 103
  | 50 => 104
  | 51 => 105
  | 52 => 106
  | 53 => 107
  | 54 => 96
  | 55 => 97
  | 56 => 98
  | 57 => 99
  | 58 => 100
  | 59 => 101
  | 60 => 110
  | 61 => 111
  | 62 => 108
  | 63 => 109
  | 64 => 113
  | 65 => 112
  | 66 => 116
  | 67 => 117
  | 68 => 114
  | 69 => 115
  | 70 => 119
  | 71 => 118
  | 72 => 55
  | 73 => 54
  | 74 => 58
  | 75 => 59
  | 76 => 56
  | 77 => 57
  | 78 => 49
  | 79 => 48
  | 80 => 52
  | 81 => 53
  | 82 => 50
  | 83 => 51
  | 84 => 68
  | 85 => 69
  | 86 => 66
  | 87 => 67
  | 88 => 71
  | 89 => 70
  | 90 => 62
  | 91 => 63
  | 92 => 60
  | 93 => 61
  | 94 => 65
  | 95 => 64
  | 96 => 79
  | 97 => 78
  | 98 => 82
  | 99 => 83
  | 100 => 80
  | 101 => 81
  | 102 => 73
  | 103 => 72
  | 104 => 76
  | 105 => 77
  | 106 => 74
  | 107 => 75
  | 108 => 92
  | 109 => 93
  | 110 => 90
  | 111 => 91
  | 112 => 95
  | 113 => 94
  | 114 => 86
  | 115 => 87
  | 116 => 84
  | 117 => 85
  | 118 => 89
  | 119 => 88
  | _ => 0

private def maskP : Nat → Nat
  | 0 => 1
  | 1 => 49517602752583292465679695880
  | 2 => 52309201705997621791213748224
  | 3 => 26628407664866691493908185088
  | 4 => 20629211721395284692419215360
  | 5 => 52386572654081680842187341824
  | 6 => 49523647381104904859585347584
  | 7 => 24770892405086993225256796160
  | 8 => 25580873299433704646009421952
  | 9 => 52309012580213503717049107456
  | 10 => 52385174833027434124037587968
  | 11 => 26783147827266187386014400512
  | 12 => 26628407517238871630563770368
  | 13 => 52385173920061077771031412736
  | 14 => 52309163917842386797188874240
  | 15 => 25583385598105362540498255872
  | 16 => 20435685006244928080720175104
  | 17 => 49904459014427723345122885632
  | 18 => 49831922589034980954054066176
  | 19 => 25532516281340433209547031040
  | 20 => 26783225727641265864454438912
  | 21 => 49909483954062582879421988864
  | 22 => 49833132722967733964464259072
  | 23 => 25387444573090631468625952768
  | 24 => 49522437274693669513016115200
  | 25 => 24770892995382803583928893440
  | 26 => 25544605077288793801756772352
  | 27 => 52309012802114864556848185344
  | 28 => 49904459060977207819821908224
  | 29 => 25389862576989807285821769728
  | 30 => 19807042989749325833208594448
  | 31 => 51993481649985971545763217410
  | 32 => 52385373442202220872337457152
  | 33 => 26783225155720106818228191232
  | 34 => 25389957480802071126362554368
  | 35 => 52309466111971474292080640000
  | 36 => 52309466111971456699894595584
  | 37 => 26783225598441964587257430016
  | 38 => 25542187687041059383328899072
  | 39 => 49923801866597892133549507584
  | 40 => 49827086581236646911848480768
  | 41 => 25544605519936352072535244800
  | 42 => 25583385593493676516697964544
  | 43 => 49928836174439451380120813568
  | 44 => 51999527459711764574811193344
  | 45 => 25542187687041094567696793600
  | 46 => 25532516280475180230650232832
  | 47 => 49517602752006919674316996608
  | 48 => 24758801376291646232839847940
  | 49 => 39614081257132168796771975200
  | 50 => 49909493096153675651788832768
  | 51 => 26783225598730230152076197888
  | 52 => 25544700138186612649278570496
  | 53 => 52309466148756788121863979008
  | 54 => 51999527459675665409383596032
  | 55 => 24770892405086993225256796160
  | 56 => 25571201316119369479825129984
  | 57 => 52385173920061077771031412736
  | 58 => 52385175091429344043773984768
  | 59 => 25390467477953456171292557312
  | 60 => 25544605077286506817567852544
  | 61 => 49904459356124809533964943616
  | 62 => 52386572948653142852824465408
  | 63 => 25580967764912868558691631104
  | 64 => 25545210148866854951000768512
  | 65 => 52307803581147435458032041984
  | 66 => 52309012802114952517786796032
  | 67 => 26821230747413528228673882112
  | 68 => 25390467478223707333306875904
  | 69 => 52386572653505220081287692288
  | 70 => 49831923797148123183574417408
  | 71 => 25571201887967874189260750848
  | 72 => 52309466222543764416702185472
  | 73 => 26783225750915833575812104192
  | 74 => 25544605538383051066267664896
  | 75 => 52404517906844517520149315648
  | 76 => 49831923502576675045670649856
  | 77 => 25544605538383096421122342912
  | 78 => 26783147827266187386014400512
  | 79 => 52386383832668910352974480384
  | 80 => 49909483658914677700069163008
  | 81 => 25583385594646589230581547008
  | 82 => 25387445163386440384222601216
  | 83 => 49827088066343664294148767744
  | 84 => 52386572921127141941081800704
  | 85 => 25544605538383051087742500864
  | 86 => 25583290560554195364098344960
  | 87 => 52380339139547682496596410624
  | 88 => 52302968136123394110714281984
  | 89 => 25544605667510295866119421952
  | 90 => 25544605667798535038364155904
  | 91 => 52302968136123393423519531008
  | 92 => 52385174833026310972908240896
  | 93 => 26783150188152227804196372480
  | 94 => 26818813338421857241106743296
  | 95 => 52386384063217200069519409152
  | 96 => 25583385612228642174765367296
  | 97 => 49928835906961662311322353664
  | 98 => 52386382919667668695044325376
  | 99 => 25544605538383086250639753728
  | 100 => 25377773756829524725214511104
  | 101 => 49831923760831091390411706368
  | 102 => 49831923504307180316271838208
  | 103 => 25580873317880457515811995776
  | 104 => 26783225727641230680086544384
  | 105 => 52309163927065758834052038656
  | 106 => 52309012801538494514262507520
  | 107 => 25542187078001304002985197568
  | 108 => 25542263244607547739421540352
  | 109 => 52386572987996571616086589440
  | 110 => 52309012802114934925600751616
  | 111 => 26821231333095409565227288576
  | 112 => 25544605538671326797274152960
  | 113 => 52385174805356198710642491392
  | 114 => 52385175100504100179143557120
  | 115 => 25544605538383087625029419008
  | 116 => 25532516266351890699707777024
  | 117 => 52307803876295340087629053952
  | 118 => 52386384127780807076282368000
  | 119 => 26780127855156455678766219264
  | _ => 0

private theorem lehmer_mulG0_bool :
    ∀ a b c d : Fin 5,
      (dup4 a b c d || (lehmer4 (f0 a) (f0 b) (f0 c) (f0 d) == mulG0 (lehmer4 a b c d))) = true := by
  decide

private theorem lehmer_mulG0 (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    lehmer4 (f0 a) (f0 b) (f0 c) (f0 d) = mulG0 (lehmer4 a b c d) := by
  have h := lehmer_mulG0_bool a b c d
  simp [dup4, hab, hac, had, hbc, hbd, hcd] at h
  exact h

private theorem lehmer_mulG1_bool :
    ∀ a b c d : Fin 5,
      (dup4 a b c d || (lehmer4 (f1 a) (f1 b) (f1 c) (f1 d) == mulG1 (lehmer4 a b c d))) = true := by
  decide

private theorem lehmer_mulG1 (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    lehmer4 (f1 a) (f1 b) (f1 c) (f1 d) = mulG1 (lehmer4 a b c d) := by
  have h := lehmer_mulG1_bool a b c d
  simp [dup4, hab, hac, had, hbc, hbd, hcd] at h
  exact h

private theorem lehmer_mulG2_bool :
    ∀ a b c d : Fin 5,
      (dup4 a b c d || (lehmer4 (f2 a) (f2 b) (f2 c) (f2 d) == mulG2 (lehmer4 a b c d))) = true := by
  decide

private theorem lehmer_mulG2 (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    lehmer4 (f2 a) (f2 b) (f2 c) (f2 d) = mulG2 (lehmer4 a b c d) := by
  have h := lehmer_mulG2_bool a b c d
  simp [dup4, hab, hac, had, hbc, hbd, hcd] at h
  exact h

private theorem lehmer_mulG3_bool :
    ∀ a b c d : Fin 5,
      (dup4 a b c d || (lehmer4 (f3 a) (f3 b) (f3 c) (f3 d) == mulG3 (lehmer4 a b c d))) = true := by
  decide

private theorem lehmer_mulG3 (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    lehmer4 (f3 a) (f3 b) (f3 c) (f3 d) = mulG3 (lehmer4 a b c d) := by
  have h := lehmer_mulG3_bool a b c d
  simp [dup4, hab, hac, had, hbc, hbd, hcd] at h
  exact h

private theorem lehmer_mulG4_bool :
    ∀ a b c d : Fin 5,
      (dup4 a b c d || (lehmer4 (f4 a) (f4 b) (f4 c) (f4 d) == mulG4 (lehmer4 a b c d))) = true := by
  decide

private theorem lehmer_mulG4 (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    lehmer4 (f4 a) (f4 b) (f4 c) (f4 d) = mulG4 (lehmer4 a b c d) := by
  have h := lehmer_mulG4_bool a b c d
  simp [dup4, hab, hac, had, hbc, hbd, hcd] at h
  exact h

private theorem lehmer_lt_120_bool :
    ∀ a b c d : Fin 5,
      (dup4 a b c d || decide (lehmer4 a b c d < 120)) = true := by
  decide

private theorem lehmer_lt_120 (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    lehmer4 a b c d < 120 := by
  have h := lehmer_lt_120_bool a b c d
  simp [dup4, hab, hac, had, hbc, hbd, hcd] at h
  exact h

private theorem validMask0_bit :
    ∀ c0 : Fin 5, ∀ c1 c2 c3 c4 : Fin 2,
      validMask0.testBit (stateOf c0.val c1.val c2.val c3.val c4.val) = true := by
  decide

private theorem validMask1_bit :
    ∀ c0 : Fin 6, ∀ c2 c3 c4 : Fin 2,
      validMask1.testBit (stateOf c0.val 0 c2.val c3.val c4.val) = true := by
  decide

private theorem validMask2_bit :
    ∀ c0 : Fin 6, ∀ c1 c3 c4 : Fin 2,
      validMask2.testBit (stateOf c0.val c1.val 0 c3.val c4.val) = true := by
  decide

private theorem validMask3_bit :
    ∀ c0 : Fin 6, ∀ c1 c2 c4 : Fin 2,
      validMask3.testBit (stateOf c0.val c1.val c2.val 0 c4.val) = true := by
  decide

private theorem validMask4_bit :
    ∀ c0 : Fin 6, ∀ c1 c2 c3 : Fin 2,
      validMask4.testBit (stateOf c0.val c1.val c2.val c3.val 0) = true := by
  decide

private theorem closed_gen0 :
    ∀ p : Fin 120,
      (((maskP p.val &&& validMask0) <<< 1) &&& maskP (mulG0 p.val)) =
        ((maskP p.val &&& validMask0) <<< 1) := by
  decide

private theorem closed_gen1 :
    ∀ p : Fin 120,
      (((maskP p.val &&& validMask1) <<< 6) &&& maskP (mulG1 p.val)) =
        ((maskP p.val &&& validMask1) <<< 6) := by
  decide

private theorem closed_gen2 :
    ∀ p : Fin 120,
      (((maskP p.val &&& validMask2) <<< 12) &&& maskP (mulG2 p.val)) =
        ((maskP p.val &&& validMask2) <<< 12) := by
  decide

private theorem closed_gen3 :
    ∀ p : Fin 120,
      (((maskP p.val &&& validMask3) <<< 24) &&& maskP (mulG3 p.val)) =
        ((maskP p.val &&& validMask3) <<< 24) := by
  decide

private theorem closed_gen4 :
    ∀ p : Fin 120,
      (((maskP p.val &&& validMask4) <<< 48) &&& maskP (mulG4 p.val)) =
        ((maskP p.val &&& validMask4) <<< 48) := by
  decide

private theorem bit_step {m1 m2 vm d s : Nat}
    (hclosed : (((m1 &&& vm) <<< d) &&& m2) = ((m1 &&& vm) <<< d))
    (hm1 : m1.testBit s = true)
    (hvm : vm.testBit s = true) :
    m2.testBit (s + d) = true := by
  have hbit := congrArg (fun x => x.testBit (s + d)) hclosed
  rw [Nat.testBit_and] at hbit
  have hsh : ((m1 &&& vm) <<< d).testBit (s + d) = true := by
    rw [Nat.testBit_shiftLeft]
    have hge : d ≤ s + d := Nat.le_add_left d s
    have hsub : s + d - d = s := Nat.add_sub_cancel s d
    simp [hge, hsub, Nat.testBit_and, hm1, hvm]
  rw [hsh] at hbit
  simpa using hbit

private theorem testBit_one_eq_true_imp_zero {s : Nat} (h : (1 : Nat).testBit s = true) : s = 0 := by
  cases s with
  | zero => rfl
  | succ k =>
    have hpow : 1 < 2 ^ (k + 1) := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [Nat.pow_succ]
      omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow] at h
    contradiction

private def g0 : Perm5 := ⟨f0, f0Inv, by decide, by decide⟩
private def g1 : Perm5 := ⟨f1, f1Inv, by decide, by decide⟩
private def g2 : Perm5 := ⟨f2, f2Inv, by decide, by decide⟩
private def g3 : Perm5 := ⟨f3, f3Inv, by decide, by decide⟩
private def g4 : Perm5 := ⟨f4, f4Inv, by decide, by decide⟩

private def counterexample : List Perm5 :=
  [g0, g0, g0, g0, g0, g1, g2, g3, g4]

private def permIdx (p : Perm5) : Nat :=
  lehmer4 (p.toFun ⟨0, by decide⟩) (p.toFun ⟨1, by decide⟩)
    (p.toFun ⟨2, by decide⟩) (p.toFun ⟨3, by decide⟩)

private theorem permIdx_id : permIdx Perm5.id = 0 := rfl
private theorem permIdx_g0 : permIdx g0 = 31 := rfl
private theorem permIdx_g1 : permIdx g1 = 75 := rfl
private theorem permIdx_g2 : permIdx g2 = 101 := rfl
private theorem permIdx_g3 : permIdx g3 = 24 := rfl
private theorem permIdx_g4 : permIdx g4 = 28 := rfl

private theorem perm_inj (p : Perm5) {x y : Fin 5} (h : p.toFun x = p.toFun y) : x = y := by
  have h1 := congrArg p.invFun h
  simpa [p.left_inv] using h1

private theorem permIdx_lt_120 (p : Perm5) : permIdx p < 120 := by
  apply lehmer_lt_120
  all_goals intro h; exact absurd (perm_inj p h) (by decide)

private theorem permIdx_mul_g0 (p : Perm5) : permIdx (Perm5.mul g0 p) = mulG0 (permIdx p) := by
  apply lehmer_mulG0
  all_goals intro h; exact absurd (perm_inj p h) (by decide)

private theorem permIdx_mul_g1 (p : Perm5) : permIdx (Perm5.mul g1 p) = mulG1 (permIdx p) := by
  apply lehmer_mulG1
  all_goals intro h; exact absurd (perm_inj p h) (by decide)

private theorem permIdx_mul_g2 (p : Perm5) : permIdx (Perm5.mul g2 p) = mulG2 (permIdx p) := by
  apply lehmer_mulG2
  all_goals intro h; exact absurd (perm_inj p h) (by decide)

private theorem permIdx_mul_g3 (p : Perm5) : permIdx (Perm5.mul g3 p) = mulG3 (permIdx p) := by
  apply lehmer_mulG3
  all_goals intro h; exact absurd (perm_inj p h) (by decide)

private theorem permIdx_mul_g4 (p : Perm5) : permIdx (Perm5.mul g4 p) = mulG4 (permIdx p) := by
  apply lehmer_mulG4
  all_goals intro h; exact absurd (perm_inj p h) (by decide)

private def cntIdx (k : Nat) : List Perm5 → Nat
  | [] => 0
  | x :: xs => (if permIdx x == k then 1 else 0) + cntIdx k xs

private theorem cntIdx_perm (k : Nat) {b l : List Perm5} (h : List.Perm b l) :
    cntIdx k b = cntIdx k l := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [cntIdx, ih]
  | swap x y l => simp only [cntIdx]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem cntIdx_sublist (k : Nat) {l a : List Perm5} (h : List.Sublist l a) :
    cntIdx k l ≤ cntIdx k a := by
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons x _ ih => simp only [cntIdx]; omega
  | cons_cons x _ ih => simp only [cntIdx]; omega

private theorem cntIdx_subperm (k : Nat) {b a : List Perm5} (h : Subperm b a) :
    cntIdx k b ≤ cntIdx k a := by
  rcases h with ⟨l, hp, hs⟩
  rw [cntIdx_perm k hp]
  exact cntIdx_sublist k hs

private theorem mem_of_subperm {b a : List Perm5} (h : Subperm b a) {x : Perm5} (hx : x ∈ b) :
    x ∈ a := by
  rcases h with ⟨l, hp, hs⟩
  exact hs.subset (hp.subset hx)

private def listState (b : List Perm5) : Nat :=
  stateOf (cntIdx 31 b) (cntIdx 75 b) (cntIdx 101 b)
    (cntIdx 24 b) (cntIdx 28 b)

private theorem reach_inv (b : List Perm5)
    (hmem : ∀ x ∈ b, x = g0 ∨ x = g1 ∨ x = g2 ∨ x = g3 ∨ x = g4)
    (hc0 : cntIdx 31 b ≤ 5)
    (hc1 : cntIdx 75 b ≤ 1)
    (hc2 : cntIdx 101 b ≤ 1)
    (hc3 : cntIdx 24 b ≤ 1)
    (hc4 : cntIdx 28 b ≤ 1) :
    (maskP (permIdx (Perm5.prod b))).testBit (listState b) = true := by
  induction b with
  | nil =>
    decide
  | cons x xs ih =>
    have hmem_xs : ∀ y ∈ xs, y = g0 ∨ y = g1 ∨ y = g2 ∨ y = g3 ∨ y = g4 :=
      fun y hy => hmem y (List.mem_cons_of_mem x hy)
    have hx := hmem x (List.mem_cons_self ..)
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hstep0 : cntIdx 31 (g0 :: xs) = cntIdx 31 xs + 1 := by
        simp [cntIdx, permIdx_g0]; omega
      have hstep1 : cntIdx 75 (g0 :: xs) = cntIdx 75 xs := by
        simp [cntIdx, permIdx_g0]
      have hstep2 : cntIdx 101 (g0 :: xs) = cntIdx 101 xs := by
        simp [cntIdx, permIdx_g0]
      have hstep3 : cntIdx 24 (g0 :: xs) = cntIdx 24 xs := by
        simp [cntIdx, permIdx_g0]
      have hstep4 : cntIdx 28 (g0 :: xs) = cntIdx 28 xs := by
        simp [cntIdx, permIdx_g0]
      have hxs := ih hmem_xs (by omega) (by omega) (by omega) (by omega) (by omega)
      have hst : listState (g0 :: xs) = listState xs + 1 := by
        simp only [listState, stateOf, hstep0, hstep1, hstep2, hstep3, hstep4]; omega
      have hvm : validMask0.testBit (listState xs) = true :=
        validMask0_bit ⟨cntIdx 31 xs, by omega⟩ ⟨cntIdx 75 xs, by omega⟩
          ⟨cntIdx 101 xs, by omega⟩ ⟨cntIdx 24 xs, by omega⟩
          ⟨cntIdx 28 xs, by omega⟩
      rw [Perm5.prod, permIdx_mul_g0, hst]
      exact bit_step (closed_gen0 ⟨permIdx (Perm5.prod xs), permIdx_lt_120 _⟩) hxs hvm
    · have hstep0 : cntIdx 31 (g1 :: xs) = cntIdx 31 xs := by
        simp [cntIdx, permIdx_g1]
      have hstep1 : cntIdx 75 (g1 :: xs) = cntIdx 75 xs + 1 := by
        simp [cntIdx, permIdx_g1]; omega
      have hstep2 : cntIdx 101 (g1 :: xs) = cntIdx 101 xs := by
        simp [cntIdx, permIdx_g1]
      have hstep3 : cntIdx 24 (g1 :: xs) = cntIdx 24 xs := by
        simp [cntIdx, permIdx_g1]
      have hstep4 : cntIdx 28 (g1 :: xs) = cntIdx 28 xs := by
        simp [cntIdx, permIdx_g1]
      have hxs := ih hmem_xs (by omega) (by omega) (by omega) (by omega) (by omega)
      have hst : listState (g1 :: xs) = listState xs + 6 := by
        simp only [listState, stateOf, hstep0, hstep1, hstep2, hstep3, hstep4]; omega
      have h1z : cntIdx 75 xs = 0 := by omega
      have hvm : validMask1.testBit (listState xs) = true := by
        have h := validMask1_bit ⟨cntIdx 31 xs, by omega⟩ ⟨cntIdx 101 xs, by omega⟩ ⟨cntIdx 24 xs, by omega⟩ ⟨cntIdx 28 xs, by omega⟩
        simpa [listState, h1z] using h
      rw [Perm5.prod, permIdx_mul_g1, hst]
      exact bit_step (closed_gen1 ⟨permIdx (Perm5.prod xs), permIdx_lt_120 _⟩) hxs hvm
    · have hstep0 : cntIdx 31 (g2 :: xs) = cntIdx 31 xs := by
        simp [cntIdx, permIdx_g2]
      have hstep1 : cntIdx 75 (g2 :: xs) = cntIdx 75 xs := by
        simp [cntIdx, permIdx_g2]
      have hstep2 : cntIdx 101 (g2 :: xs) = cntIdx 101 xs + 1 := by
        simp [cntIdx, permIdx_g2]; omega
      have hstep3 : cntIdx 24 (g2 :: xs) = cntIdx 24 xs := by
        simp [cntIdx, permIdx_g2]
      have hstep4 : cntIdx 28 (g2 :: xs) = cntIdx 28 xs := by
        simp [cntIdx, permIdx_g2]
      have hxs := ih hmem_xs (by omega) (by omega) (by omega) (by omega) (by omega)
      have hst : listState (g2 :: xs) = listState xs + 12 := by
        simp only [listState, stateOf, hstep0, hstep1, hstep2, hstep3, hstep4]; omega
      have h2z : cntIdx 101 xs = 0 := by omega
      have hvm : validMask2.testBit (listState xs) = true := by
        have h := validMask2_bit ⟨cntIdx 31 xs, by omega⟩ ⟨cntIdx 75 xs, by omega⟩ ⟨cntIdx 24 xs, by omega⟩ ⟨cntIdx 28 xs, by omega⟩
        simpa [listState, h2z] using h
      rw [Perm5.prod, permIdx_mul_g2, hst]
      exact bit_step (closed_gen2 ⟨permIdx (Perm5.prod xs), permIdx_lt_120 _⟩) hxs hvm
    · have hstep0 : cntIdx 31 (g3 :: xs) = cntIdx 31 xs := by
        simp [cntIdx, permIdx_g3]
      have hstep1 : cntIdx 75 (g3 :: xs) = cntIdx 75 xs := by
        simp [cntIdx, permIdx_g3]
      have hstep2 : cntIdx 101 (g3 :: xs) = cntIdx 101 xs := by
        simp [cntIdx, permIdx_g3]
      have hstep3 : cntIdx 24 (g3 :: xs) = cntIdx 24 xs + 1 := by
        simp [cntIdx, permIdx_g3]; omega
      have hstep4 : cntIdx 28 (g3 :: xs) = cntIdx 28 xs := by
        simp [cntIdx, permIdx_g3]
      have hxs := ih hmem_xs (by omega) (by omega) (by omega) (by omega) (by omega)
      have hst : listState (g3 :: xs) = listState xs + 24 := by
        simp only [listState, stateOf, hstep0, hstep1, hstep2, hstep3, hstep4]; omega
      have h3z : cntIdx 24 xs = 0 := by omega
      have hvm : validMask3.testBit (listState xs) = true := by
        have h := validMask3_bit ⟨cntIdx 31 xs, by omega⟩ ⟨cntIdx 75 xs, by omega⟩ ⟨cntIdx 101 xs, by omega⟩ ⟨cntIdx 28 xs, by omega⟩
        simpa [listState, h3z] using h
      rw [Perm5.prod, permIdx_mul_g3, hst]
      exact bit_step (closed_gen3 ⟨permIdx (Perm5.prod xs), permIdx_lt_120 _⟩) hxs hvm
    · have hstep0 : cntIdx 31 (g4 :: xs) = cntIdx 31 xs := by
        simp [cntIdx, permIdx_g4]
      have hstep1 : cntIdx 75 (g4 :: xs) = cntIdx 75 xs := by
        simp [cntIdx, permIdx_g4]
      have hstep2 : cntIdx 101 (g4 :: xs) = cntIdx 101 xs := by
        simp [cntIdx, permIdx_g4]
      have hstep3 : cntIdx 24 (g4 :: xs) = cntIdx 24 xs := by
        simp [cntIdx, permIdx_g4]
      have hstep4 : cntIdx 28 (g4 :: xs) = cntIdx 28 xs + 1 := by
        simp [cntIdx, permIdx_g4]; omega
      have hxs := ih hmem_xs (by omega) (by omega) (by omega) (by omega) (by omega)
      have hst : listState (g4 :: xs) = listState xs + 48 := by
        simp only [listState, stateOf, hstep0, hstep1, hstep2, hstep3, hstep4]; omega
      have h4z : cntIdx 28 xs = 0 := by omega
      have hvm : validMask4.testBit (listState xs) = true := by
        have h := validMask4_bit ⟨cntIdx 31 xs, by omega⟩ ⟨cntIdx 75 xs, by omega⟩ ⟨cntIdx 101 xs, by omega⟩ ⟨cntIdx 24 xs, by omega⟩
        simpa [listState, h4z] using h
      rw [Perm5.prod, permIdx_mul_g4, hst]
      exact bit_step (closed_gen4 ⟨permIdx (Perm5.prod xs), permIdx_lt_120 _⟩) hxs hvm

private theorem sign_g0 : g0.sign = -1 := by decide
private theorem sign_g1 : g1.sign = -1 := by decide
private theorem sign_g2 : g2.sign = -1 := by decide
private theorem sign_g3 : g3.sign = -1 := by decide
private theorem sign_g4 : g4.sign = -1 := by decide

private theorem cnt_ce0 : cntIdx 31 counterexample = 5 := by decide
private theorem cnt_ce1 : cntIdx 75 counterexample = 1 := by decide
private theorem cnt_ce2 : cntIdx 101 counterexample = 1 := by decide
private theorem cnt_ce3 : cntIdx 24 counterexample = 1 := by decide
private theorem cnt_ce4 : cntIdx 28 counterexample = 1 := by decide

/-- Disproof of MathOverflow 474161 (Davenport constant for odd permutations in `S_5`):
the claim that every list of 9 odd permutations in `S_5` has a nonempty subpermutation
whose product is the identity is FALSE. -/
public theorem mo_474161_disproof :
    ¬ (∀ a : List Perm5, a.length = 9 →
      (∀ g ∈ a, g.sign = -1) →
      ∃ b : List Perm5, b ≠ [] ∧ Subperm b a ∧ Perm5.prod b = Perm5.id) := by
  intro hconj
  have hodd : ∀ g ∈ counterexample, g.sign = -1 := by
    intro g hg
    simp only [counterexample, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sign_g0
    · exact sign_g0
    · exact sign_g0
    · exact sign_g0
    · exact sign_g0
    · exact sign_g1
    · exact sign_g2
    · exact sign_g3
    · exact sign_g4
  obtain ⟨b, hb_ne, hb_sub, hb_prod⟩ := hconj counterexample rfl hodd
  have hmem : ∀ x ∈ b, x = g0 ∨ x = g1 ∨ x = g2 ∨ x = g3 ∨ x = g4 := by
    intro x hx
    have hxa := mem_of_subperm hb_sub hx
    simp only [counterexample, List.mem_cons, List.not_mem_nil, or_false] at hxa
    rcases hxa with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hc0 : cntIdx 31 b ≤ 5 := cnt_ce0 ▸ cntIdx_subperm 31 hb_sub
  have hc1 : cntIdx 75 b ≤ 1 := cnt_ce1 ▸ cntIdx_subperm 75 hb_sub
  have hc2 : cntIdx 101 b ≤ 1 := cnt_ce2 ▸ cntIdx_subperm 101 hb_sub
  have hc3 : cntIdx 24 b ≤ 1 := cnt_ce3 ▸ cntIdx_subperm 24 hb_sub
  have hc4 : cntIdx 28 b ≤ 1 := cnt_ce4 ▸ cntIdx_subperm 28 hb_sub
  have hreach := reach_inv b hmem hc0 hc1 hc2 hc3 hc4
  rw [hb_prod, permIdx_id] at hreach
  have hs0 : listState b = 0 := testBit_one_eq_true_imp_zero hreach
  cases b with
  | nil => exact hb_ne rfl
  | cons x xs =>
    have hx := hmem x (List.mem_cons_self ..)
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hpos : 0 < cntIdx 31 (g0 :: xs) := by
        simp [cntIdx, permIdx_g0]; omega
      simp only [listState, stateOf] at hs0
      omega
    · have hpos : 0 < cntIdx 75 (g1 :: xs) := by
        simp [cntIdx, permIdx_g1]; omega
      simp only [listState, stateOf] at hs0
      omega
    · have hpos : 0 < cntIdx 101 (g2 :: xs) := by
        simp [cntIdx, permIdx_g2]; omega
      simp only [listState, stateOf] at hs0
      omega
    · have hpos : 0 < cntIdx 24 (g3 :: xs) := by
        simp [cntIdx, permIdx_g3]; omega
      simp only [listState, stateOf] at hs0
      omega
    · have hpos : 0 < cntIdx 28 (g4 :: xs) := by
        simp [cntIdx, permIdx_g4]; omega
      simp only [listState, stateOf] at hs0
      omega

end Mo474161
