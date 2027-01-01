(* Second test file: laws shared by every PQUEUE implementation, and the
 * model-based suites for KeyedPQueue and the indexed heaps. It reports
 * through the same Harness counters as test.sml, which calls
 * MoreTests.run () just before printing the totals. *)

structure TestUtil =
struct
  (* reference insertion sort (stable) *)
  fun insSorted (x : int, []) = [x]
    | insSorted (x, y :: ys) = if x < y then x :: y :: ys else y :: insSorted (x, ys)
  fun sortList xs = List.foldl insSorted [] xs

  fun take (_, []) = []
    | take (k, x :: xs) = if k <= 0 then [] else x :: take (k - 1, xs)
  fun drop (_, []) = []
    | drop (k, l as _ :: xs) = if k <= 0 then l else drop (k - 1, xs)

  fun showIntList xs = "[" ^ String.concatWith "," (List.map Int.toString xs) ^ "]"
  fun showPair (a, b) = "(" ^ Int.toString a ^ "," ^ Int.toString b ^ ")"
  fun showPairs xs = "[" ^ String.concatWith "," (List.map showPair xs) ^ "]"
  fun showTriple (a, b, c) =
      "(" ^ Int.toString a ^ "," ^ Int.toString b ^ "," ^ Int.toString c ^ ")"
  fun showTriples xs = "[" ^ String.concatWith "," (List.map showTriple xs) ^ "]"

  fun prop name p =
      Harness.check name
        (case Check.quickCheck p of Check.Passed _ => true | Check.Failed _ => false)

  val smallInt = Check.choose (~50, 50)
  val genList = Check.listOf smallInt
  (* (opcode, a, b) triples that the model-based tests decode *)
  val genOps = Check.listOf (Check.tuple3 (Check.choose (0, 9), Check.choose (~1, 6),
                                           Check.choose (~5, 5)))

  fun raisesEmpty thunk = (ignore (thunk ()); false) handle Empty => true | _ => false
  fun raisesSubscript thunk =
      (ignore (thunk ()); false) handle Subscript => true | _ => false
  fun raisesDomain thunk = (ignore (thunk ()); false) handle Domain => true | _ => false
end

(* Laws every PQUEUE over int must satisfy, checked against a sorted-list
   model. `big` is the element count for the deep-heap tests (0 skips them). *)
functor PQueueLaws (structure Q : PQUEUE where type Elem.t = int
                    val name : string
                    val big : int) =
struct
  open Harness
  open TestUtil

  fun sorted q = Q.toSortedList q
  fun ok q = Q.invariant q

  fun units () =
    let
      val () = section ("laws: " ^ name ^ " (units)")
      fun t s = name ^ ": " ^ s
      val q = Q.fromList [5, 3, 8, 1, 9, 2, 7]
      val e = Q.empty

      val () = check (t "invariant of empty and fromList") (ok e andalso ok q)
      val () = check (t "findMin' empty raises Empty") (raisesEmpty (fn () => Q.findMin' e))
      val () = check (t "deleteMin' empty raises Empty")
                     (raisesEmpty (fn () => Q.deleteMin' e))

      val s = Q.singleton 7
      val () = check (t "singleton") (Q.size s = 1 andalso Q.findMin s = SOME 7 andalso ok s)
      val () = checkIntList (t "insertList")
                 ([0, 1, 2, 3, 4, 5, 7, 8, 9], sorted (Q.insertList ([4, 0], q)))
      val () = checkIntList (t "insertList [] is identity")
                 (sorted q, sorted (Q.insertList ([], q)))
      val () = checkIntList (t "insertList into empty") ([1, 2, 2], sorted (Q.insertList ([2, 1, 2], e)))

      val () = checkIntList (t "toList holds every element") ([1, 2, 3, 5, 7, 8, 9], sortList (Q.toList q))
      val () = checkIntList (t "toList empty") ([], Q.toList e)
      val () = checkInt (t "foldUnordered sum") (35, Q.foldUnordered (op +) 0 q)
      val () = checkInt (t "foldUnordered count") (7, Q.foldUnordered (fn (_, n) => n + 1) 0 q)
      val () = checkInt (t "foldUnordered empty") (42, Q.foldUnordered (op +) 42 e)

      val () = check (t "exists finds") (Q.exists (fn x => x = 9) q)
      val () = check (t "exists misses") (not (Q.exists (fn x => x = 10) q))
      val () = check (t "exists on empty") (not (Q.exists (fn _ => true) e))
      val calls = ref 0
      val () = check (t "exists stops at the first witness")
                     (Q.exists (fn _ => (calls := !calls + 1; true)) q andalso !calls = 1)
      val () = check (t "all holds") (Q.all (fn x => x > 0) q)
      val () = check (t "all fails") (not (Q.all (fn x => x > 1) q))
      val () = check (t "all on empty") (Q.all (fn _ => false) e)

      val (ev, od) = Q.partition (fn x => x mod 2 = 0) q
      val () = checkIntList (t "partition yes") ([2, 8], sorted ev)
      val () = checkIntList (t "partition no") ([1, 3, 5, 7, 9], sorted od)
      val () = check (t "partition sizes and invariants")
                     (Q.size ev = 2 andalso Q.size od = 5 andalso ok ev andalso ok od)
      val () = check (t "partition of empty")
                     (let val (a, b) = Q.partition (fn _ => true) e
                      in Q.isEmpty a andalso Q.isEmpty b end)
      val () = checkIntList (t "filterUnordered") ([5, 7, 8, 9], sorted (Q.filterUnordered (fn x => x > 3) q))
      val () = check (t "filterUnordered all-out") (Q.isEmpty (Q.filterUnordered (fn _ => false) q))
      val () = checkIntList (t "mapUnordered negate")
                 ([~9, ~8, ~7, ~5, ~3, ~2, ~1], sorted (Q.mapUnordered ~ q))
      val () = checkInt (t "mapUnordered keeps size") (7, Q.size (Q.mapUnordered (fn _ => 0) q))

      val (due, later) = Q.takeWhileMin (fn x => x < 4) q
      val () = checkIntList (t "takeWhileMin popped") ([1, 2, 3], due)
      val () = checkIntList (t "takeWhileMin rest") ([5, 7, 8, 9], sorted later)
      val () = check (t "takeWhileMin nothing due")
                     (let val (xs, r) = Q.takeWhileMin (fn x => x < 0) q
                      in xs = [] andalso sorted r = sorted q end)
      val () = check (t "takeWhileMin everything due")
                     (let val (xs, r) = Q.takeWhileMin (fn _ => true) q
                      in xs = [1, 2, 3, 5, 7, 8, 9] andalso Q.isEmpty r end)
      val () = check (t "takeWhileMin on empty")
                     (let val (xs, r) = Q.takeWhileMin (fn _ => true) e
                      in xs = [] andalso Q.isEmpty r end)
      (* the predicate sees only minima, so a later match is not popped *)
      val () = checkIntList (t "takeWhileMin stops at the first failure")
                 ([1], #1 (Q.takeWhileMin (fn x => x <> 2) q))

      val () = checkIntList (t "dropMin 3") ([5, 7, 8, 9], sorted (Q.dropMin 3 q))
      val () = checkIntList (t "dropMin 0") (sorted q, sorted (Q.dropMin 0 q))
      val () = checkIntList (t "dropMin negative") (sorted q, sorted (Q.dropMin ~4 q))
      val () = check (t "dropMin size") (Q.isEmpty (Q.dropMin 7 q))
      val () = check (t "dropMin beyond size") (Q.isEmpty (Q.dropMin 100 q))
      val () = check (t "dropMin on empty") (Q.isEmpty (Q.dropMin 2 e))
      val () = checkInt (t "dropMin size bookkeeping") (4, Q.size (Q.dropMin 3 q))

      val q2 = Q.fromList [9, 8, 7, 5, 3, 2, 1]
      val () = check (t "compare EQUAL across insertion orders") (Q.compare (q, q2) = EQUAL)
      val () = check (t "equal across insertion orders") (Q.equal (q, q2))
      val () = check (t "compare empty empty") (Q.compare (e, e) = EQUAL andalso Q.equal (e, e))
      val () = check (t "compare empty < nonempty")
                     (Q.compare (e, q) = LESS andalso Q.compare (q, e) = GREATER)
      val () = check (t "compare prefix is LESS")
                     (Q.compare (Q.fromList [1, 2], Q.fromList [2, 1, 3]) = LESS)
      val () = check (t "compare by first difference")
                     (Q.compare (Q.fromList [1, 5], Q.fromList [1, 4, 9]) = GREATER)
      val () = check (t "equal respects multiplicity")
                     (not (Q.equal (Q.fromList [1, 1, 2], Q.fromList [1, 2, 2]))
                      andalso not (Q.equal (Q.fromList [1, 1], Q.fromList [1])))

      val () = check (t "invariant after deleteMin chain")
                     (let
                        fun go q = ok q andalso
                                   (case Q.deleteMin q of NONE => true | SOME (_, q') => go q')
                      in go q end)
      val () = check (t "invariant after merge / meldAll")
                     (ok (Q.merge (q, q2)) andalso ok (Q.meldAll [q, e, q2, s]))
      val () = checkInt (t "meldAll size") (15, Q.size (Q.meldAll [q, e, q2, s]))
    in () end

  fun props () =
    let
      val () = section ("laws: " ^ name ^ " (properties)")
      fun t s = name ^ ": prop: " ^ s
      val listAndInt = Check.tuple2 (genList, smallInt)
      fun showLI (xs, k) = showIntList xs ^ " k=" ^ Int.toString k

      val () = prop (t "fromList sorts and satisfies the invariant")
        (Check.forAll genList showIntList
           (fn xs => let val q = Q.fromList xs
                     in ok q andalso sorted q = sortList xs
                        andalso Q.size q = List.length xs end))

      val () = prop (t "takeMin = (take, drop) of the sorted list")
        (Check.forAll listAndInt showLI
           (fn (xs, k) =>
              let val s = sortList xs
                  val (ys, r) = Q.takeMin k (Q.fromList xs)
              in ys = take (k, s) andalso sorted r = drop (k, s) andalso ok r
                 andalso Q.size r = List.length (drop (k, s)) end))

      val () = prop (t "dropMin = drop of the sorted list")
        (Check.forAll listAndInt showLI
           (fn (xs, k) =>
              let val r = Q.dropMin k (Q.fromList xs)
                  val d = drop (k, sortList xs)
              in sorted r = d andalso Q.size r = List.length d andalso ok r end))

      val () = prop (t "takeWhileMin = span of the sorted list")
        (Check.forAll listAndInt showLI
           (fn (xs, k) =>
              let val s = sortList xs
                  val (ys, r) = Q.takeWhileMin (fn x => x <= k) (Q.fromList xs)
              in ys = List.filter (fn x => x <= k) s
                 andalso sorted r = List.filter (fn x => x > k) s andalso ok r end))

      val () = prop (t "filter, filterUnordered, partition agree with List.filter")
        (Check.forAll listAndInt showLI
           (fn (xs, k) =>
              let val p = fn x => x mod 3 = k mod 3
                  val s = sortList xs
                  val q = Q.fromList xs
                  val (yes, no) = Q.partition p q
                  val f1 = Q.filter p q
                  val f2 = Q.filterUnordered p q
              in sorted f1 = List.filter p s andalso sorted f2 = List.filter p s
                 andalso sorted yes = List.filter p s
                 andalso sorted no = List.filter (not o p) s
                 andalso Q.size yes + Q.size no = Q.size q
                 andalso Q.size f1 = Q.size yes andalso Q.size f2 = Q.size yes
                 andalso ok f1 andalso ok f2 andalso ok yes andalso ok no end))

      val () = prop (t "map, mapUnordered agree with List.map")
        (Check.forAll listAndInt showLI
           (fn (xs, k) =>
              let val f = fn x => (x * x) mod (abs k + 2) - x
                  val expect = sortList (List.map f xs)
                  val q = Q.fromList xs
                  val m1 = Q.map f q
                  val m2 = Q.mapUnordered f q
              in sorted m1 = expect andalso sorted m2 = expect
                 andalso Q.size m1 = Q.size q andalso Q.size m2 = Q.size q
                 andalso ok m1 andalso ok m2 end))

      val () = prop (t "meldAll = sort of the concatenation")
        (Check.forAll (Check.listOfRange (0, 6) genList)
           (fn xss => String.concatWith " " (List.map showIntList xss))
           (fn xss =>
              let val m = Q.meldAll (List.map Q.fromList xss)
              in sorted m = sortList (List.concat xss) andalso ok m
                 andalso Q.size m = List.length (List.concat xss) end))

      val () = prop (t "foldl visits in ascending order; toList/foldUnordered visit all")
        (Check.forAll genList showIntList
           (fn xs =>
              let val q = Q.fromList xs
                  val s = sortList xs
              in Q.foldl (op ::) [] q = List.rev s
                 andalso sortList (Q.toList q) = s
                 andalso Q.foldUnordered (op +) 0 q = List.foldl (op +) 0 xs
                 andalso Q.exists (fn x => x > 40) q = List.exists (fn x => x > 40) xs
                 andalso Q.all (fn x => x > ~40) q = List.all (fn x => x > ~40) xs end))

      val () = prop (t "compare/equal = comparison of the sorted lists")
        (Check.forAll (Check.tuple2 (genList, genList))
           (fn (xs, ys) => showIntList xs ^ " / " ^ showIntList ys)
           (fn (xs, ys) =>
              let val c = List.collate Int.compare (sortList xs, sortList ys)
                  val a = Q.fromList xs
                  val b = Q.fromList ys
              in Q.compare (a, b) = c andalso Q.equal (a, b) = (c = EQUAL)
                 andalso Q.equal (a, Q.fromList (List.rev xs)) end))

      (* Draining an old version gives the same list before and after other
         versions have been derived from it and used. *)
      val () = prop (t "persistence: old versions are unaffected by later use")
        (Check.forAll listAndInt showLI
           (fn (xs, k) =>
              let val base = Q.fromList xs
                  val drained0 = sorted base
                  val a = Q.insert (k, base)
                  val b = Q.dropMin 2 base
                  val c = Q.merge (base, a)
                  val d = Q.filterUnordered (fn x => x > k) base
                  val _ = (sorted a, sorted b, sorted c, sorted d, Q.takeMin 3 base)
              in sorted base = drained0 andalso drained0 = sortList xs
                 andalso Q.size base = List.length xs andalso ok base
                 andalso sorted a = sortList (k :: xs) end))

      (* Random operation sequences against a sorted-list model, with the
         invariant, size and minimum checked after every step. *)
      fun step ((oc, a, b), (q, m)) =
          case oc of
              0 => (case (Q.deleteMin q, m) of
                        (NONE, []) => (q, m)
                      | (SOME (x, q'), y :: m') =>
                          if x = y then (q', m') else raise Fail "deleteMin"
                      | _ => raise Fail "deleteMin emptiness")
            | 1 => (Q.merge (q, Q.fromList [a, b, a + b]), sortList (a :: b :: (a + b) :: m))
            | 2 => (Q.dropMin a q, drop (a, m))
            | 3 => (#2 (Q.takeWhileMin (fn x => x < b) q), List.filter (fn x => x >= b) m)
            | 4 => (Q.filterUnordered (fn x => x <> a) q, List.filter (fn x => x <> a) m)
            | 5 => (Q.mapUnordered (fn x => b - x) q, sortList (List.map (fn x => b - x) m))
            | 6 => (Q.insertList ([b, a], q), sortList (a :: b :: m))
            | _ => (Q.insert (a * b, q), insSorted (a * b, m))
      fun agrees (q, m) =
          ok q andalso Q.size q = List.length m
          andalso Q.findMin q = (case m of [] => NONE | x :: _ => SOME x)
      val () = prop (t "random operation sequences match the list model")
        (Check.forAll genOps showTriples
           (fn ops =>
              let
                fun go ([], st) = sorted (#1 st) = #2 st
                  | go (oper :: rest, st) =
                      let val st' = step (oper, st)
                      in agrees st' andalso go (rest, st') end
              in go (ops, (Q.empty, [])) handle Fail _ => false end))
    in () end

  (* Deep heaps: one long child list (ascending inserts) or one long chain
     (descending inserts). These check results only; they cannot tell a
     looping deleteMin from a recursive one, because both compilers grow the
     stack on demand. *)
  fun deep () =
    if big <= 0 then ()
    else
      let
        val () = section ("laws: " ^ name ^ " (" ^ Int.toString big ^ " elements)")
        fun t s = name ^ ": " ^ s
        fun build (i, stop, stepBy, q) =
            if i = stop then q else build (i + stepBy, stop, stepBy, Q.insert (i, q))
        (* drain, checking that the elements come out as 0, 1, 2, ... *)
        fun drainsInOrder (q, i) =
            case Q.deleteMin q of
                NONE => i = big
              | SOME (x, q') => x = i andalso drainsInOrder (q', i + 1)
        val asc = build (0, big, 1, Q.empty)
        val () = check (t "ascending inserts then drain") (drainsInOrder (asc, 0))
        val () = check (t "ascending inserts: invariant") (Q.invariant asc)
        val desc = build (big - 1, ~1, ~1, Q.empty)
        val () = check (t "descending inserts: invariant") (Q.invariant desc)
        val () = checkInt (t "descending inserts: foldUnordered count")
                          (big, Q.foldUnordered (fn (_, n) => n + 1) 0 desc)
        val () = checkInt (t "descending inserts: toList length") (big, List.length (Q.toList desc))
        val () = check (t "descending inserts: exists / all")
                       (Q.exists (fn x => x = big - 1) desc andalso Q.all (fn x => x >= 0) desc)
        val () = check (t "descending inserts then drain") (drainsInOrder (desc, 0))
        val fl = Q.fromList (List.tabulate (big, fn i => (i * 7919) mod big))
        val () = check (t "fromList: invariant and size") (Q.invariant fl andalso Q.size fl = big)
        val () = check (t "dropMin (n-1) leaves the maximum")
                       (Q.toSortedList (Q.dropMin (big - 1) asc) = [big - 1])
        val (halfA, halfB) = Q.partition (fn x => x mod 2 = 0) asc
        val () = check (t "partition: sizes and invariants")
                       (Q.size halfA + Q.size halfB = big andalso Q.invariant halfA
                        andalso Q.invariant halfB andalso Q.findMin halfB = SOME 1)
        val () = check (t "equal on two large queues") (Q.equal (asc, desc))
      in () end

  fun run () = (units (); props (); deep ())
end

structure MoreTests =
struct
  open Harness
  open TestUtil

  (* ---- PQUEUE implementations under the shared laws ---- *)

  structure PairingLaws =
    PQueueLaws (structure Q = IntPQueue val name = "PairingHeap" val big = 200000)

  structure LQ = LeftistHeap (IntOrder)
  structure LeftistLaws =
    PQueueLaws (structure Q = LQ val name = "LeftistHeap" val big = 200000)

  (* A deliberately naive core (a sorted list) run through PQueueFromCore, so
     the derived operations are also checked independently of any heap. *)
  structure ListCore : PQUEUE_CORE =
  struct
    structure Elem = IntOrder
    type queue = int list
    val empty = []
    val isEmpty = List.null
    val size = List.length
    val insert = insSorted
    fun findMin [] = NONE | findMin (x :: _) = SOME x
    fun deleteMin [] = NONE | deleteMin (x :: xs) = SOME (x, xs)
    fun merge (a, b) = List.foldl insSorted b a
    val fromList = sortList
    fun foldUnordered f acc q = List.foldl f acc q
    fun invariant (x :: (r as y :: _)) = x <= y andalso invariant r
      | invariant _ = true
  end
  structure ListQ = PQueueFromCore (ListCore)
  structure ListLaws =
    PQueueLaws (structure Q = ListQ val name = "PQueueFromCore(list)" val big = 0)

  (* ---- ties under an order that cannot tell some elements apart ---- *)

  structure ByLen : ORDERED =
  struct
    type t = string
    fun compare (a, b) = Int.compare (String.size a, String.size b)
  end
  structure SP = PairingHeap (ByLen)
  structure SL = LeftistHeap (ByLen)

  fun tiesTests () =
    let
      val () = section "ties (string by length)"
      val words = ["bb", "a", "ccc", "dd", "e", "fff", "gg", "h"]
      val lens = [1, 1, 1, 2, 2, 2, 3, 3]
      fun sortStr xs =
          let fun ins (x : string, []) = [x]
                | ins (x, y :: ys) = if x < y then x :: y :: ys else y :: ins (x, ys)
          in List.foldl ins [] xs end
      val sp = SP.fromList words
      val sl = SL.fromList words
      val () = checkIntList "pairing: lengths ascend" (lens, List.map String.size (SP.toSortedList sp))
      val () = checkIntList "leftist: lengths ascend" (lens, List.map String.size (SL.toSortedList sl))
      val () = checkStringList "pairing: ties keep every element"
                 (sortStr words, sortStr (SP.toSortedList sp))
      val () = checkStringList "leftist: ties keep every element"
                 (sortStr words, sortStr (SL.toSortedList sl))
      val () = checkStringList "pairing: filter keeps the multiset under ties"
                 (sortStr words, sortStr (SP.toSortedList (SP.filter (fn _ => true) sp)))
      val () = checkStringList "pairing: filterUnordered keeps the multiset under ties"
                 (sortStr words, sortStr (SP.toList (SP.filterUnordered (fn _ => true) sp)))
      val () = check "equal ignores which tied element is which"
                     (SP.equal (sp, SP.fromList ["x", "y", "z", "pp", "qq", "rr", "sss", "ttt"]))
      val () = check "invariants under ties" (SP.invariant sp andalso SL.invariant sl)
      (* Three tied elements: the order they leave in is unspecified (README,
         "Equal elements"), so only the contents are checked, before and
         after a filter. *)
      val abc = SP.fromList ["a", "b", "c"]
      val () = checkStringList "pairing: fromList [a,b,c] drains a, b, c in some order"
                 (["a", "b", "c"], sortStr (SP.toSortedList abc))
      val () = checkStringList "pairing: after filter it still drains a, b, c in some order"
                 (["a", "b", "c"], sortStr (SP.toSortedList (SP.filter (fn _ => true) abc)))
    in () end

  (* ---- KeyedPQueue ---- *)

  structure KQ = KeyedPQueue (IntOrder)

  (* the model is the list of live entries in insertion order *)
  fun stableByPrio (pvs : (int * int) list) =
      let fun ins (x, []) = [x]
            | ins (x as (p, _), (y as (p', _)) :: ys) =
                if p < p' then x :: y :: ys else y :: ins (x, ys)
      in List.foldl ins [] pvs end

  fun keyedUnits () =
    let
      val () = section "KeyedPQueue"
      val e : string KQ.queue = KQ.empty
      val () = check "empty" (KQ.isEmpty e andalso KQ.size e = 0 andalso KQ.invariant e)
      val () = check "empty findMin NONE" (not (isSome (KQ.findMin e)))
      val () = check "empty deleteMin NONE" (not (isSome (KQ.deleteMin e)))
      val () = check "findMin' empty raises Empty" (raisesEmpty (fn () => KQ.findMin' e))
      val () = check "deleteMin' empty raises Empty" (raisesEmpty (fn () => KQ.deleteMin' e))
      val q = KQ.fromList [(2, "b1"), (1, "a1"), (2, "b2"), (3, "c1"), (1, "a2"), (2, "b3")]
      fun payloads q = List.map #2 (KQ.toSortedList q)
      val () = checkInt "size" (6, KQ.size q)
      val () = check "findMin is the oldest minimum" (KQ.findMin q = SOME (1, "a1"))
      val () = check "findMin'" (KQ.findMin' q = (1, "a1"))
      val () = checkStringList "FIFO among equal priorities"
                 (["a1", "a2", "b1", "b2", "b3", "c1"], payloads q)
      val () = checkIntList "priorities ascend"
                 ([1, 1, 2, 2, 2, 3], List.map #1 (KQ.toSortedList q))
      val (p1, v1, q1) = KQ.deleteMin' q
      val () = check "deleteMin' result" (p1 = 1 andalso v1 = "a1" andalso KQ.size q1 = 5)
      val () = check "deleteMin option form"
                     (case KQ.deleteMin q1 of
                          SOME (1, "a2", r) => KQ.size r = 4
                        | _ => false)
      (* entries inserted later queue behind equal entries already present *)
      val q2 = KQ.insert (1, "a3", KQ.insert (2, "b4", q1))
      val () = checkStringList "later inserts go behind their equals"
                 (["a2", "a3", "b1", "b2", "b3", "b4", "c1"], payloads q2)
      val () = checkStringList "insertList order"
                 (["a2", "x", "y", "b1", "b2", "b3", "c1"],
                  payloads (KQ.insertList ([(1, "x"), (1, "y")], q1)))
      val () = checkStringList "persistence: the original is untouched"
                 (["a1", "a2", "b1", "b2", "b3", "c1"], payloads q)
      val () = check "singleton"
                     (KQ.toSortedList (KQ.singleton (5, "s")) = [(5, "s")])
      val (front, rest) = KQ.takeMin 3 q
      val () = check "takeMin 3" (front = [(1, "a1"), (1, "a2"), (2, "b1")])
      val () = checkStringList "takeMin rest" (["b2", "b3", "c1"], payloads rest)
      val () = check "takeMin 0 and negative"
                     (#1 (KQ.takeMin 0 q) = [] andalso #1 (KQ.takeMin ~3 q) = []
                      andalso KQ.size (#2 (KQ.takeMin ~3 q)) = 6)
      val () = check "takeMin beyond size"
                     (let val (xs, r) = KQ.takeMin 99 q
                      in List.length xs = 6 andalso KQ.isEmpty r end)
      val (due, later) = KQ.takeWhileMin (fn (p, _) => p <= 2) q
      val () = checkStringList "takeWhileMin due" (["a1", "a2", "b1", "b2", "b3"], List.map #2 due)
      val () = checkStringList "takeWhileMin later" (["c1"], payloads later)
      val () = check "takeWhileMin on payload stops at first failure"
                     (List.map #2 (#1 (KQ.takeWhileMin (fn (_, v) => v <> "a2") q)) = ["a1"])
      val () = checkString "foldl in order" ("a1a2b1b2b3c1", KQ.foldl (fn (_, v, a) => a ^ v) "" q)
      val () = checkInt "foldl priorities" (11, KQ.foldl (fn (p, _, a) => a + p) 0 q)
      val () = checkInt "toList length" (6, List.length (KQ.toList q))
      val () = check "exists" (KQ.exists (fn (p, v) => p = 3 andalso v = "c1") q
                               andalso not (KQ.exists (fn (p, _) => p > 3) q)
                               andalso not (KQ.exists (fn _ => true) e))
      (* map changes the payload type and keeps the order *)
      val sizes = KQ.map String.size q
      val () = check "map to another type"
                     (KQ.toSortedList sizes = [(1, 2), (1, 2), (2, 2), (2, 2), (2, 2), (3, 2)])
      val () = checkStringList "map keeps FIFO"
                 (["a1!", "a2!", "b1!", "b2!", "b3!", "c1!"], payloads (KQ.map (fn v => v ^ "!") q))
      val kept = KQ.filter (fn (_, v) => String.sub (v, 1) <> #"1") q
      val () = checkStringList "filter keeps FIFO" (["a2", "b2", "b3"], payloads kept)
      val () = checkInt "filter size" (3, KQ.size kept)
      (* map/filter call their function once per entry; the order of the
         calls is unspecified, so only the multiset of calls is checked *)
      fun sortStr xs =
          let fun ins (x : string, []) = [x]
                | ins (x, y :: ys) = if x < y then x :: y :: ys else y :: ins (x, ys)
          in List.foldl ins [] xs end
      val seen = ref ([] : string list)
      val mapped = KQ.map (fn v => (seen := v :: !seen; v)) q
      val () = checkStringList "map calls the function exactly once per entry"
                 (["a1", "a2", "b1", "b2", "b3", "c1"], sortStr (!seen))
      val () = checkStringList "map with a side effect still keeps FIFO"
                 (["a1", "a2", "b1", "b2", "b3", "c1"], payloads mapped)
      val () = seen := []
      val filtered = KQ.filter (fn (_, v) => (seen := v :: !seen; v <> "b2")) q
      val () = checkStringList "filter calls the predicate exactly once per entry"
                 (["a1", "a2", "b1", "b2", "b3", "c1"], sortStr (!seen))
      val () = checkStringList "filter with a side effect still keeps FIFO"
                 (["a1", "a2", "b1", "b3", "c1"], payloads filtered)
      val () = checkStringList "insert after filter still queues last"
                 (["a2", "b2", "b3", "b9"], payloads (KQ.insert (2, "b9", kept)))
      val () = check "invariants"
                     (KQ.invariant q andalso KQ.invariant q1 andalso KQ.invariant q2
                      andalso KQ.invariant kept andalso KQ.invariant sizes
                      andalso KQ.invariant rest andalso KQ.invariant later)
      (* deep heaps: equal priorities form one long child list / chain *)
      val n = 200000
      fun fill (i, q) = if i = n then q else fill (i + 1, KQ.insert (i mod 3, i, q))
      val big = fill (0, KQ.empty)
      fun fifo (q, lastP, lastV, count) =
          case KQ.deleteMin q of
              NONE => count = n
            | SOME (p, v, q') =>
                (p > lastP orelse (p = lastP andalso v > lastV))
                andalso fifo (q', p, v, count + 1)
      val () = check "200000 entries, 3 priorities: drain is FIFO within each"
                     (fifo (big, ~1, ~1, 0))
      val () = check "200000 entries: invariant, toList, map, filter"
                     (KQ.invariant big andalso List.length (KQ.toList big) = n
                      andalso KQ.size (KQ.filter (fn (p, _) => p = 0) big) = (n + 2) div 3
                      andalso fifo (KQ.map (fn v => v) big, ~1, ~1, 0))
    in () end

  fun keyedProps () =
    let
      val () = section "KeyedPQueue (properties)"
      val genPairs = Check.listOf (Check.tuple2 (Check.choose (0, 4), smallInt))

      val () = prop "keyed prop: toSortedList o fromList = stable sort by priority"
        (Check.forAll genPairs showPairs
           (fn pvs => let val q = KQ.fromList pvs
                      in KQ.toSortedList q = stableByPrio pvs andalso KQ.invariant q
                         andalso KQ.size q = List.length pvs end))

      (* model: live entries in insertion order *)
      fun popModel m =
          case stableByPrio m of
              [] => NONE
            | first :: _ =>
                let fun del [] = []
                      | del (x :: xs) = if x = first then xs else x :: del xs
                in SOME (first, del m) end
      (* payloads are unique stamps so the model can delete by equality *)
      fun step ((oc, a, b), (q, m, stamp)) =
          case oc of
              0 => (case (KQ.deleteMin q, popModel m) of
                        (NONE, NONE) => (q, m, stamp)
                      | (SOME (p, v, q'), SOME ((p', v'), m')) =>
                          if p = p' andalso v = v' then (q', m', stamp)
                          else raise Fail "deleteMin"
                      | _ => raise Fail "emptiness")
            | 1 => (KQ.filter (fn (p, v) => (p + v) mod 3 <> 0) q,
                    List.filter (fn (p, v) => (p + v) mod 3 <> 0) m, stamp)
            | 2 => (KQ.map (fn v => v) q, m, stamp)
            | 3 => let val (xs, q') = KQ.takeMin a q
                       val s = stableByPrio m
                   in if xs = take (a, s)
                      then (q', List.filter (fn x => List.exists (fn y => y = x) (drop (a, s))) m, stamp)
                      else raise Fail "takeMin" end
            | 4 => let val (xs, q') = KQ.takeWhileMin (fn (p, _) => p < a) q
                   in if xs = List.filter (fn (p, _) => p < a) (stableByPrio m)
                      then (q', List.filter (fn (p, _) => p >= a) m, stamp)
                      else raise Fail "takeWhileMin" end
            | _ => (KQ.insert (abs b, stamp, q), m @ [(abs b, stamp)], stamp + 1)
      fun agrees (q, m, _) =
          KQ.invariant q andalso KQ.size q = List.length m
          andalso KQ.findMin q = (case stableByPrio m of [] => NONE | x :: _ => SOME x)
      val () = prop "keyed prop: random operation sequences match the FIFO model"
        (Check.forAll genOps showTriples
           (fn ops =>
              let
                fun go ([], (q, m, _)) = KQ.toSortedList q = stableByPrio m
                  | go (oper :: rest, st) =
                      let val st' = step (oper, st)
                      in agrees st' andalso go (rest, st') end
              in go (ops, (KQ.empty, [], 0)) handle Fail _ => false end))

      val () = prop "keyed prop: persistence"
        (Check.forAll genPairs showPairs
           (fn pvs =>
              let val base = KQ.fromList pvs
                  val drained0 = KQ.toSortedList base
                  val a = KQ.insert (0, 999, base)
                  val b = KQ.filter (fn (p, _) => p > 1) base
                  val _ = (KQ.toSortedList a, KQ.toSortedList b, KQ.takeMin 2 base)
              in KQ.toSortedList base = drained0 andalso KQ.invariant base end))
    in () end

  fun run () =
    ( PairingLaws.run ()
    ; LeftistLaws.run ()
    ; ListLaws.run ()
    ; tiesTests ()
    ; keyedUnits ()
    ; keyedProps ()
    )
end
