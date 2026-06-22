(* Test suite for the pairing-heap priority queue, standardized on the shared
 * sml-test Harness. *)

structure Tests =
struct
  open Harness

  structure Q = IntPQueue

  (* reference insertion sort for the heapsort oracle *)
  fun insSorted (x, []) = [x]
    | insSorted (x, y :: ys) = if x <= y then x :: y :: ys else y :: insSorted (x, ys)
  fun sortList xs = List.foldl insSorted [] xs

  (* custom orderings (declared in the structure body; SML let-expressions
     cannot bind structures) *)
  structure MaxOrder : ORDERED =
  struct
    type t = int
    fun compare (a, b) = Int.compare (b, a)   (* reversed => max-heap *)
  end
  structure MaxQ = PairingHeap (MaxOrder)

  structure ByLen : ORDERED =
  struct
    type t = string
    fun compare (a, b) = Int.compare (String.size a, String.size b)
  end
  structure SQ = PairingHeap (ByLen)

  fun run () =
    let
      (* ---- empty ---- *)
      val () = section "empty"
      val () = check "empty isEmpty" (Q.isEmpty Q.empty)
      val () = check "empty size 0" (Q.size Q.empty = 0)
      val () = check "empty findMin NONE" (Q.findMin Q.empty = NONE)
      val () = check "empty deleteMin NONE"
                     (case Q.deleteMin Q.empty of NONE => true | _ => false)
      val () = check "empty toSortedList []" (Q.toSortedList Q.empty = [])

      (* ---- single ---- *)
      val () = section "single"
      val s1 = Q.insert (42, Q.empty)
      val () = check "single not empty" (not (Q.isEmpty s1))
      val () = check "single size 1" (Q.size s1 = 1)
      val () = check "single findMin" (Q.findMin s1 = SOME 42)
      val () = check "single deleteMin"
                     (case Q.deleteMin s1 of
                          SOME (x, q) => x = 42 andalso Q.isEmpty q | NONE => false)

      (* ---- ordering / findMin tracks the minimum ---- *)
      val () = section "ordering"
      val q = Q.fromList [5, 3, 8, 1, 9, 2, 7]
      val () = check "fromList size" (Q.size q = 7)
      val () = check "findMin is global min" (Q.findMin q = SOME 1)
      val () = check "deleteMin returns min"
                     (case Q.deleteMin q of SOME (x, _) => x = 1 | NONE => false)
      val () = check "deleteMin shrinks size"
                     (case Q.deleteMin q of SOME (_, q') => Q.size q' = 6 | NONE => false)
      val () = check "second min after deleteMin"
                     (case Q.deleteMin q of
                          SOME (_, q') => Q.findMin q' = SOME 2 | NONE => false)

      (* ---- heapsort property ---- *)
      val () = section "heapsort"
      val lists =
          [ [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5]
          , [10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
          , [1, 2, 3, 4, 5]
          , [42]
          , []
          , [7, 7, 7, 7]
          , [~3, 0, ~10, 5, ~1, 100]
          ]
      val heapsortOk =
          List.all (fn xs => Q.toSortedList (Q.fromList xs) = sortList xs) lists
      val () = check "heapsort property (toSortedList o fromList = sort)" heapsortOk

      (* ---- duplicates (multiset) ---- *)
      val () = section "duplicates"
      val dup = Q.fromList [5, 1, 5, 1, 5]
      val () = check "duplicates size" (Q.size dup = 5)
      val () = check "duplicates sorted" (Q.toSortedList dup = [1, 1, 5, 5, 5])

      (* ---- merge ---- *)
      val () = section "merge"
      val a = Q.fromList [1, 4, 7]
      val b = Q.fromList [2, 3, 8]
      val m = Q.merge (a, b)
      val () = check "merge size" (Q.size m = 6)
      val () = check "merge findMin" (Q.findMin m = SOME 1)
      val () = check "merge sorted" (Q.toSortedList m = [1, 2, 3, 4, 7, 8])
      val () = check "merge with empty (right)"
                     (Q.toSortedList (Q.merge (a, Q.empty)) = [1, 4, 7])
      val () = check "merge with empty (left)"
                     (Q.toSortedList (Q.merge (Q.empty, a)) = [1, 4, 7])

      (* ---- persistence ---- *)
      val () = section "persistence"
      val base = Q.fromList [3, 1, 2]
      val _ = Q.deleteMin base
      val () = check "deleteMin is persistent (original unchanged)"
                     (Q.size base = 3 andalso Q.findMin base = SOME 1)

      (* ---- a larger drain stays sorted and exhausts cleanly ---- *)
      val () = section "larger drain"
      val biggish = Q.fromList [50,40,30,20,10,15,25,35,45,5,55,1,99,2,98]
      val drained = Q.toSortedList biggish
      val () = check "larger drain sorted" (drained = sortList [50,40,30,20,10,15,25,35,45,5,55,1,99,2,98])
      val () = check "larger drain length" (List.length drained = 15)

      (* ---- custom ORDERED: max-heap via reverse Int order ---- *)
      val () = section "custom ORDERED (max-heap)"
      val mq = MaxQ.fromList [3, 1, 4, 1, 5, 9, 2, 6]
      val () = check "max-heap findMin is the maximum" (MaxQ.findMin mq = SOME 9)
      val () = check "max-heap drains descending"
                     (MaxQ.toSortedList mq = [9, 6, 5, 4, 3, 2, 1, 1])

      (* ---- custom ORDERED over a non-int type (string by length) ---- *)
      val () = section "custom ORDERED (string by length)"
      val sq = SQ.fromList ["ccc", "a", "bbbb", "dd"]
      val () = check "string-by-length findMin shortest" (SQ.findMin sq = SOME "a")
      val () = check "string-by-length drain order"
                     (SQ.toSortedList sq = ["a", "dd", "ccc", "bbbb"])
    in
      Harness.run ()
    end
end
