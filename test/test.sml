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

  structure IQ = IndexedPQueue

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

      (* ---- findMin' / deleteMin' (raising variants) ---- *)
      val () = section "raising variants"
      val () = check "findMin' on nonempty" (Q.findMin' q = 1)
      val () = check "deleteMin' returns min"
                     (let val (x, _) = Q.deleteMin' q in x = 1 end)
      val () = check "deleteMin' shrinks"
                     (let val (_, q') = Q.deleteMin' q in Q.size q' = 6 end)
      val () = checkRaises "findMin' empty raises" (fn () => Q.findMin' Q.empty)
      val () = checkRaises "deleteMin' empty raises" (fn () => Q.deleteMin' Q.empty)

      (* ---- meldAll ---- *)
      val () = section "meldAll"
      val () = check "meldAll of three"
                     (Q.toSortedList (Q.meldAll [Q.fromList [3,1], Q.fromList [2], Q.fromList [5,4]])
                      = [1,2,3,4,5])
      val () = check "meldAll empty list = empty" (Q.isEmpty (Q.meldAll []))
      val () = check "meldAll singleton"
                     (Q.toSortedList (Q.meldAll [Q.fromList [9,1,5]]) = [1,5,9])

      (* ---- takeMin ---- *)
      val () = section "takeMin"
      val tq = Q.fromList [5,3,8,1,9,2,7]
      val () = check "takeMin 3 elements"
                     (let val (xs, _) = Q.takeMin 3 tq in xs = [1,2,3] end)
      val () = check "takeMin 3 remainder"
                     (let val (_, q') = Q.takeMin 3 tq in Q.toSortedList q' = [5,7,8,9] end)
      val () = check "takeMin 0 takes nothing"
                     (let val (xs, q') = Q.takeMin 0 tq in xs = [] andalso Q.size q' = 7 end)
      val () = check "takeMin overflow takes all"
                     (let val (xs, q') = Q.takeMin 100 tq
                      in xs = [1,2,3,5,7,8,9] andalso Q.isEmpty q' end)

      (* ---- foldl / filter / map ---- *)
      val () = section "foldl / filter / map"
      val () = check "foldl sums in priority order"
                     (Q.foldl (fn (x, a) => a + x) 0 (Q.fromList [4,2,6]) = 12)
      val () = check "foldl builds reversed-min list"
                     (Q.foldl (fn (x, a) => x :: a) [] (Q.fromList [3,1,2]) = [3,2,1])
      val () = check "filter keeps evens"
                     (Q.toSortedList (Q.filter (fn x => x mod 2 = 0) (Q.fromList [1,2,3,4,5,6]))
                      = [2,4,6])
      val () = check "filter all-out = empty"
                     (Q.isEmpty (Q.filter (fn _ => false) (Q.fromList [1,2,3])))
      val () = check "map negate reorders"
                     (Q.toSortedList (Q.map (fn x => ~x) (Q.fromList [1,2,3])) = [~3,~2,~1])
      val () = check "map preserves size"
                     (Q.size (Q.map (fn x => x * 2) (Q.fromList [1,2,3,4])) = 4)

      (* ---- IndexedPQueue: decrease-key ---- *)
      val () = section "IndexedPQueue (decrease-key)"
      val iq = IQ.make 10
      val () = check "make empty" (IQ.isEmpty iq)
      val () = check "make size 0" (IQ.size iq = 0)
      val () = (IQ.insert iq 3 3.0; IQ.insert iq 1 1.0; IQ.insert iq 5 5.0;
                IQ.insert iq 2 2.0; check "after inserts size" (IQ.size iq = 4))
      val () = check "contains inserted" (IQ.contains iq 3)
      val () = check "does not contain other" (not (IQ.contains iq 7))
      val () = check "priority of key"
                     (case IQ.priority iq 5 of SOME p => Real.== (p, 5.0) | NONE => false)
      val () = check "priority absent NONE"
                     (case IQ.priority iq 9 of NONE => true | SOME _ => false)
      val () = check "peekMin is key 1"
                     (case IQ.peekMin iq of SOME (k, _) => k = 1 | NONE => false)
      (* decrease key 5 below everything *)
      val () = IQ.decreaseKey iq 5 0.5
      val () = check "after decreaseKey peekMin is 5"
                     (case IQ.peekMin iq of SOME (k, p) => k = 5 andalso Real.== (p, 0.5) | _ => false)
      val () = check "decreaseKey to larger is no-op"
                     (IQ.decreaseKey iq 5 9.0 = () andalso
                      (case IQ.peekMin iq of SOME (k, _) => k = 5 | _ => false))
      val () = check "decreaseKey absent is no-op"
                     (IQ.decreaseKey iq 8 0.1 = () andalso not (IQ.contains iq 8))
      (* drain in priority order: 5(0.5),1(1.0),2(2.0),3(3.0) *)
      val () = check "deleteMin order"
                     (let
                        fun drain acc =
                          case IQ.deleteMin iq of
                              NONE => List.rev acc
                            | SOME (k, _) => drain (k :: acc)
                      in drain [] = [5,1,2,3] end)
      val () = check "empty after drain" (IQ.isEmpty iq)
      val () = check "deleteMin empty NONE"
                     (case IQ.deleteMin iq of NONE => true | SOME _ => false)
      (* insert overwrites existing priority *)
      val iq2 = IQ.make 5
      val () = (IQ.insert iq2 0 5.0; IQ.insert iq2 1 3.0; IQ.insert iq2 0 1.0)
      val () = check "insert overwrites priority"
                     (case IQ.peekMin iq2 of SOME (k, p) => k = 0 andalso Real.== (p, 1.0) | _ => false)
      val () = checkRaises "insert out of range raises" (fn () => IQ.insert iq2 99 1.0)
      (* NaN has no place in the order: rejected, leaving the queue as it was *)
      val nan = let val inf = Real.posInf in inf - inf end
      fun rejectsNan q k =
        (IQ.insert q k nan; false) handle Domain => true
      val iq3 = IQ.make 4
      val () = IQ.insert iq3 0 1.0
      val () = check "insert NaN for a new key raises Domain" (rejectsNan iq3 1)
      val () = check "insert NaN for a present key raises Domain" (rejectsNan iq3 0)
      val () = (IQ.decreaseKey iq3 0 nan; IQ.insert iq3 2 2.0;
                IQ.insert iq3 3 Real.negInf; IQ.insert iq3 1 Real.posInf)
      val () = check "queue still drains in order after rejected NaNs"
                     (let
                        fun drain acc =
                          case IQ.deleteMin iq3 of
                              NONE => List.rev acc
                            | SOME (k, _) => drain (k :: acc)
                      in drain [] = [3,0,2,1] end)

      (* ---- properties (sml-check, seed 0wx1) ---- *)
      val () = section "properties (sml-check, seed 0wx1)"
      val seed : Check.seed = 0wx1
      val smallInt = Check.choose (~1000, 1000)
      val genList = Check.listOf smallInt
      fun showIntList xs = "[" ^ String.concatWith "," (List.map Int.toString xs) ^ "]"

      (* toSortedList o fromList reproduces the naive insertion-sort of the
         input list (multiset is preserved and order is ascending). *)
      val () =
        Harness.check "prop: toSortedList o fromList = naive sort"
          (case Check.quickCheck
                  (Check.forAll genList showIntList
                     (fn xs => Q.toSortedList (Q.fromList xs) = sortList xs)) of
               Check.Passed _ => true
             | Check.Failed _ => false)

      (* Repeatedly draining via deleteMin always yields a non-decreasing
         sequence (an independent check of the sortedness invariant, drained
         one element at a time rather than via toSortedList). *)
      val () =
        Harness.check "prop: repeated deleteMin yields a non-decreasing sequence"
          (case Check.quickCheck
                  (Check.forAll genList showIntList
                     (fn xs =>
                        let
                          fun drain (q, prev) =
                              case Q.deleteMin q of
                                  NONE => true
                                | SOME (x, q') =>
                                    (case prev of
                                         NONE => drain (q', SOME x)
                                       | SOME p => p <= x andalso drain (q', SOME x))
                        in drain (Q.fromList xs, NONE) end)) of
               Check.Passed _ => true
             | Check.Failed _ => false)

      (* The multiset extracted by draining equals the multiset inserted
         (compared as sorted lists). *)
      val () =
        Harness.check "prop: drained multiset = inserted multiset"
          (case Check.quickCheck
                  (Check.forAll genList showIntList
                     (fn xs =>
                        let
                          fun drainAll (q, acc) =
                              case Q.deleteMin q of
                                  NONE => List.rev acc
                                | SOME (x, q') => drainAll (q', x :: acc)
                        in sortList (drainAll (Q.fromList xs, [])) = sortList xs end)) of
               Check.Passed _ => true
             | Check.Failed _ => false)

      (* insert increases size by exactly one and the queue's minimum is the
         smaller of the previous minimum and the inserted element. *)
      val () =
        Harness.check "prop: insert grows size by 1 and tracks the minimum"
          (case Check.quickCheck
                  (Check.forAll
                     (Check.tuple2 (genList, smallInt))
                     (fn (xs, x) => showIntList xs ^ " x=" ^ Int.toString x)
                     (fn (xs, x) =>
                        let
                          val q = Q.fromList xs
                          val q' = Q.insert (x, q)
                          val expectedMin =
                              case Q.findMin q of
                                  NONE => x
                                | SOME m => Int.min (m, x)
                        in
                          Q.size q' = Q.size q + 1
                          andalso Q.findMin q' = SOME expectedMin
                        end)) of
               Check.Passed _ => true
             | Check.Failed _ => false)

      (* merge's toSortedList equals the naive sort of the concatenation of
         both queues' contents, and its size is the sum of the two sizes. *)
      val () =
        Harness.check "prop: merge = sort of concatenated contents"
          (case Check.quickCheck
                  (Check.forAll
                     (Check.tuple2 (genList, genList))
                     (fn (xs, ys) => showIntList xs ^ " / " ^ showIntList ys)
                     (fn (xs, ys) =>
                        let val m = Q.merge (Q.fromList xs, Q.fromList ys)
                        in Q.toSortedList m = sortList (xs @ ys)
                           andalso Q.size m = List.length xs + List.length ys
                        end)) of
               Check.Passed _ => true
             | Check.Failed _ => false)
      (* ---- the suites in test_more.sml and test_indexed.sml ---- *)
      val () = MoreTests.run ()
      val () = IndexedTests.run ()
    in
      Harness.run ()
    end
end
