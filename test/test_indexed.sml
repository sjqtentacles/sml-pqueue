(* Tests for the indexed heaps: a model-based suite run over three priority
 * types (real, int, string), plus unit tests for IndexedPQueue and for the
 * operations added with IndexedHeap. Uses TestUtil from test_more.sml. *)

(* Priorities are modelled as ints; `ofInt`/`toInt` must be order-preserving
   inverses on [-5, 5]. Keys range over [0, 6); the generator also offers ~1
   and 6, which are out of range. *)
functor IndexedLaws (structure H : INDEXED_PQUEUE
                     val name : string
                     val ofInt : int -> H.prio
                     val toInt : H.prio -> int) =
struct
  open Harness
  open TestUtil

  val cap = 6
  val keys = List.tabulate (cap + 2, fn i => i - 1)   (* ~1 .. cap *)

  (* model: priority per key, NONE if absent *)
  fun get (m, k) = if k < 0 orelse k >= cap then NONE else List.nth (m, k)
  fun set (m, k, v) = List.tabulate (cap, fn i => if i = k then v else List.nth (m, i))
  val emptyModel : int option list = List.tabulate (cap, fn _ => NONE)
  fun pairsOf m =
      List.mapPartial (fn k => Option.map (fn p => (k, p)) (get (m, k)))
                      (List.tabulate (cap, fn i => i))
  fun minOf m =
      List.foldl (fn ((_, p), NONE) => SOME p
                   | ((_, p), SOME b) => SOME (Int.min (p, b))) NONE (pairsOf m)
  fun sortPairs (xs : (int * int) list) =
      let fun ins (x, []) = [x]
            | ins (x as (k, _), (y as (k', _)) :: ys) =
                if k < k' then x :: y :: ys else y :: ins (x, ys)
      in List.foldl ins [] xs end
  fun listed h = sortPairs (List.map (fn (k, p) => (k, toInt p)) (H.toList h))

  fun agrees (h, m) =
      H.invariant h
      andalso H.capacity h = cap
      andalso H.size h = List.length (pairsOf m)
      andalso H.isEmpty h = List.null (pairsOf m)
      andalso List.all (fn k => H.contains h k = isSome (get (m, k))
                                andalso Option.map toInt (H.priority h k) = get (m, k))
                       keys
      andalso Option.map (fn (_, p) => toInt p) (H.peekMin h) = minOf m
      andalso (case H.peekMin h of
                   NONE => true
                 | SOME (k, p) => get (m, k) = SOME (toInt p))

  (* one operation on the heap and on the model; returns the new model *)
  fun step (h, (oc, k, b), m) =
      if oc <= 2 then
        if k < 0 orelse k >= cap
        then (if raisesSubscript (fn () => H.insert h k (ofInt b)) then m
              else raise Fail "insert out of range")
        else (H.insert h k (ofInt b); set (m, k, SOME b))
      else if oc <= 4 then
        (H.decreaseKey h k (ofInt b);
         case get (m, k) of
             SOME old => if b < old then set (m, k, SOME b) else m
           | NONE => m)
      else if oc <= 6 then
        (case (H.deleteMin h, minOf m) of
             (NONE, NONE) => m
           | (SOME (k', p), SOME best) =>
               if toInt p = best andalso get (m, k') = SOME best
               then set (m, k', NONE) else raise Fail "deleteMin"
           | _ => raise Fail "deleteMin emptiness")
      else if oc = 7 then
        (if Option.map toInt (H.remove h k) = get (m, k)
         then (if k < 0 orelse k >= cap then m else set (m, k, NONE))
         else raise Fail "remove")
      else if oc = 8 then
        (if b = 5 then (H.clear h; emptyModel)
         else if listed h = pairsOf m then m else raise Fail "toList")
      else
        (* rebuild a second heap from this one's contents *)
        let val h2 = H.fromList cap (H.toList h)
        in if agrees (h2, m) then m else raise Fail "fromList" end

  fun props () =
    let
      val () = section ("indexed laws: " ^ name)
      fun t s = name ^ ": prop: " ^ s

      val () = prop (t "random operation sequences match the model")
        (Check.forAll genOps showTriples
           (fn ops =>
              let
                val h = H.make cap
                fun go ([], _) = true
                  | go (oper :: rest, m) =
                      let val m' = step (h, oper, m)
                      in agrees (h, m') andalso go (rest, m') end
              in go (ops, emptyModel) handle Fail _ => false end))

      val genKps = Check.listOf (Check.tuple2 (Check.choose (0, cap - 1), Check.choose (~5, 5)))
      val () = prop (t "fromList = successive inserts, and drains in order")
        (Check.forAll genKps showPairs
           (fn kps =>
              let
                val h = H.fromList cap (List.map (fn (k, p) => (k, ofInt p)) kps)
                val m = List.foldl (fn ((k, p), m) => set (m, k, SOME p)) emptyModel kps
                val okBefore = agrees (h, m) andalso listed h = pairsOf m
                fun drain (last, count) =
                    case H.deleteMin h of
                        NONE => count = List.length (pairsOf m)
                      | SOME (k, p) =>
                          toInt p >= last andalso get (m, k) = SOME (toInt p)
                          andalso H.invariant h andalso drain (toInt p, count + 1)
              in okBefore andalso drain (~100, 0) andalso H.isEmpty h end))

      val () = prop (t "remove leaves a heap that drains the rest in order")
        (Check.forAll (Check.tuple2 (genKps, Check.choose (0, cap - 1)))
           (fn (kps, k) => showPairs kps ^ " remove " ^ Int.toString k)
           (fn (kps, k) =>
              let
                val h = H.make cap
                val () = List.app (fn (k, p) => H.insert h k (ofInt p)) kps
                val m = List.foldl (fn ((k, p), m) => set (m, k, SOME p)) emptyModel kps
                val removed = Option.map toInt (H.remove h k)
                val m' = set (m, k, NONE)
                fun drain last =
                    case H.deleteMin h of
                        NONE => true
                      | SOME (_, p) => toInt p >= last andalso drain (toInt p)
              in removed = get (m, k) andalso agrees (h, m')
                 andalso not (H.contains h k) andalso drain ~100 end))
    in () end

  (* Unit tests that do not depend on the priority type. *)
  fun units () =
    let
      val () = section ("indexed units: " ^ name)
      fun t s = name ^ ": " ^ s
      fun p i = ofInt i
      fun keysOut h =
          let fun go acc = case H.deleteMin h of
                               NONE => List.rev acc
                             | SOME (k, _) => go (k :: acc)
          in go [] end
      fun prioIs (h, k, i) = Option.map toInt (H.priority h k) = SOME i

      val () = check (t "make ~1 raises Subscript") (raisesSubscript (fn () => H.make ~1))
      val z = H.make 0
      val () = check (t "make 0 is an empty queue with no keys")
                     (H.isEmpty z andalso H.size z = 0 andalso H.capacity z = 0
                      andalso not (isSome (H.peekMin z)) andalso not (isSome (H.deleteMin z))
                      andalso not (H.contains z 0) andalso List.null (H.toList z)
                      andalso H.invariant z)
      val () = check (t "make 0: insert raises Subscript")
                     (raisesSubscript (fn () => H.insert z 0 (p 1)))
      val () = check (t "make 0: clear / remove / decreaseKey are harmless")
                     (H.clear z = () andalso not (isSome (H.remove z 0))
                      andalso H.decreaseKey z 0 (p 1) = () andalso H.isEmpty z)

      val h = H.make 5
      val () = check (t "peekMin on empty is NONE") (not (isSome (H.peekMin h)))
      val () = checkInt (t "capacity") (5, H.capacity h)
      val () = (H.insert h 0 (p 1); H.insert h 1 (p 2); H.insert h 2 (p 3))
      (* raising the root's priority exercises the siftDown branch of insert *)
      val () = H.insert h 0 (p 5)
      val () = check (t "insert overwriting with a larger priority moves the key down")
                     (case H.peekMin h of SOME (1, q) => toInt q = 2 | _ => false)
      val () = check (t "overwritten priority is stored") (prioIs (h, 0, 5) andalso H.size h = 3)
      val () = check (t "insert key ~1 raises Subscript")
                     (raisesSubscript (fn () => H.insert h ~1 (p 0)))
      val () = check (t "insert key = capacity raises Subscript")
                     (raisesSubscript (fn () => H.insert h 5 (p 0)))
      val () = check (t "rejected inserts leave the queue unchanged")
                     (H.size h = 3 andalso H.invariant h)
      val () = check (t "contains is false outside the key range")
                     (not (H.contains h ~1) andalso not (H.contains h 5)
                      andalso not (H.contains h 1000))
      val () = check (t "priority is NONE outside the key range")
                     (not (isSome (H.priority h ~1)) andalso not (isSome (H.priority h 5)))
      val () = check (t "decreaseKey outside the key range is a no-op")
                     (H.decreaseKey h ~1 (p ~5) = () andalso H.decreaseKey h 5 (p ~5) = ()
                      andalso H.size h = 3 andalso H.invariant h)
      val () = H.decreaseKey h 2 (p 4)
      val () = check (t "decreaseKey to a larger priority keeps the old one") (prioIs (h, 2, 3))
      val () = H.decreaseKey h 2 (p 3)
      val () = check (t "decreaseKey to an equal priority keeps it") (prioIs (h, 2, 3))
      val () = H.decreaseKey h 4 (p ~5)
      val () = check (t "decreaseKey of an absent key does not insert it") (not (H.contains h 4))
      val () = H.decreaseKey h 0 (p 0)
      val () = check (t "decreaseKey to a smaller priority")
                     (prioIs (h, 0, 0) andalso
                      (case H.peekMin h of SOME (0, _) => true | _ => false))
      val () = checkIntList (t "drain order") ([0, 1, 2], keysOut h)

      (* remove *)
      val r = H.make 8
      val () = List.app (fn (k, i) => H.insert r k (p i))
                        [(0, 4), (1, ~2), (2, 3), (3, 0), (4, 5), (5, ~4), (6, 1), (7, 2)]
      val () = check (t "remove absent / out of range is NONE")
                     (not (isSome (H.remove (H.make 3) 1)) andalso not (isSome (H.remove r ~1))
                      andalso not (isSome (H.remove r 8)) andalso H.size r = 8)
      val () = check (t "remove the minimum")
                     (Option.map toInt (H.remove r 5) = SOME ~4 andalso H.invariant r
                      andalso (case H.peekMin r of SOME (1, _) => true | _ => false))
      val () = check (t "remove an inner key")
                     (Option.map toInt (H.remove r 2) = SOME 3 andalso H.invariant r
                      andalso not (H.contains r 2) andalso H.size r = 6)
      val () = check (t "remove twice is NONE the second time") (not (isSome (H.remove r 2)))
      val () = check (t "remove the maximum")
                     (Option.map toInt (H.remove r 4) = SOME 5 andalso H.invariant r)
      val () = checkIntList (t "drain after removes") ([1, 3, 6, 7, 0], keysOut r)
      val one = H.make 1
      val () = H.insert one 0 (p 3)
      val () = check (t "remove the only key")
                     (Option.map toInt (H.remove one 0) = SOME 3 andalso H.isEmpty one
                      andalso H.invariant one)
      val () = H.insert one 0 (p ~1)
      val () = check (t "key can be inserted again after remove") (prioIs (one, 0, ~1))

      (* clear *)
      val c = H.make 4
      val () = List.app (fn (k, i) => H.insert c k (p i)) [(0, 3), (1, 1), (3, 2)]
      val () = H.clear c
      val () = check (t "clear empties the queue")
                     (H.isEmpty c andalso not (H.contains c 1) andalso not (isSome (H.priority c 3))
                      andalso List.null (H.toList c) andalso H.invariant c andalso H.capacity c = 4)
      val () = (H.insert c 2 (p 4); H.insert c 1 (p 5); H.insert c 3 (p ~3))
      val () = checkIntList (t "queue is reusable after clear") ([3, 2, 1], keysOut c)
      val () = check (t "clear on an empty queue") (H.clear c = () andalso H.isEmpty c)
      (* clear must not make the next insert pay for the whole capacity. A
         version that re-allocated the priority array after every clear took
         0.6 ms (MLton) to 3 ms (Poly/ML) per cycle at this capacity, that is
         13 s to 60 s for the run; keeping the array it takes a few
         milliseconds in all. The budget is CPU time and is checked every 100
         cycles, so a regression fails after 5 s instead of running on. *)
      val wide = H.make 2000000
      val timer = Timer.startCPUTimer ()
      fun withinBudget () =
          let val { usr, sys } = Timer.checkCPUTimer timer
          in Time.< (Time.+ (usr, sys), Time.fromSeconds 5) end
      fun cycle () =
          ( H.insert wide 5 (p 3)
          ; H.insert wide 1999999 (p 1)
          ; (case H.deleteMin wide of SOME (1999999, _) => () | _ => raise Fail "cycle")
          ; H.clear wide
          ; if H.isEmpty wide andalso not (H.contains wide 5) then () else raise Fail "cycle" )
      fun cycles i =
          i = 20000
          orelse ((i mod 100 <> 0 orelse withinBudget ()) andalso (cycle (); cycles (i + 1)))
      val () = check (t "20000 insert/clear cycles at capacity 2000000 cost O(size) each")
                     (cycles 0 handle Fail _ => false)
      val () = check (t "queue is still well formed after the clear cycles")
                     (H.insert wide 7 (p 2) = () andalso H.size wide = 1
                      andalso prioIs (wide, 7, 2) andalso H.capacity wide = 2000000)

      (* toList / fromList *)
      val f = H.fromList 6 [(4, p 2), (1, p ~3), (5, p 0), (1, p 4), (0, p 1)]
      val () = check (t "fromList: a repeated key keeps its last priority")
                     (prioIs (f, 1, 4) andalso H.size f = 4 andalso H.invariant f)
      val () = check (t "toList holds exactly the present pairs")
                     (listed f = [(0, 1), (1, 4), (4, 2), (5, 0)])
      val () = checkIntList (t "fromList drains in priority order") ([5, 0, 4, 1], keysOut f)
      val () = check (t "fromList n [] is empty")
                     (let val g = H.fromList 3 [] in H.isEmpty g andalso H.capacity g = 3 end)
      val () = check (t "fromList with a bad key raises Subscript")
                     (raisesSubscript (fn () => H.fromList 3 [(0, p 1), (3, p 1)])
                      andalso raisesSubscript (fn () => H.fromList 3 [(~1, p 1)]))
      val () = check (t "fromList with a negative capacity raises Subscript")
                     (raisesSubscript (fn () => H.fromList ~1 []))

      (* a heap large enough that heapify and sifting cover many levels *)
      val n = 20000
      val big = H.fromList n (List.tabulate (n, fn k => (k, p ((k * 7) mod 11 - 5))))
      fun drains (last, count) =
          case H.deleteMin big of
              NONE => count
            | SOME (_, q) => if toInt q >= last then drains (toInt q, count + 1) else ~1
      val () = check (t "fromList of 20000 keys: invariant") (H.invariant big)
      val () = checkInt (t "fromList of 20000 keys drains in order") (n, drains (~100, 0))
    in () end

  fun run () = (units (); props ())
end

structure IndexedTests =
struct
  open Harness
  open TestUtil

  structure RealLaws =
    IndexedLaws (structure H = IndexedPQueue
                 val name = "IndexedPQueue (real)"
                 val ofInt = Real.fromInt
                 val toInt = Real.round)

  structure IH = IndexedHeap (IntOrder)
  structure IntLaws =
    IndexedLaws (structure H = IH
                 val name = "IndexedHeap (int)"
                 fun ofInt i = i
                 fun toInt i = i)

  (* a priority type with no numeric default value *)
  structure StringOrder : ORDERED =
  struct
    type t = string
    val compare = String.compare
  end
  structure SH = IndexedHeap (StringOrder)
  structure StringLaws =
    IndexedLaws (structure H = SH
                 val name = "IndexedHeap (string)"
                 fun ofInt i = StringCvt.padLeft #"0" 3 (Int.toString (i + 100))
                 fun toInt s = valOf (Int.fromString s) - 100)

  (* reversed order: the queue yields the largest priority, and decreaseKey
     raises a priority *)
  structure MaxOrder : ORDERED =
  struct
    type t = int
    fun compare (a, b) = Int.compare (b, a)
  end
  structure MH = IndexedHeap (MaxOrder)

  structure IQ = IndexedPQueue

  fun realSpecific () =
    let
      val () = section "IndexedPQueue (real-specific)"
      val nan = let val inf = Real.posInf in inf - inf end
      val q = IQ.make 4
      val () = (IQ.insert q 0 1.5; IQ.insert q 1 0.25)
      val () = check "insert NaN raises Domain" (raisesDomain (fn () => IQ.insert q 2 nan))
      val () = check "out-of-range key wins over NaN: Subscript"
                     (raisesSubscript (fn () => IQ.insert q 9 nan))
      val () = check "fromList with NaN raises Domain"
                     (raisesDomain (fn () => IQ.fromList 4 [(0, 1.0), (1, nan)]))
      val () = check "fromList: bad key before NaN raises Subscript"
                     (raisesSubscript (fn () => IQ.fromList 4 [(7, 1.0), (1, nan)]))
      val () = check "fromList: NaN before bad key raises Domain (list order decides)"
                     (raisesDomain (fn () => IQ.fromList 4 [(1, nan), (7, 1.0)]))
      val () = check "fromList: negative capacity raises Subscript"
                     (raisesSubscript (fn () => IQ.fromList ~2 [(0, nan)]))
      val () = IQ.decreaseKey q 0 nan
      val () = check "decreaseKey with NaN keeps the priority"
                     (case IQ.priority q 0 of SOME p => Real.== (p, 1.5) | NONE => false)
      val () = check "queue unchanged by the rejected operations"
                     (IQ.size q = 2 andalso IQ.invariant q andalso not (IQ.contains q 2))
      val () = IQ.decreaseKey q 0 9.0
      val () = check "decreaseKey to larger is a no-op: priority still 1.5"
                     (case IQ.priority q 0 of SOME p => Real.== (p, 1.5) | NONE => false)
      val f = IQ.fromList 5 [(0, Real.posInf), (1, 2.5), (2, Real.negInf), (3, 2.25), (4, ~0.0)]
      fun keysOut acc = case IQ.deleteMin f of
                            NONE => List.rev acc
                          | SOME (k, _) => keysOut (k :: acc)
      val () = checkIntList "fromList with infinities drains in order" ([2, 4, 3, 1, 0], keysOut [])
      val () = check "remove returns the real priority"
                     (case IQ.remove q 1 of SOME p => Real.== (p, 0.25) | NONE => false)
      val () = check "toList after remove"
                     (case IQ.toList q of [(0, p)] => Real.== (p, 1.5) | _ => false)
    in () end

  fun maxHeap () =
    let
      val () = section "IndexedHeap (reversed order)"
      val h = MH.fromList 4 [(0, 3), (1, 9), (2, 5)]
      val () = check "peekMin is the largest priority" (MH.peekMin h = SOME (1, 9))
      val () = MH.decreaseKey h 2 12
      val () = check "decreaseKey moves towards the front of the order"
                     (MH.peekMin h = SOME (2, 12))
      val () = MH.decreaseKey h 2 1
      val () = check "a priority further back is ignored" (MH.priority h 2 = SOME 12)
      val () = check "drains descending"
                     (MH.deleteMin h = SOME (2, 12) andalso MH.deleteMin h = SOME (1, 9)
                      andalso MH.deleteMin h = SOME (0, 3) andalso MH.deleteMin h = NONE)
    in () end

  (* ---- an order that raises ----

     FuseOrder is Int.compare with a fuse: when `fuse` is j >= 0, the
     (j + 1)-th comparison from now raises Boom instead of answering. Running
     one operation with j = 0, 1, 2, ... interrupts it at each of its
     comparisons in turn, until j reaches the number it needs and it
     completes. *)
  exception Boom
  val fuse = ref ~1
  val booms = ref 0
  val cmps = ref 0
  structure FuseOrder : ORDERED =
  struct
    type t = int
    fun compare (a, b) =
        if !fuse = 0 then (fuse := ~1; booms := !booms + 1; raise Boom)
        else ( if !fuse > 0 then fuse := !fuse - 1 else ()
             ; cmps := !cmps + 1
             ; Int.compare (a, b) )
  end
  structure FH = IndexedHeap (FuseOrder)

  datatype outcome = Unit | Pair of (int * int) option | Prio of int option

  val fuseCap = 12
  fun allKeys h = List.tabulate (fuseCap + 2, fn i => (FH.contains h (i - 1), FH.priority h (i - 1)))
  (* everything observable about the queue; toList is compared as it comes,
     which is fair between two states of one queue that must be identical *)
  fun snapshot h = (FH.size h, FH.toList h, FH.peekMin h, allKeys h)

  (* Run `f h`, interrupting it at every comparison in turn. Fails if an
     interrupted attempt changed the queue. *)
  fun interrupted (h, f : FH.t -> outcome) =
      let
        val was = snapshot h
        fun try j =
            (fuse := j; let val r = f h in fuse := ~1; r end)
            handle Boom =>
              ( fuse := ~1
              ; if snapshot h = was andalso FH.invariant h then try (j + 1)
                else raise Fail "queue changed by an operation that raised" )
      in try 0 end

  (* the same operation on an undisturbed twin, counting its comparisons *)
  val twinCmps = ref 0
  fun undisturbed (g, f : FH.t -> outcome) =
      let val c0 = !cmps
          val r = f g
      in twinCmps := !twinCmps + (!cmps - c0); r end

  fun both (h, g) f =
      let val r = interrupted (h, f)
          val r' = undisturbed (g, f)
      in r = r' andalso snapshot h = snapshot g andalso FH.invariant h
         orelse raise Fail "differs from the undisturbed twin" end

  fun opOf (oc, k, b) : FH.t -> outcome =
      if oc <= 2 then (fn h => (FH.insert h k b; Unit))
      else if oc <= 4 then (fn h => (FH.decreaseKey h k b; Unit))
      else if oc <= 6 then (fn h => Pair (FH.deleteMin h))
      else (fn h => Prio (FH.remove h k))

  (* Real.compare raises IEEEReal.Unordered when either argument is a NaN *)
  structure RH = IndexedHeap (struct type t = real val compare = Real.compare end)

  fun raising () =
    let
      val () = section "IndexedHeap under an order that raises"
      (* the reviewer's case: Real.compare raises Unordered on a NaN *)
      val nan = let val inf = Real.posInf in inf - inf end
      fun unordered thunk = (ignore (thunk ()); false) handle IEEEReal.Unordered => true | _ => false
      val r = RH.make 4
      val () = (RH.insert r 0 1.0; RH.insert r 1 2.0)
      val () = check "Real.compare order: inserting a NaN raises Unordered"
                     (unordered (fn () => RH.insert r 2 nan))
      val () = check "the failed insert left the queue unchanged"
                     (RH.size r = 2 andalso not (RH.contains r 2) andalso RH.invariant r
                      andalso not (isSome (RH.priority r 2)))
      val () = check "overwriting with a NaN raises and keeps the old priority"
                     (unordered (fn () => RH.insert r 1 nan)
                      andalso (case RH.priority r 1 of SOME p => Real.== (p, 2.0) | NONE => false))
      val () = check "decreaseKey with a NaN raises and keeps the old priority"
                     (unordered (fn () => RH.decreaseKey r 0 nan)
                      andalso (case RH.priority r 0 of SOME p => Real.== (p, 1.0) | NONE => false))
      val () = check "deleteMin afterwards returns the true minimum and loses nothing"
                     ((case RH.deleteMin r of SOME (0, p) => Real.== (p, 1.0) | _ => false)
                      andalso RH.size r = 1 andalso RH.contains r 1)
      val () = check "fromList with a NaN raises Unordered"
                     (unordered (fn () => RH.fromList 4 [(0, 1.0), (1, nan), (2, 0.5)]))

      (* a fixed script over a three-level heap, interrupted at every
         comparison of every operation *)
      val start = List.tabulate (fuseCap, fn k => (k, (k * 7) mod 12))
      val h = FH.fromList fuseCap start
      val g = FH.fromList fuseCap start
      val script =
          [ (0, 11, ~9)   (* overwrite a leaf downwards in priority: sifts up to the root *)
          , (0, 11, 50)   (* overwrite the root upwards: sifts down to a leaf *)
          , (3, 7, ~20)   (* decreaseKey to the root *)
          , (5, 0, 0), (5, 0, 0)    (* deleteMin twice *)
          , (7, 3, 0)     (* remove from the middle *)
          , (7, 5, 0), (7, 9, 0)
          , (0, 3, 4)     (* insert a key that was removed *)
          , (0, 5, ~30)   (* new key that becomes the minimum *)
          , (5, 0, 0), (5, 0, 0), (5, 0, 0)
          , (7, 0, 0), (7, 1, 0), (7, 2, 0)
          , (0, 9, 6), (3, 9, 5), (3, 9, 8), (0, 9, 6)
          , (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0) ]
      val () = (booms := 0; twinCmps := 0)
      val scriptOk = List.all (fn x => both (h, g) (opOf x)) script handle Fail _ => false
      val () = check "every operation, interrupted at every comparison, leaves the queue unchanged"
                     scriptOk
      (* one interruption per comparison the operation needs: this is what
         shows that the interruptions really happened *)
      val () = check "the script was interrupted at more than 40 comparisons" (!booms > 40)
      val () = checkInt "one interruption for each comparison of the undisturbed run"
                        (!twinCmps, !booms)

      val () = check "fromList interrupted at every comparison, then completing"
                     (let
                        val kps = List.tabulate (fuseCap, fn k => (k, (k * 5) mod 7))
                        fun try j =
                            (fuse := j; let val q = FH.fromList fuseCap kps in fuse := ~1; (q, j) end)
                            handle Boom => (fuse := ~1; try (j + 1))
                        val (q, j) = try 0
                      in j > 5 andalso FH.invariant q
                         andalso snapshot q = snapshot (FH.fromList fuseCap kps) end)

      val genFuseOps =
          Check.listOf (Check.tuple3 (Check.choose (0, 8), Check.choose (~1, fuseCap),
                                      Check.choose (~5, 5)))
      val () = prop "prop: random operations interrupted at every comparison match an undisturbed twin"
        (Check.forAll genFuseOps showTriples
           (fn ops =>
              let
                val h = FH.fromList fuseCap start
                val g = FH.fromList fuseCap start
                fun subscript f = (ignore (f ()); false) handle Subscript => true
                fun one (x as (oc, k, b)) =
                    if oc <= 2 andalso (k < 0 orelse k >= fuseCap)
                    then subscript (fn () => FH.insert h k b) andalso snapshot h = snapshot g
                    else both (h, g) (opOf x)
              in (fuse := ~1; List.all one ops) handle Fail _ => false end))
      val () = fuse := ~1
    in () end

  fun run () =
    ( RealLaws.run ()
    ; IntLaws.run ()
    ; StringLaws.run ()
    ; realSpecific ()
    ; maxHeap ()
    ; raising ()
    )
end
