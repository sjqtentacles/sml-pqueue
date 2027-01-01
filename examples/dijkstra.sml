(* dijkstra.sml - single-source shortest paths on one small graph, four ways:

     1. lazy deletion on PairingHeap, packing (distance, vertex) into a
        hand-written ORDERED;
     2. lazy deletion on LeftistHeap with the same ORDERED;
     3. lazy deletion on KeyedPQueue, where the distance is the priority and
        the vertex is the payload, so no packing is needed;
     4. decreaseKey on IndexedPQueue, which keeps at most one entry per
        vertex.

   All four print the same distances. Deterministic on both compilers. *)

(* directed edges (from, to, weight) *)
val dijkstraVertices = 7
val dijkstraEdges =
  [ (0, 1, 7.0), (0, 2, 9.0), (0, 5, 14.0), (1, 2, 10.0), (1, 3, 15.0)
  , (2, 3, 11.0), (2, 5, 2.0), (3, 4, 6.0), (5, 4, 9.0), (4, 3, 1.5) ]

val dijkstraAdj : (int * real) list array =
  let val a = Array.array (dijkstraVertices, [])
  in List.app (fn (u, v, w) => Array.update (a, u, (v, w) :: Array.sub (a, u)))
              (List.rev dijkstraEdges);
     a
  end

structure DistVertex : ORDERED =
struct
  type t = real * int
  fun compare ((d1 : real, v1), (d2, v2)) =
    if d1 < d2 then LESS else if d1 > d2 then GREATER else Int.compare (v1, v2)
end

(* Lazy deletion over any PQUEUE of (distance, vertex): push a fresh entry on
   every improvement and skip entries that are out of date when popped. *)
functor LazyDijkstra (Q : PQUEUE where type Elem.t = real * int) =
struct
  fun run source =
    let
      val dist = Array.array (dijkstraVertices, Real.posInf)
      val () = Array.update (dist, source, 0.0)
      fun relax u ((v, w), q) =
        let val d = Array.sub (dist, u) + w
        in if d < Array.sub (dist, v)
           then (Array.update (dist, v, d); Q.insert ((d, v), q))
           else q
        end
      fun loop q =
        case Q.deleteMin q of
            NONE => ()
          | SOME ((d, u), q') =>
              if d > Array.sub (dist, u) then loop q'        (* stale entry *)
              else loop (List.foldl (relax u) q' (Array.sub (dijkstraAdj, u)))
    in
      loop (Q.singleton (0.0, source));
      dist
    end
end

structure PairingDijkstra = LazyDijkstra (PairingHeap (DistVertex))
structure LeftistDijkstra = LazyDijkstra (LeftistHeap (DistVertex))

structure RealOrder : ORDERED =
struct
  type t = real
  fun compare (a : real, b) = if a < b then LESS else if a > b then GREATER else EQUAL
end
structure KQ = KeyedPQueue (RealOrder)

fun keyedDijkstra source =
  let
    val dist = Array.array (dijkstraVertices, Real.posInf)
    val () = Array.update (dist, source, 0.0)
    fun relax u ((v, w), q) =
      let val d = Array.sub (dist, u) + w
      in if d < Array.sub (dist, v)
         then (Array.update (dist, v, d); KQ.insert (d, v, q))
         else q
      end
    fun loop q =
      case KQ.deleteMin q of
          NONE => ()
        | SOME (d, u, q') =>
            if d > Array.sub (dist, u) then loop q'
            else loop (List.foldl (relax u) q' (Array.sub (dijkstraAdj, u)))
  in
    loop (KQ.singleton (0.0, source));
    dist
  end

fun indexedDijkstra source =
  let
    val dist = Array.array (dijkstraVertices, Real.posInf)
    val () = Array.update (dist, source, 0.0)
    val pq = IndexedPQueue.make dijkstraVertices
    val () = IndexedPQueue.insert pq source 0.0
    fun relax u (v, w) =
      let val d = Array.sub (dist, u) + w
      in if d < Array.sub (dist, v)
         then (Array.update (dist, v, d);
               if IndexedPQueue.contains pq v then IndexedPQueue.decreaseKey pq v d
               else IndexedPQueue.insert pq v d)
         else ()
      end
    fun loop () =
      case IndexedPQueue.deleteMin pq of
          NONE => ()
        | SOME (u, _) => (List.app (relax u) (Array.sub (dijkstraAdj, u)); loop ())
  in
    loop ();
    dist
  end

fun showDist d =
  if Real.isFinite d then Real.fmt (StringCvt.FIX (SOME 1)) d else "unreachable"

fun showAll dist =
  String.concatWith "  "
    (List.tabulate (dijkstraVertices,
                    fn v => Int.toString v ^ ":" ^ showDist (Array.sub (dist, v))))

val () = print "\nDijkstra from vertex 0 (vertex:distance):\n"
val () = print ("  PairingHeap, lazy deletion   " ^ showAll (PairingDijkstra.run 0) ^ "\n")
val () = print ("  LeftistHeap, lazy deletion   " ^ showAll (LeftistDijkstra.run 0) ^ "\n")
val () = print ("  KeyedPQueue, lazy deletion   " ^ showAll (keyedDijkstra 0) ^ "\n")
val () = print ("  IndexedPQueue, decreaseKey   " ^ showAll (indexedDijkstra 0) ^ "\n")
