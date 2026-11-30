// Exhaustive count of plane thrackle drawings of an arbitrary connected graph, by the clean-room
// engine (engine.hpp) (drawings up to orientation-preserving homeomorphism of
// the sphere, vertices labelled).  Independent of the SAT encoding; used as a cross-check.
// usage: engine_count U0 V0 U1 V1 ...     (edges in an order in which each one touches an earlier one)
#include "engine.hpp"

int main(int argc, char **argv) {
  if (argc < 3 || argc % 2 == 0) { fprintf(stderr, "usage: engine_count U0 V0 U1 V1 ...\n"); return 2; }
  Graph g;
  for (int i = 1; i + 1 < argc; i += 2) g.add(atoi(argv[i]), atoi(argv[i + 1]));
  g.finish();
  Engine *E = new Engine(g);
  E->clear();
  E->first_edge();
  E->place(1);
  printf("%llu\n", E->leaves);
  return 0;
}
