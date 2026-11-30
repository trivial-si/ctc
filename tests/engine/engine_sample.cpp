// Random plane thrackle drawings of an arbitrary graph with at most one cycle, from the clean-room
// engine (engine.hpp) (randomised depth-first construction, first complete drawing).
// Prints one line per drawing in the engine's dump format:
//   crossings along edge 0;edge 1;...|rotations at vertices of degree >= 3|triangles
// usage: engine_sample SEED COUNT NODE_BUDGET U0 V0 U1 V1 ...
#include "engine.hpp"

int main(int argc, char **argv) {
  if (argc < 6 || argc % 2 == 1) { fprintf(stderr, "usage: engine_sample SEED COUNT NODE_BUDGET U0 V0 ...\n"); return 2; }
  u64 seed = strtoull(argv[1], 0, 10);
  int count = atoi(argv[2]);
  u64 budget = strtoull(argv[3], 0, 10);
  Graph g;
  for (int i = 4; i + 1 < argc; i += 2) g.add(atoi(argv[i]), atoi(argv[i + 1]));
  g.finish();
  Engine *E = new Engine(g);
  E->randomized = true;
  E->stop_depth = g.ne;
  int done = 0;
  for (u64 t = 0; done < count && t < (u64)count * 50; t++) {
    E->rng.seed(seed * 1000003ULL + t);
    E->clear();
    E->nodes = 0; E->node_budget = budget; E->out_of_budget = false;
    E->first_edge();
    if (!E->place(1)) continue;
    printf("%s\n", E->describe().c_str());
    done++;
  }
  return done == count ? 0 : 1;
}
