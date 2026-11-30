// NOTE FOR THIS REPOSITORY.  This file was written for a larger project.  Here it is used only
// through engine_count.cpp and engine_sample.cpp, as an independent enumeration of thrackles.
// It contains optional pruning rules (the switches woodall, p5, riii, chord_test, btrie_mode,
// earmask, ...) which are all off by default and which the two programs never switch on; comments
// that mention "the repository" or "the catalogue" refer to that other project.
//
// Clean-room thrackle drawing engine for cycles, paths and wedges C_p v C_q.
//
// A drawing is built one edge at a time on a planar map (darts with a
// counterclockwise rotation at every vertex). A new edge leaves an existing
// vertex in a chosen corner and walks through faces: each step crosses one
// boundary segment of the current face whose original edge is still required,
// subdividing that segment and cutting the face with a chord. Planarity holds
// by construction. The edge ends at a new pendant vertex or at a corner of an
// existing vertex on the final face. Required = earlier edges sharing no
// endpoint; each is crossed exactly once, nothing else is crossed.
//
// Every labelled drawing (up to orientation-preserving homeomorphism of the
// sphere) of the edge-ordered graph is produced exactly once, because the
// route of the last edge is determined by the drawing.
//
// No repository code or catalog is used here.
#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <set>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>

typedef unsigned long long u64;
static const int MAXD = 4096, MAXE = 40, MAXV = 48;

// Open-addressing map from a 64-bit hash to a 256-bit value (the catalogue's
// prefix set). Filled by one thread, then read by many.
static const int MW = 5;   // words 0-3: sets of three-edge domains, word 4: sets of five-edge paths
struct LiveMap {
  struct Slot { u64 k; u64 v[MW]; };
  std::vector<Slot> t;
  size_t n = 0;
  static u64 fix(u64 k) { return k ? k : 1; }
  void grow() {
    std::vector<Slot> old;
    old.swap(t);
    t.assign(old.empty() ? 1024 : old.size() * 2, Slot{0, {0, 0, 0, 0, 0}});
    for (const Slot &x : old)
      if (x.k) {
        size_t j = x.k & (t.size() - 1);
        while (t[j].k) j = (j + 1) & (t.size() - 1);
        t[j] = x;
      }
  }
  u64 *at(u64 k) {                 // inserted with value 0 if absent
    k = fix(k);
    if ((n + 1) * 2 > t.size()) grow();
    size_t j = k & (t.size() - 1);
    while (t[j].k && t[j].k != k) j = (j + 1) & (t.size() - 1);
    if (!t[j].k) { t[j].k = k; n++; }
    return t[j].v;
  }
  const u64 *find(u64 k) const {
    if (t.empty()) return nullptr;
    k = fix(k);
    size_t j = k & (t.size() - 1);
    while (t[j].k && t[j].k != k) j = (j + 1) & (t.size() - 1);
    return t[j].k ? t[j].v : nullptr;
  }
  size_t size() const { return n; }
};

struct Graph {
  int ne = 0, nv = 0;
  int eu[MAXE], ev[MAXE];
  u64 req[MAXE];
  bool closing[MAXE];
  int first_cycle = 0;   // edges of the first cycle (for near-miss classes)
  struct Ear { int e1, e2, e3, x2, x3; };   // three-edge path and its two middle vertices
  std::vector<Ear> ears; // root-preserving Woodall positions of every cycle
  std::vector<int> paths5; // first edge of every root-preserving five-edge path of a cycle
  void add_cycle_paths5(int first, int len) {
    if (len < 9) return;
    for (int j = 0; j + 4 <= len - 1; j++) paths5.push_back(first + j);
  }
  int vplaced[MAXE + 1]; // vertices present once the first k edges are placed
  int ear_closed_by[MAXE]; // index of the ear whose last edge is k, or -1
  int tri_cap[MAXE + 1];   // faces that edges k.. can still enter or put a vertex in
  int tri_budget[MAXE];    // bad triangles edge k may leave behind (large = no limit)
  // positions of a cycle whose edges are first..first+len-1 in order
  void add_cycle_ears(int first, int len, bool all_positions) {
    if (len < 5) return;
    for (int i = all_positions ? 0 : 1; i <= (all_positions ? len - 1 : len - 2); i++) {
      int e1 = first + (i + len - 1) % len, e2 = first + i, e3 = first + (i + 1) % len;
      ears.push_back({e1, e2, e3, -1, -1});
    }
  }
  void add(int u, int v) { eu[ne] = u; ev[ne] = v; ne++; }
  void finish() {
    bool seen[MAXV];
    memset(seen, 0, sizeof seen);
    nv = 0;
    for (int e = 0; e < ne; e++) {
      if (e == 0) {
        seen[eu[0]] = seen[ev[0]] = true;
        closing[0] = false;
      } else {
        if (!seen[eu[e]]) std::swap(eu[e], ev[e]);
        if (!seen[eu[e]]) { fprintf(stderr, "edge %d is disconnected\n", e); exit(2); }
        closing[e] = seen[ev[e]];
        seen[ev[e]] = true;
      }
      nv = std::max(nv, std::max(eu[e], ev[e]) + 1);
      int placed = 0;
      for (int v = 0; v < MAXV; v++) placed += seen[v];
      vplaced[e + 1] = placed;
      req[e] = 0;
      for (int f = 0; f < e; f++)
        if (eu[f] != eu[e] && eu[f] != ev[e] && ev[f] != eu[e] && ev[f] != ev[e])
          req[e] |= 1ULL << f;
    }
    vplaced[0] = 0;
    tri_cap[ne] = 0;
    for (int e = ne - 1; e >= 0; e--) {
      int r = __builtin_popcountll(req[e]);
      tri_cap[e] = tri_cap[e + 1] + (r ? r - 1 + (closing[e] ? 0 : 1) : 0);
      tri_budget[e] = 1 << 20;
    }
    // A bad triangle with a side on edge k is repaired only by a later vertex
    // inside it, or by a later edge that crosses k on that side of the triangle.
    // Such a triangle is (x, y, k) with x and y crossing k at neighbouring points,
    // and the face on the other side of that piece of k is not a triangle (x and y
    // cross once), so every bad triangle on k has its own piece of k and a later
    // edge, which crosses k once, repairs at most one. The count below is valid
    // when no later edge can first cut the triangle and be repaired in turn, which
    // holds for the last three edges of a path that closes.
    for (int e = std::max(0, ne - 3); e < ne; e++) {
      bool chain = false;
      for (int m = e + 1; m < ne && !chain; m++) {
        if (!closing[m] && m > e + 1) chain = true;                    // a vertex after an intermediate edge
        for (int m2 = m + 1; m2 < ne; m2++) if (req[m2] >> m & 1) chain = true;
        if (m + 1 < ne && !closing[m + 1] && m + 1 > e + 1) chain = true;
      }
      if (chain) continue;
      int b = nv - vplaced[e + 1];
      for (int m = e + 1; m < ne; m++) if (req[m] >> e & 1) b += 1;
      tri_budget[e] = b;
    }
    for (int e = 0; e < MAXE; e++) ear_closed_by[e] = -1;
    for (size_t i = 0; i < ears.size(); i++) {
      const Ear &E = ears[i];
      int last = std::max(E.e1, std::max(E.e2, E.e3));
      if (last == E.e3 && E.e1 < E.e3) ear_closed_by[last] = (int)i;
    }
    for (auto &E : ears) {                 // e1 = (x1, x2), e2 = (x2, x3), e3 = (x3, x4)
      E.x2 = eu[E.e2];
      E.x3 = ev[E.e2];
      if (ev[E.e1] != E.x2 || eu[E.e3] != E.x3) { fprintf(stderr, "ear is not a directed path\n"); exit(2); }
    }
  }
  // darts in every state with the first k edges placed (it does not depend on the state)
  int darts_at(int k) const {
    int n = 2 * k;
    for (int e = 0; e < k; e++) n += 4 * __builtin_popcountll(req[e]);
    return n;
  }
};

// kind: cycle P | path P | wedge P Q | lollipop P Q (cycle then tail) |
//       tadpole P Q (tail of Q edges first, then the cycle, closed last)
static inline Graph make_graph(const std::string &kind, int p, int q) {
  Graph g;
  if (kind == "cycle" || kind == "cycleall") {
    for (int i = 0; i < p; i++) g.add(i, (i + 1) % p);
    g.first_cycle = p;
    g.add_cycle_ears(0, p, kind == "cycleall");
    g.add_cycle_paths5(0, p);
  } else if (kind == "path") {
    for (int i = 0; i < p; i++) g.add(i, i + 1);
  } else if (kind == "wedge") {
    for (int i = 0; i < p; i++) g.add(i, (i + 1) % p);
    int prev = 0;
    for (int j = 0; j < q; j++) {
      int next = j == q - 1 ? 0 : p + j;
      g.add(prev, next);
      prev = next;
    }
    g.first_cycle = p;
    g.add_cycle_ears(0, p, false);
    g.add_cycle_ears(p, q, false);
    g.add_cycle_paths5(p, q);
  } else if (kind.rfind("wedgem", 0) == 0) {
    // wedge with the second cycle b_0..b_{q-1} built as two arms from the root
    // and closed last at b_m, m = digits after the name (wedgem3 6 6)
    int m = atoi(kind.c_str() + 6);
    for (int i = 0; i < p; i++) g.add(i, (i + 1) % p);
    auto u = [&](int j) { return j % q == 0 ? 0 : p + j - 1; };   // u_j joins b_{j-1} and b_j
    for (int j = 0; j < m; j++) g.add(u(j), u(j + 1));
    for (int j = q - 1; j > m; j--) g.add(u(j + 1), u(j));
    g.add(u(m + 1), u(m));
    g.first_cycle = p;
  } else if (kind.rfind("bwedge", 0) == 0) {
    // positive control for the wedge: the first cycle without its edge m (digits
    // after the name), drawn as a path through the root, then the second cycle
    // from the root, closed last. The graph is C_q with two tails at the root, so
    // it has drawings, and the closing edge meets the same root as in the wedge.
    int m = atoi(kind.c_str() + 6);
    for (int s = 1; s < p; s++) g.add((m + s) % p, (m + s + 1) % p);
    int prev = 0;
    for (int j = 0; j < q; j++) {
      int next = j == q - 1 ? 0 : p + j;
      g.add(prev, next);
      prev = next;
    }
    g.first_cycle = p - 1;
    g.add_cycle_ears(p - 1, q, false);
    g.add_cycle_paths5(p - 1, q);
  } else if (kind == "lollipop") {
    for (int i = 0; i < p; i++) g.add(i, (i + 1) % p);
    int prev = 0;
    for (int j = 0; j < q; j++) { g.add(prev, p + j); prev = p + j; }
    g.first_cycle = p;
    g.add_cycle_ears(0, p, false);
  } else if (kind == "tadpole") {
    int prev = 0;
    for (int j = 0; j < q; j++) { g.add(prev, p + j); prev = p + j; }
    for (int i = 0; i < p; i++) g.add(i, (i + 1) % p);
    g.first_cycle = 0;
    g.add_cycle_ears(q, p, false);
    g.add_cycle_paths5(q, p);
  } else {
    fprintf(stderr, "unknown graph kind %s\n", kind.c_str());
    exit(2);
  }
  g.finish();
  return g;
}

struct Engine {
  const Graph &G;
  int org[MAXD], rot[MAXD], rin[MAXD];
  signed char lab[MAXD];
  bool fw[MAXD];
  int nd = 0, nx = 0;       // darts, vertices (original ids first, crossings after)
  int vdart[MAXV];          // one dart leaving each original vertex, or -1
  int edart[MAXE];          // first forward dart of each original edge
  int face[MAXD], uf[MAXD]; // scratch for the reachability test

  // ---- exact enumeration controls ----
  int prune_min = 99;       // run the reachability test when at least this many labels remain
  bool mirror = false;      // keep one of each mirror pair (fix the first binary branch)
  int multi = 0;            // branch points with a real choice above the current node
  std::vector<int> dec;     // decisions taken on the current branch
  const std::vector<int> *replay = nullptr;
  int collect_depth = -1;
  std::vector<std::vector<int>> *collected = nullptr;
  int cube_depth = -1;      // states at this depth are handed to cube_sink
  std::function<void(Engine &)> cube_sink;
  u64 leaves = 0, nodes = 0, dead = 0;
  u64 nodes_last = 0, precheck_rejects = 0;   // walk nodes on the last edge; states cut by the precheck
  bool precheck = false;    // closing edge: prune when no remaining label borders the target
  u64 last_labels = 0;
  bool chord_test = false;   // closing edge: reject states that fail the chord test
  u64 depth_count[MAXE + 1];
  bool want_dump = false, want_defect = false, want_skip = false;
  u64 defect_hist[MAXE + 2], skip_hist[16];
  int skip_class = 0;
  std::vector<std::string> dumps;
  // ---- randomized construction ----
  bool randomized = false;
  std::mt19937_64 rng;
  int stop_depth = -1;
  u64 node_budget = 0;
  bool out_of_budget = false;
  // ---- closing defect scratch ----
  int best_cross = -1;
  u64 defect_nodes = 0, defect_budget = 0, closures = 0;
  u64 reach_labels = 0;
  bool reach_hit = false;

  explicit Engine(const Graph &g) : G(g) { reset_counters(); clear(); memset(cpos, 0, sizeof cpos); }
  void clear() { nd = 0; nx = G.nv; memset(vdart, -1, sizeof vdart); dec.clear(); multi = 0; }
  void reset_counters() {
    leaves = nodes = dead = nodes_last = precheck_rejects = 0;
    memset(depth_count, 0, sizeof depth_count);
    memset(defect_hist, 0, sizeof defect_hist);
    memset(skip_hist, 0, sizeof skip_hist);
    memset(woodall_cuts, 0, sizeof woodall_cuts);
    memset(retained, 0, sizeof retained);
    memset(p5_hist, 0, sizeof p5_hist);
    memset(mf_hist, 0, sizeof mf_hist);
    memset(ublk_ok, 0, sizeof ublk_ok);
    memset(mf_of, -1, sizeof mf_of);
    memset(uprime5, 0, sizeof uprime5);
    memset(nodes_by_edge, 0, sizeof nodes_by_edge);
    memset(uprime, 0, sizeof uprime);
    memset(tri_hist, 0, sizeof tri_hist);
    memset(bad_hist, 0, sizeof bad_hist);
    memset(ear_hist, 0, sizeof ear_hist);
    woodall_walk_cuts = woodall_leaf_rejects = 0;
  }

  // ---- primitive map edits (strictly last-in first-out) ----
  struct Split { int g, p, s, v; bool moved_v, moved_e; };
  Split split(int g) {
    int t = g ^ 1, v = org[t], n = nd, n1 = nd + 1, x = nx++;
    nd += 2;
    Split r{g, rin[t], rot[t], v, false, false};
    lab[n] = lab[g]; fw[n] = fw[g];
    lab[n1] = lab[g]; fw[n1] = !fw[g];
    org[n1] = v;
    if (r.p == t) { rot[n1] = n1; rin[n1] = n1; }
    else { rot[r.p] = n1; rin[n1] = r.p; rot[n1] = r.s; rin[r.s] = n1; }
    org[t] = x; org[n] = x;
    rot[n] = t; rin[t] = n; rot[t] = n; rin[n] = t;
    hface[n] = hface[g]; hface[n1] = hface[t];
    if (v < G.nv && vdart[v] == t) { vdart[v] = n1; r.moved_v = true; }
    if (edart[(int)lab[g]] == t) { edart[(int)lab[g]] = n1; r.moved_e = true; }
    return r;
  }
  void unsplit(const Split &r) {
    int t = r.g ^ 1;
    if (r.moved_e) edart[(int)lab[r.g]] = t;
    if (r.moved_v) vdart[r.v] = t;
    org[t] = r.v;
    if (r.p == t) { rot[t] = t; rin[t] = t; }
    else { rot[r.p] = t; rin[t] = r.p; rot[t] = r.s; rin[r.s] = t; }
    nd -= 2; nx--;
  }
  void insert_after(int c, int a) {
    int s = rot[c];
    rot[c] = a; rin[a] = c; rot[a] = s; rin[s] = a;
  }
  void remove_dart(int a) {
    int c = rin[a], s = rot[a];
    rot[c] = s; rin[s] = c;
  }
  // chord from the corner after c1 to the corner after c2 (same face)
  int link(int c1, int c2, int e) {
    int a = nd, b = nd + 1;
    nd += 2;
    org[a] = org[c1]; org[b] = org[c2];
    lab[a] = lab[b] = (signed char)e; fw[a] = true; fw[b] = false;
    hface[a] = hface[b] = hface[c1];
    insert_after(c1, a);
    insert_after(c2, b);
    return a;
  }
  void unlink() {
    remove_dart(nd - 1);
    remove_dart(nd - 2);
    nd -= 2;
  }
  int pendant(int c, int e, int newv) {
    int a = nd, b = nd + 1;
    nd += 2;
    org[a] = org[c]; org[b] = newv;
    lab[a] = lab[b] = (signed char)e; fw[a] = true; fw[b] = false;
    hface[a] = hface[b] = hface[c];
    insert_after(c, a);
    rot[b] = b; rin[b] = b;
    vdart[newv] = b;
    return a;
  }
  void unpendant(int newv) {
    vdart[newv] = -1;
    remove_dart(nd - 2);
    nd -= 2;
  }
  void first_edge() {
    int a = G.eu[0], b = G.ev[0];
    org[0] = a; org[1] = b;
    lab[0] = lab[1] = 0; fw[0] = true; fw[1] = false;
    rot[0] = rin[0] = 0; rot[1] = rin[1] = 1;
    nd = 2; nx = G.nv;
    vdart[a] = 0; vdart[b] = 1; edart[0] = 0;
  }
  void undo_first_edge() { vdart[G.eu[0]] = vdart[G.ev[0]] = -1; nd = 0; }

  // ---- sound pruning: every remaining label, and the target if any, must be
  // reachable from the current face through segments of remaining labels ----
  int find(int a) { while (uf[a] != a) a = uf[a] = uf[uf[a]]; return a; }
  bool reachable(int c, u64 mask, int target) {
    for (int d = 0; d < nd; d++) face[d] = -1;
    int nf = 0;
    for (int d = 0; d < nd; d++) {
      if (face[d] >= 0) continue;
      int x = d;
      do { face[x] = nf; x = rin[x ^ 1]; } while (x != d);
      uf[nf] = nf; nf++;
    }
    for (int d = 0; d < nd; d += 2)
      if (mask >> lab[d] & 1) {
        int a = find(face[d]), b = find(face[d ^ 1]);
        if (a != b) uf[a] = b;
      }
    int root = find(face[c]);
    u64 got = 0;
    bool hit = target < 0;
    for (int d = 0; d < nd; d++)
      if (find(face[d]) == root) {
        if (mask >> lab[d] & 1) got |= 1ULL << lab[d];
        if (org[d] == target) hit = true;
      }
    reach_labels = got;
    reach_hit = hit;
    return got == mask && hit;
  }

  // a fixed buffer would overflow: stop rather than lose options silently
  [[noreturn]] static void overflow() { fprintf(stderr, "option buffer overflow: enumeration would be incomplete\n"); abort(); }

  // ---- branching helper ----
  template <class F> bool branch(int n, F &&body) {
    if (n == 0) return false;
    if (replay && dec.size() < replay->size()) {
      int i = (*replay)[dec.size()];
      dec.push_back(i);
      if (n > 1) multi++;
      bool ok = body(i);
      if (n > 1) multi--;
      dec.pop_back();
      return ok;
    }
    if (randomized) {
      int idx[256];
      for (int i = 0; i < n; i++) idx[i] = i;
      for (int i = n - 1; i > 0; i--) std::swap(idx[i], idx[rng() % (i + 1)]);
      for (int k = 0; k < n; k++) {
        if (out_of_budget) return false;
        dec.push_back(idx[k]);        // on success dec keeps the whole path, so it can be replayed
        if (body(idx[k])) return true;
        dec.pop_back();
      }
      return false;
    }
    int limit = n;
    if (mirror && multi == 0 && n > 1) {
      // the drawing so far has no choice in it, so it is its own mirror image
      // and the options here come in mirror pairs
      if (n != 2) { fprintf(stderr, "mirror reduction needs a binary first branch\n"); exit(3); }
      limit = 1;
    }
    if (n > 1) multi++;
    for (int i = 0; i < limit; i++) {
      dec.push_back(i);
      body(i);
      dec.pop_back();
    }
    if (n > 1) multi--;
    return false;
  }

  // ---- the search ----
  bool place(int k) {
    bool replaying = replay && dec.size() < replay->size();
    if (!replaying) depth_count[k]++;
    ublk_ok[k] = false;
    if (reflect && !replaying && k == G.first_cycle && k < G.ne &&
        !(reflect == 2 ? sign_reflection_canonical(k) : reflection_canonical(k))) return false;
    if (host && k == G.first_cycle && k > 0 && k < G.ne) host_build();
    if (host_on && k >= G.first_cycle && k < G.ne) hcur[k] = hend[k];
    if (host == 2 && host_on && k > G.first_cycle && !G.closing[k - 1]) host_selfcheck(k);
    if (blive_by_rank && k == G.first_cycle && k < G.ne) {
      ClassKey v, w;
      cycle_sign_keys(k, v, w);
      ClassKey c = std::min(v, w);
      if (bkey_free) {
        int nfree = 0;
        for (const Graph::Ear &E : G.ears)
          if (std::max(E.e1, std::max(E.e2, E.e3)) < k && !ear_blocked(E, k, tau_walk(E, nullptr, 0))) nfree++;
        c.insert(c.begin(), (signed char)nfree);
      }
      first_rank = bclass_rank->at(c);
      blive = &(*blive_by_rank)[first_rank];
    }
    // the two catalogue tests are cheap and cut the most, so they come first
    if (earmask && btrie_mode == 2) {
      // second-cycle domains that are complete and hold no vertex of the rest of the graph
      uprime[k] = k ? uprime[k - 1] : 0;
      int i = k ? G.ear_closed_by[k - 1] : -1;
      if (i >= 0 && in_cycle(G.ears[i].e2)) {
        const Graph::Ear &E = G.ears[i];
        if (!(ear_inside(E, k, tau_walk(E, nullptr, 0)) & ~bvmask)) uprime[k] |= 1u << (E.e2 - bfirst - 1);
      }
      if (!replaying && uprime[k] && k < G.ne) {
        const u64 *v = blive->find(bhash);
        if (v && !(v[uprime[k] >> 6] >> (uprime[k] & 63) & 1)) { earmask_cuts++; return false; }
      }
    }
    if ((p5 & 2) && btrie_mode == 2) {
      // five-edge paths of the second cycle that are complete and that no outside vertex blocks
      uprime5[k] = k ? uprime5[k - 1] : 0;
      if (k >= 5 && in_cycle(k - 5) && in_cycle(k - 1))
        for (int first : G.paths5)
          if (first == k - 5 && !(path5_odd(first, k, z5_walk(first)) & ~bvmask)) uprime5[k] |= 1u << (first - bfirst);
      if (!replaying && uprime5[k] && k < G.ne) {
        const u64 *v = blive->find(bhash);
        if (v && !(v[4] >> uprime5[k] & 1)) { p5_cuts++; return false; }
      }
    }
    if ((woodall & 2) && !replaying && k >= 3 && k < G.ne && !woodall_feasible(k)) { woodall_cuts[k]++; return false; }
    if (k == mf_edge) mf_edge = -1;
    if (riii == 2 && !replaying && k >= 3 && k < G.ne && !riii_feasible(k)) { riii_state_cuts++; return false; }
    if (!replaying) retained[k]++;
    if (randomized && k == stop_depth) return true;
    if (!replaying && collect_depth == k && collected) { collected->push_back(dec); return false; }
    if (!replaying && cube_depth == k) { cube_sink(*this); return false; }
    if (want_defect && k == G.ne - 1) {
      int def = closing_defect(k, 0);
      int total = __builtin_popcountll(G.req[k]);
      defect_hist[def < 0 ? total + 1 : def]++;
      if (want_skip) skip_hist[skip_class]++;
    }
    if (k == G.ne) {
      if ((woodall & 1) || count_ears) {
        int empty = empty_ears_complete();
        if (count_ears) ear_hist[empty]++;
        if ((woodall & 1) && empty) { woodall_leaf_rejects++; return false; }
      }
      if (riii && triangles(nullptr)) { riii_leaf_rejects++; return false; }
      if ((p5 & 1) && free_paths5()) { p5_leaf_rejects++; return false; }
      leaves++;
      if (count_p5) p5_hist[__builtin_popcountll(free_paths5())]++;
      if (count_tri) {
        std::vector<int> t;
        int bad = triangles(&t);
        tri_hist[std::min<size_t>(63, t.size() / 4)]++;
        bad_hist[std::min(63, bad)]++;
      }
      if (btrie_mode == 1 && (bclass_collect || bclass_rank)) {
        ClassKey v, w;
        cycle_sign_keys(G.ne, v, w);
        ClassKey c = std::min(v, w);
        if (bkey_free) {
          int nfree = 0;
          for (const Graph::Ear &E : G.ears)
            if (!ear_blocked(E, G.ne, tau_walk(E, nullptr, 0))) nfree++;
          c.insert(c.begin(), (signed char)nfree);
        }
        if (bclass_collect) { bclass_collect->insert(c); return false; }
        if (bclass_rank->at(c) < brank_min) return false;
        brecorded++;
      }
      if (btrie_mode == 1) {
        // which domains of this cycle drawing hold none of its own vertices
        u64 m = 0;
        for (size_t i = 0; i < G.ears.size(); i++)
          if (!ear_blocked(G.ears[i], G.ne, tau_walk(G.ears[i], nullptr, 0))) m |= 1ULL << i;
        // every set U of domains that this drawing leaves room for (U avoids m)
        auto it = bdown->find(m);
        if (it == bdown->end()) {
          std::array<u64, MW> d{};
          int nb = (int)G.ears.size();
          if (nb > 6 + 2) { fprintf(stderr, "ear masks: at most 8 domains are supported\n"); abort(); }
          for (u64 U = 0; U < (1ULL << nb); U++) if (!(U & m)) d[U >> 6] |= 1ULL << (U & 63);
          it = bdown->emplace(m, d).first;
        }
        std::array<u64, MW> d = it->second;
        {
          // sets of five-edge paths that this drawing leaves room for
          u64 m5 = free_paths5();
          int np = (int)G.paths5.size();
          if (np > 6) { fprintf(stderr, "five-edge paths: at most 6 are supported\n"); abort(); }
          for (u64 U = 0; U < (1ULL << np); U++) if (!(U & m5)) d[4] |= 1ULL << U;
        }
        auto merge = [&](u64 *v) {                       // false if nothing new
          bool fresh = false;
          for (int i = 0; i < MW; i++) { if (d[i] & ~v[i]) fresh = true; v[i] |= d[i]; }
          return fresh;
        };
        merge(blive->at(binit));
        for (size_t i = bstack.size(); i-- > 0;)
          if (!merge(blive->at(bstack[i]))) break;       // its prefixes have these bits already
      }
      if (want_dump) dumps.push_back(describe());
      return false;
    }
    int a = G.eu[k];
    if (k == 0) {
      first_edge();
      bool ok = place(1);
      if (!ok) undo_first_edge();
      return ok;
    }
    int corners[16], nc = 0, d = vdart[a];
    do { if (nc >= 16) overflow(); corners[nc++] = d; d = rot[d]; } while (d != vdart[a]);
    return branch(nc, [&](int i) { return walk(k, corners[i], G.req[k], true); });
  }

  bool walk(int k, int c, u64 mask, bool first) {
    nodes++;
    nodes_by_edge[k]++;
    if (k == G.ne - 1) {
      nodes_last++;
      if (first && precheck && mask) {
        // labels on faces around the target: the last crossing must be one of them
        last_labels = 0;
        int t0 = vdart[G.ev[k]], t = t0;
        do {
          int e = t;
          do { last_labels |= 1ULL << lab[e]; e = rin[e ^ 1]; } while (e != t);
          t = rot[t];
        } while (t != t0);
      }
      if (precheck && mask && !(mask & last_labels)) { precheck_rejects++; return false; }
      if (first && chord_test && mask && !chords_allow(k)) return false;
    }
    if (node_budget && nodes > node_budget) { out_of_budget = true; return false; }
    if (host_on && k >= G.first_cycle &&
        !(hreach[(size_t)hface[c] << G.first_cycle | (mask & hmask)] & hcur[k])) { host_cuts++; return false; }
    int target = G.closing[k] ? G.ev[k] : -1;
    if (first && walk_active && k == walk_edge) wpar = 0;
    if (first) ebad = 0;
    if (mask == 0) {
      if (target < 0) {
        if (walk_active && k == walk_edge && wpar != walk_need) { woodall_walk_cuts++; return false; }
        if (riii == 2 && k == G.ne - 1 && cbad != 0) { riii_cuts++; return false; }
        if (k == mf_edge && mf_entered != (1u << mf_n) - 1) { mustfix_cuts++; return false; }
        int a = pendant(c, k, G.ev[k]);
        if (first) edart[k] = a;
        if ((woodall & 2) && !first && new_ear_dead(k, c)) { woodall_walk_cuts++; unpendant(G.ev[k]); return false; }
        bool ok = place(k + 1);
        if (!ok) unpendant(G.ev[k]);
        return ok;
      }
      int opts[16], no = 0, d = c;
      do { if (org[d] == target) { if (no >= 16) overflow(); opts[no++] = d; } d = rin[d ^ 1]; } while (d != c);
      if (no == 0) { dead++; return false; }
      return branch(no, [&](int i) {
        int a = link(c, opts[i], k);
        if (first) edart[k] = a;
        if ((woodall & 2) && !first && new_ear_dead(k, c)) { woodall_walk_cuts++; unlink(); return false; }
        if (riii == 2 && k == G.ne - 1 && cbad != 0) { riii_cuts++; unlink(); return false; }
        bool ok = place(k + 1);
        if (!ok) unlink();
        return ok;
      });
    }
    if (__builtin_popcountll(mask) >= prune_min && !reachable(c, mask, target)) { dead++; return false; }
    int cand[256], n = 0, d = c;
    do { if (mask >> lab[d] & 1) { if (n >= 256) overflow(); cand[n++] = d; } d = rin[d ^ 1]; } while (d != c);
    if (n == 0) { dead++; return false; }
    return branch(n, [&](int i) {
      int g = cand[i];
      if (k == brefl_k && lab[g] == brefl_l && !fw[g]) { brefl_cuts++; return false; }
      u64 bit = 1ULL << lab[g];
      uint32_t saved = wpar;
      if (walk_active && k == walk_edge) {
        // a domain whose three edges are all crossed must already hold the new vertex
        wpar ^= walk_tau[g];
        for (uint32_t t = walk_ears_of_label[(int)lab[g]]; t; t &= t - 1) {
          int j = __builtin_ctz(t);
          if (!((mask & ~bit) & walk_labels[j]) && !(wpar >> j & 1)) { wpar = saved; woodall_walk_cuts++; return false; }
        }
      }
      u64 saved_h = bhash;
      bool pushed = false;
      if (btrie_mode && in_cycle(k) && in_cycle(lab[g])) {
        bhash = bmix(bhash, btoken(k, g));
        if (btrie_mode == 2) {
          const u64 *v = blive->find(bhash);
          if (!v) { bhash = saved_h; wpar = saved; btrie_cuts++; return false; }
          if (earmask && uprime[k] && !(v[uprime[k] >> 6] >> (uprime[k] & 63) & 1)) { bhash = saved_h; wpar = saved; earmask_cuts++; return false; }
          if ((p5 & 2) && uprime5[k] && !(v[4] >> uprime5[k] & 1)) { bhash = saved_h; wpar = saved; p5_cuts++; return false; }
        } else { bstack.push_back(bhash); pushed = true; }
      }
      uint32_t saved_ent = mf_entered;
      if (k == mf_edge) {
        int t = g ^ 1;
        if (t < mf_nd0 && mf_of[t] >= 0) mf_entered |= 1u << mf_of[t];
        if (!mustfix_ok(mask & ~bit)) { mf_entered = saved_ent; bhash = saved_h; wpar = saved; if (pushed) bstack.pop_back(); mustfix_cuts++; return false; }
      }
      int saved_cbad = cbad, saved_ebad = ebad;
      // the closing edge is about to enter the face beyond g: is it a bad triangle?
      if (riii == 2 && k == G.ne - 1 && tri_state(g ^ 1) == 2) cbad--;
      Split s = split(g);
      int a = link(c, nd - 2, k);   // nd-2 is the far half x->v of the split segment
      if (first) edart[k] = a;
      bool ok = false, dead = false;
      if (riii == 2 && k >= G.ne - 3) {
        // the two pieces of the face just cut stay as they are for this edge
        ebad += (tri_state(a) == 2) + (tri_state(a ^ 1) == 2);
        if (ebad > G.tri_budget[k]) dead = true;
        if (!dead && k == G.ne - 1) {
          int left = __builtin_popcountll(mask & ~bit);   // faces still to enter after the one beyond g
          if (G.closing[k] && left) left--;               // the last of them holds the target vertex
          if (cbad > left) dead = true;
        }
        if (dead) riii_cuts++;
      }
      if (dead) {}
      else if ((woodall & 2) && !first && new_ear_dead(k, c)) woodall_walk_cuts++;
      else ok = walk(k, g ^ 1, mask & ~bit, false);
      if (!ok) { unlink(); unsplit(s); }
      wpar = saved;
      bhash = saved_h;
      cbad = saved_cbad;
      ebad = saved_ebad;
      mf_entered = saved_ent;
      if (pushed) bstack.pop_back();
      return ok;
    });
  }

  // crossing sequence along each edge, with the side each crossing edge comes from
  std::string describe() {
    std::string out;
    for (int e = 0; e < G.ne; e++) {
      out += (e ? ";" : "");
      if (e >= placed_edges()) continue;
      int f = edart[e];
      bool any = false;
      while (org[f ^ 1] >= G.nv) {
        int r = rot[f ^ 1];           // points to the right of e at the crossing
        out += (any ? "," : "");
        out += std::to_string((int)lab[r]);
        out += fw[r] ? "+" : "-";
        any = true;
        f = rot[r];                   // opposite dart at a degree-four crossing
      }
    }
    out += "|";
    for (int v = 0; v < G.nv; v++) {
      int d0 = vdart[v];
      if (d0 < 0) continue;
      int d = d0, deg = 0;
      do { deg++; d = rot[d]; } while (d != d0);
      if (deg < 3) continue;
      out += "v" + std::to_string(v) + ":";
      do { out += std::to_string((int)lab[d]) + (fw[d] ? "o" : "i") + " "; d = rot[d]; } while (d != d0);
    }
    out += "|";
    std::vector<int> t;
    triangles(&t);
    for (size_t i = 0; i < t.size(); i += 4)
      out += std::to_string(t[i]) + "." + std::to_string(t[i + 1]) + "." + std::to_string(t[i + 2]) + (t[i + 3] ? "+" : "-") + " ";
    return out;
  }
  int placed_edges() const {
    int k = 0, n = 0;
    while (k < G.ne && n < nd) { n += 2 + 4 * __builtin_popcountll(G.req[k]); k++; }
    return k;
  }

  // ---- faces of the first part as a host for the rest (after the endpoint
  // relations of docs/THRACKLE_PLACEMENT_NECESSITY_STAGE13.md) ----
  // Once edges 0..first_cycle-1 are drawn their faces are fixed. A later edge
  // that still has to cross the set S of those edges, once each, can only move
  // from host face f to a face in hreach[f][S]. This ignores every later edge,
  // so it is a necessary condition. The last edge must end in a host face at
  // its target vertex; going backwards along the path, hend[k] is the set of
  // host faces in which edge k may end.
  int host = 0;
  bool host_on = false;
  int nhf = 0;
  int hface[MAXD];
  std::vector<u64> hreach;
  u64 hend[MAXE + 1], hmask = 0, host_cuts = 0, host_state_cuts = 0;
  void host_build() {
    int np = G.first_cycle;
    host_on = false;
    for (int d = 0; d < nd; d++) hface[d] = -1;
    nhf = 0;
    for (int d = 0; d < nd; d++) {
      if (hface[d] >= 0) continue;
      int x = d;
      do { hface[x] = nhf; x = rin[x ^ 1]; } while (x != d);
      nhf++;
    }
    if (nhf > 64 || np > 12) return;
    // the rest must be a path from one vertex that closes at the end
    for (int k = np + 1; k < G.ne; k++) if (G.eu[k] != G.ev[k - 1]) return;
    if (!G.closing[G.ne - 1]) return;
    hmask = (1ULL << np) - 1;
    hreach.assign((size_t)nhf << np, 0);
    for (int f = 0; f < nhf; f++) hreach[(size_t)f << np] = 1ULL << f;
    for (u64 S = 1; S < (1ULL << np); S++)
      for (int d = 0; d < nd; d++)
        if (S >> lab[d] & 1)
          hreach[(size_t)hface[d] << np | S] |= hreach[(size_t)hface[d ^ 1] << np | (S & ~(1ULL << lab[d]))];
    u64 at_target = 0;
    int t0 = vdart[G.ev[G.ne - 1]], t = t0;
    do { at_target |= 1ULL << hface[t] | 1ULL << hface[t ^ 1]; t = rot[t]; } while (t != t0);
    hend[G.ne - 1] = at_target;
    for (int k = G.ne - 2; k >= np; k--) {
      u64 S = G.req[k + 1] & hmask, e = 0;
      for (int g = 0; g < nhf; g++)
        if (hreach[(size_t)g << np | S] & hend[k + 1]) e |= 1ULL << g;
      hend[k] = e;
    }
    // host faces inside each Woodall domain of the first part: a face is inside
    // when a walk to it from a face at an outer end of the path crosses the
    // domain's boundary curve an odd number of times
    nha = 0;
    for (size_t i = 0; i < G.ears.size() && i < 32; i++) {
      const Graph::Ear &E = G.ears[i];
      if (std::max(E.e1, std::max(E.e2, E.e3)) >= np) break;
      for (int d = 0; d < nd; d++) tmark[d] = 0;
      tau_walk(E, tmark, 1);
      signed char side[64];
      memset(side, -1, sizeof side);
      int stack[64], sp = 0;
      int f0 = hface[vdart[G.eu[E.e1]]];
      side[f0] = 0;
      stack[sp++] = f0;
      while (sp) {
        int f = stack[--sp];
        for (int d = 0; d < nd; d++)
          if (hface[d] == f && side[hface[d ^ 1]] < 0) {
            side[hface[d ^ 1]] = side[f] ^ (int)(tmark[d] & 1);
            stack[sp++] = hface[d ^ 1];
          }
      }
      u64 in = 0;
      for (int f = 0; f < nhf; f++) if (side[f] == 1) in |= 1ULL << f;
      hin[nha++] = in;
    }
    host_on = true;
  }
  int nha = 0;                 // domains of the first part (they come first in G.ears)
  u64 hin[32], hcur[MAXE + 1];
  // the vertex made by edge k-1: the tables and the parity walk must agree on
  // which domains of the first part hold it
  void host_selfcheck(int k) const {
    int v = G.ev[k - 1];
    for (int i = 0; i < nha; i++) {
      const Graph::Ear &E = G.ears[i];
      bool a = ear_inside(E, k, tau_walk(E, nullptr, 0)) >> v & 1;
      bool b = hin[i] >> hface[vdart[v]] & 1;
      if (a != b) { fprintf(stderr, "host self-check failed: domain %d, vertex %d\n", i, v); abort(); }
    }
  }

  // ---- Woodall minimality (the repository's relative-shortening theorem) ----
  // For a three-edge path e1 e2 e3 on one cycle with middle vertices x2, x3, the
  // edges e1 and e3 cross at a point y. The closed curve tau = e1[y..x2], e2,
  // e3[x3..y] bounds the Woodall domain: the side that does not hold the outer
  // ends of e1 and e3. If the domain holds no vertex, the path can be replaced by
  // a single edge and the drawing stays a thrackle (the Cairns-Nikolayevsky
  // criterion, equation (2) of docs/RELATIVE_SHORTENING_TRICHOTOMY.md), giving a
  // drawing of the wedge with that cycle two shorter. A wedge whose two shorter
  // wedges have no drawing therefore has a vertex in every such domain.
  //
  // A vertex is inside iff a path to it from an outer end crosses tau an odd
  // number of times. Graph edges serve as the path: bit f of P says that edge f
  // crosses tau an odd number of times.
  int woodall = 0;            // 1 filter complete drawings, 2 prune during the search, 3 both
  bool count_ears = false;    // histogram of empty domains over complete drawings
  u64 woodall_cuts[MAXE + 1], ear_hist[MAXE + 1];
  u64 woodall_walk_cuts = 0, woodall_leaf_rejects = 0;
  uint32_t tmark[MAXD], walk_tau[MAXD];
  int frep[MAXD];
  bool walk_active = false;
  int walk_edge = -1;
  uint32_t wpar = 0, walk_need = 0, walk_ears_of_label[MAXE];
  u64 walk_labels[32];

  // parity mask P of an ear; optionally marks the darts of tau with `bit`
  u64 tau_walk(const Graph::Ear &E, uint32_t *mark, uint32_t bit) const {
    u64 P = 0;
    int f = edart[E.e1];
    bool on = false;
    for (;;) {                                   // e1: the part after its crossing with e3
      if (on && mark) { mark[f] |= bit; mark[f ^ 1] |= bit; }
      if (org[f ^ 1] < G.nv) break;
      int r = rot[f ^ 1], l = lab[r];
      if (on) P ^= 1ULL << l;
      if (l == E.e3) on = true;
      f = rot[r];
    }
    f = edart[E.e2];
    for (;;) {                                   // e2: all of it
      if (mark) { mark[f] |= bit; mark[f ^ 1] |= bit; }
      if (org[f ^ 1] < G.nv) break;
      int r = rot[f ^ 1];
      P ^= 1ULL << lab[r];
      f = rot[r];
    }
    f = edart[E.e3];
    for (;;) {                                   // e3: the part before its crossing with e1
      if (mark) { mark[f] |= bit; mark[f ^ 1] |= bit; }
      if (org[f ^ 1] < G.nv) break;
      int r = rot[f ^ 1], l = lab[r];
      if (l == E.e1) break;
      P ^= 1ULL << l;
      f = rot[r];
    }
    return P;
  }
  // some placed vertex lies in the domain (edges 0..k-1 are placed)
  bool ear_blocked(const Graph::Ear &E, int k, u64 P) const {
    signed char st[MAXV];
    memset(st, -1, sizeof st);
    st[G.eu[E.e1]] = 0;                          // both outer ends are outside
    st[G.ev[E.e3]] = 0;
    for (bool changed = true; changed;) {
      changed = false;
      for (int f = 0; f < k; f++) {
        if (f == E.e1 || f == E.e2 || f == E.e3) continue;
        int a = G.eu[f], b = G.ev[f];
        if (st[a] >= 0 && st[b] < 0) { st[b] = st[a] ^ (int)(P >> f & 1); changed = true; if (st[b]) return true; }
        else if (st[b] >= 0 && st[a] < 0) { st[a] = st[b] ^ (int)(P >> f & 1); changed = true; if (st[a]) return true; }
      }
    }
    return false;
  }
  // every placed vertex inside the domain (edges 0..k-1 are placed)
  u64 ear_inside(const Graph::Ear &E, int k, u64 P) const {
    signed char st[MAXV];
    memset(st, -1, sizeof st);
    st[G.eu[E.e1]] = 0;
    st[G.ev[E.e3]] = 0;
    u64 in = 0;
    for (bool changed = true; changed;) {
      changed = false;
      for (int f = 0; f < k; f++) {
        if (f == E.e1 || f == E.e2 || f == E.e3) continue;
        int a = G.eu[f], b = G.ev[f];
        if (st[a] >= 0 && st[b] < 0) { st[b] = st[a] ^ (int)(P >> f & 1); changed = true; if (st[b]) in |= 1ULL << b; }
        else if (st[b] >= 0 && st[a] < 0) { st[a] = st[b] ^ (int)(P >> f & 1); changed = true; if (st[a]) in |= 1ULL << a; }
      }
    }
    return in;
  }
  // ---- five-edge paths (docs/COMPOSITE_PATH_WINDING_CRITERION.md) ----
  // For five consecutive cycle edges e..e+4 with the root not among the inner
  // vertices, let Z be the closed chain made of e after its crossing with e+4,
  // the three middle edges, and e+4 before that crossing. The path can be
  // replaced by one edge, leaving a thrackle of the wedge with that cycle four
  // shorter, exactly when all other vertices have the same winding parity
  // about Z (Theorem 2.1 there). So when that smaller wedge has no drawing, some
  // vertex must differ from the path's first vertex.
  // z5_walk: bit f says that edge f crosses Z an odd number of times.
  u64 z5_walk(int first) const {
    int e1 = first, e3 = first + 4;
    u64 P = 0;
    int f = edart[e1];
    bool on = false;
    for (;;) {
      if (org[f ^ 1] < G.nv) break;
      int r = rot[f ^ 1], l = lab[r];
      if (on) P ^= 1ULL << l;
      if (l == e3) on = true;
      f = rot[r];
    }
    for (int m = e1 + 1; m < e3; m++) {
      f = edart[m];
      for (;;) {
        if (org[f ^ 1] < G.nv) break;
        int r = rot[f ^ 1];
        P ^= 1ULL << lab[r];
        f = rot[r];
      }
    }
    f = edart[e3];
    for (;;) {
      if (org[f ^ 1] < G.nv) break;
      int r = rot[f ^ 1], l = lab[r];
      if (l == e1) break;
      P ^= 1ULL << l;
      f = rot[r];
    }
    return P;
  }
  // placed vertices whose parity about Z differs from the path's first vertex
  u64 path5_odd(int first, int k, u64 P) const {
    signed char st[MAXV];
    memset(st, -1, sizeof st);
    st[G.eu[first]] = 0;
    u64 odd = 0;
    for (bool changed = true; changed;) {
      changed = false;
      for (int f = 0; f < k; f++) {
        if (f >= first && f <= first + 4) continue;
        int a = G.eu[f], b = G.ev[f];
        if (st[a] >= 0 && st[b] < 0) { st[b] = st[a] ^ (int)(P >> f & 1); changed = true; if (st[b]) odd |= 1ULL << b; }
        else if (st[b] >= 0 && st[a] < 0) { st[a] = st[b] ^ (int)(P >> f & 1); changed = true; if (st[a]) odd |= 1ULL << a; }
      }
    }
    return odd;
  }
  // paths of the complete drawing that no vertex blocks, as a bit mask over G.paths5
  u64 free_paths5() const {
    u64 m = 0;
    for (size_t i = 0; i < G.paths5.size(); i++)
      if (!path5_odd(G.paths5[i], G.ne, z5_walk(G.paths5[i]))) m |= 1ULL << i;
    return m;
  }
  bool count_p5 = false;
  u64 p5_hist[16];
  int p5 = 0;                 // 1 filter complete drawings, 2 prune through the catalogue, 3 both
  uint32_t uprime5[MAXE + 1];
  u64 p5_cuts = 0, p5_leaf_rejects = 0;
  int unblocked_ears(int k, int *idx) const {
    int n = 0;
    for (size_t i = 0; i < G.ears.size(); i++) {
      const Graph::Ear &E = G.ears[i];
      if (std::max(E.e1, std::max(E.e2, E.e3)) >= k) continue;
      if (!ear_blocked(E, k, tau_walk(E, nullptr, 0))) idx[n++] = (int)i;
    }
    return n;
  }
  // can r future vertices, each somewhere in a current face, hit all n domains?
  bool cover_possible(const int *idx, int n, int r) {
    if (n > 30) return true;
    for (int d = 0; d < nd; d++) { tmark[d] = 0; face[d] = -1; }
    bool middle[MAXV];
    memset(middle, 0, sizeof middle);
    for (int j = 0; j < n; j++) {
      const Graph::Ear &E = G.ears[idx[j]];
      tau_walk(E, tmark, 1u << j);
      middle[E.x2] = middle[E.x3] = true;
    }
    int nf = 0;
    for (int d = 0; d < nd; d++) {
      if (face[d] >= 0) continue;
      int x = d;
      do { face[x] = nf; x = rin[x ^ 1]; } while (x != d);
      frep[nf++] = d;
    }
    // every placed vertex off the curves is outside every unblocked domain
    int ref = -1;
    for (int v = 0; v < G.nv && ref < 0; v++) if (vdart[v] >= 0 && !middle[v]) ref = v;
    if (ref < 0) return true;
    static thread_local std::vector<uint32_t> fm;
    static thread_local std::vector<int> stack;
    fm.assign(nf, 0xffffffffu);
    stack.clear();
    int f0 = face[vdart[ref]];
    fm[f0] = 0;
    stack.push_back(f0);
    while (!stack.empty()) {
      int f = stack.back();
      stack.pop_back();
      int d = frep[f];
      do {
        int g = face[d ^ 1];
        if (fm[g] == 0xffffffffu) { fm[g] = fm[f] ^ tmark[d]; stack.push_back(g); }
        d = rin[d ^ 1];
      } while (d != frep[f]);
    }
    uint32_t full = (n == 32 ? 0xffffffffu : (1u << n) - 1);
    uint32_t L[256];
    int nl = 0;
    for (int f = 0; f < nf; f++) {
      uint32_t m = fm[f];
      if (m == 0 || m == 0xffffffffu) continue;
      if (m == full) return true;
      bool dup = false;
      for (int i = 0; i < nl && !dup; i++) dup = L[i] == m;
      if (!dup) { if (nl >= 256) return true; L[nl++] = m; }
    }
    if (r == 1) return false;
    for (int a = 0; a < nl; a++)
      for (int b = a + 1; b < nl; b++) {
        if ((L[a] | L[b]) == full) return true;
        if (r >= 3)
          for (int c = b + 1; c < nl; c++) if ((L[a] | L[b] | L[c]) == full) return true;
      }
    return false;
  }
  // called when edges 0..k-1 are placed; false means no drawing below is minimal
  // The same list, updated from the state one edge earlier when that is known.
  // A domain that holds a vertex keeps it. A domain that held none gets one only
  // from the vertex made by edge k-1, and that vertex is inside exactly when
  // edge k-1 crosses the boundary curve an odd number of times, because its
  // other end is outside. Domains completed by edge k-1 are tested in full.
  u64 ublk[MAXE + 1];
  bool ublk_ok[MAXE + 1];
  int unblocked_ears_inc(int k, int *idx) {
    u64 m = 0;
    if (k > 0 && ublk_ok[k - 1] && G.ears.size() <= 64) {
      int last = k - 1;
      bool newv = !G.closing[last];
      for (u64 t = ublk[k - 1]; t; t &= t - 1) {
        int i = __builtin_ctzll(t);
        if (newv && (tau_walk(G.ears[i], nullptr, 0) >> last & 1)) continue;
        m |= 1ULL << i;
      }
      for (size_t i = 0; i < G.ears.size(); i++) {
        const Graph::Ear &E = G.ears[i];
        if (std::max(E.e1, std::max(E.e2, E.e3)) != last) continue;
        if (!ear_blocked(E, k, tau_walk(E, nullptr, 0))) m |= 1ULL << i;
      }
      int n = 0;
      for (u64 t = m; t; t &= t - 1) idx[n++] = __builtin_ctzll(t);
      ublk[k] = m;
      ublk_ok[k] = true;
      return n;
    }
    int n = unblocked_ears(k, idx);
    if (G.ears.size() <= 64) {
      for (int j = 0; j < n; j++) m |= 1ULL << idx[j];
      ublk[k] = m;
      ublk_ok[k] = true;
    }
    return n;
  }
  bool woodall_feasible(int k) {
    int idx[64];
    int n = unblocked_ears_inc(k, idx);
    int r = G.nv - G.vplaced[k];
    walk_active = false;
    if (host_on && k >= G.first_cycle && !G.closing[k] && (r == 1 || r == 2)) {
      // where the far end of edge k may lie, given the domains of the first part
      // that still need a vertex: with one vertex left it must be inside all of
      // them; with two, the last vertex must take those the first leaves empty
      u64 open[32];
      int no = 0;
      for (int j = 0; j < n; j++) if (idx[j] < nha) open[no++] = hin[idx[j]];
      u64 ok = 0;
      if (r == 1) {
        ok = hend[k];
        for (int j = 0; j < no; j++) ok &= open[j];
      } else {
        u64 S1 = G.req[k + 1] & hmask;
        for (int g = 0; g < nhf; g++) {
          if (!(hend[k] >> g & 1)) continue;
          u64 want = hend[k + 1];
          for (int j = 0; j < no; j++) if (!(open[j] >> g & 1)) want &= open[j];
          if (hreach[(size_t)g << G.first_cycle | S1] & want) ok |= 1ULL << g;
        }
      }
      hcur[k] = ok;
      if (!ok) { host_state_cuts++; return false; }
    }
    if (n == 0) return true;
    if (r == 0) return false;
    if (n > r && r <= 3 && !cover_possible(idx, n, r)) return false;
    if (r == 1 && n <= 30 && !G.closing[k]) {
      // the last vertex must fall inside every unblocked domain: the edge that
      // creates it crosses each of their curves an odd number of times
      if (!(n > r)) {                            // tmark was not built above
        for (int d = 0; d < nd; d++) tmark[d] = 0;
        for (int j = 0; j < n; j++) tau_walk(G.ears[idx[j]], tmark, 1u << j);
      }
      memcpy(walk_tau, tmark, nd * sizeof(uint32_t));
      memset(walk_ears_of_label, 0, sizeof walk_ears_of_label);
      for (int j = 0; j < n; j++) {
        const Graph::Ear &E = G.ears[idx[j]];
        walk_labels[j] = 1ULL << E.e1 | 1ULL << E.e2 | 1ULL << E.e3;
        walk_ears_of_label[E.e1] |= 1u << j;
        walk_ears_of_label[E.e2] |= 1u << j;
        walk_ears_of_label[E.e3] |= 1u << j;
      }
      walk_need = (1u << n) - 1;
      walk_edge = k;
      walk_active = true;
    }
    return true;
  }
  // Edge k has just crossed the first edge of the ear it completes, and no vertex
  // will be placed after k. The end of k lies outside its own ear, so the ear must
  // already hold a vertex.
  bool new_ear_dead(int k, int c) const {
    int i = G.ear_closed_by[k];
    if (i < 0 || G.nv != G.vplaced[k + 1]) return false;
    const Graph::Ear &E = G.ears[i];
    if (lab[c] != E.e1) return false;
    return !ear_blocked(E, k, tau_walk(E, nullptr, 0));
  }
  int empty_ears_complete() const {
    int n = 0;
    for (const Graph::Ear &E : G.ears)
      if (!ear_blocked(E, G.ne, tau_walk(E, nullptr, 0))) n++;
    return n;
  }

  // ---- empty triangles and Reidemeister-III descent ----
  // A face bounded by three segments whose corners are all crossings is an empty
  // triangle of three pairwise crossing edges a < b < c. Flipping it gives another
  // thrackle drawing and swaps, on each of the three edges, the order of its two
  // crossings with the other two. s = 1 when b comes before c along a.
  bool count_tri = false;
  u64 tri_hist[64], bad_hist[64];
  // lists every empty triangle as (a, b, c, s); returns how many have s = 1
  int triangles(std::vector<int> *out) const {
    int bad = 0;
    for (int d1 = 0; d1 < nd; d1++) {
      if (org[d1] < G.nv) continue;
      int d2 = rin[d1 ^ 1], d3 = rin[d2 ^ 1];
      if (rin[d3 ^ 1] != d1 || d2 < d1 || d3 < d1) continue;      // not a triangle, or seen from d1 already
      if (org[d2] < G.nv || org[d3] < G.nv) continue;
      int ds[3] = {d1, d2, d3};
      int ia = 0;
      for (int i = 1; i < 3; i++) if (lab[ds[i]] < lab[ds[ia]]) ia = i;
      int da = ds[ia], prev = ds[(ia + 2) % 3], next = ds[(ia + 1) % 3];
      int a = lab[da], x = lab[prev], y = lab[next];
      if (a == x || a == y || x == y) continue;
      int b = std::min(x, y), c = std::max(x, y);
      int first = fw[da] ? x : y;                // crossing met first along a
      int s = first == b;
      bad += s;
      if (out) { out->push_back(a); out->push_back(b); out->push_back(c); out->push_back(s); }
    }
    return bad;
  }

  // ---- Reidemeister-III descent as a pruning rule (riii = 2) ----
  // Target: a complete drawing with no bad empty triangle (s = 1). A bad triangle
  // present in a partial drawing must be entered by a later edge or receive a
  // later vertex. A later edge that enters a face by one side and leaves by a
  // neighbouring side cuts off their corner as a new triangle; whether that
  // triangle is bad depends only on the corner (see corner_bad). Edge labels grow
  // with insertion order, so the new edge is always the largest label.
  int riii = 0;               // 1 filter complete drawings, 2 prune during the search
  u64 riii_cuts = 0, riii_state_cuts = 0, riii_leaf_rejects = 0;
  int cbad = 0;               // closing edge: bad triangles not yet entered
  int ebad = 0;               // bad triangles left behind by the edge being drawn
  // 0 not an empty all-crossing triangle, 1 good, 2 bad; the face is to the left of d
  int tri_state(int d1) const {
    if (org[d1] < G.nv) return 0;
    int d2 = rin[d1 ^ 1], d3 = rin[d2 ^ 1];
    if (rin[d3 ^ 1] != d1 || org[d2] < G.nv || org[d3] < G.nv) return 0;
    int ds[3] = {d1, d2, d3}, ia = 0;
    for (int i = 1; i < 3; i++) if (lab[ds[i]] < lab[ds[ia]]) ia = i;
    int da = ds[ia], x = lab[ds[(ia + 2) % 3]], y = lab[ds[(ia + 1) % 3]], a = lab[da];
    if (a == x || a == y || x == y) return 0;
    int first = fw[da] ? x : y;
    return first == std::min(x, y) ? 2 : 1;
  }
  // Every bad triangle needs a corner the closing edge can cut without making a
  // new bad triangle: both sides among the edges R it crosses, and the smaller
  // label running INTO the corner. Returns false if some bad triangle has none.
  bool bad_triangles_fixable(u64 R, int &count) const {
    count = 0;
    for (int d1 = 0; d1 < nd; d1++) {
      if (org[d1] < G.nv) continue;
      int d2 = rin[d1 ^ 1], d3 = rin[d2 ^ 1];
      if (rin[d3 ^ 1] != d1 || d2 < d1 || d3 < d1) continue;
      if (tri_state(d1) != 2) continue;
      count++;
      int ds[3] = {d1, d2, d3};
      bool ok = false;
      for (int j = 0; j < 3 && !ok; j++) {
        int in = ds[(j + 2) % 3], out = ds[j];        // corner at org[out]
        int x = lab[in], y = lab[out];
        if (!(R >> x & 1) || !(R >> y & 1)) continue;
        bool bad = y < x ? fw[out] : !fw[in];         // smaller label leaves the corner forwards
        ok = !bad;
      }
      if (!ok) return false;
    }
    return true;
  }
  // called when edges 0..k-1 are placed
  // Bad triangles before the edge that makes the last vertex (edge k, then the
  // closing edge). nM: those that neither edge can cut at a good corner, so the
  // last vertex has to go inside; nW: those only edge k can cut.
  u64 mf_hist[4][4];
  bool count_mf = false;
  void riii_classify(int k, int &nM, int &nW) const {
    u64 R1 = G.req[k + 1], R2 = G.req[k];
    nM = nW = 0;
    for (int d1 = 0; d1 < nd; d1++) {
      if (org[d1] < G.nv) continue;
      int d2 = rin[d1 ^ 1], d3 = rin[d2 ^ 1];
      if (rin[d3 ^ 1] != d1 || d2 < d1 || d3 < d1) continue;
      if (tri_state(d1) != 2) continue;
      int ds[3] = {d1, d2, d3};
      bool a = false, b = false;
      for (int j = 0; j < 3; j++) {
        int in = ds[(j + 2) % 3], out = ds[j];
        int x = lab[in], y = lab[out];
        bool bad = y < x ? fw[out] : !fw[in];
        if (bad) continue;
        if ((R1 >> x & 1) && (R1 >> y & 1)) a = true;
        if ((R2 >> x & 1) && (R2 >> y & 1)) b = true;
      }
      if (!a && !b) nM++;
      else if (!a) nW++;
    }
  }
  // ---- bad triangles that the edge making the last vertex has to deal with ----
  // Edge k makes the last vertex and edge k+1 closes. A bad triangle that the
  // closing edge cannot cut at a good corner must be cut at a good corner by
  // edge k, or hold the last vertex (one triangle at most). Edge k may not leave
  // a bad triangle of its own, so once inside such a triangle it leaves by a
  // good corner or stops. The list below is followed along the walk of edge k.
  bool mustfix = false;
  int mf_edge = -1, mf_n = 0, mf_nd0 = 0, mf_nbad = 0;   // mf_nbad: all bad triangles seen by the last build
  signed char mf_of[MAXD];
  int mf_marked[48], mf_nmarked = 0;
  u64 mf_pairs[16][3], mf_sides[16];
  uint32_t mf_entered = 0;
  u64 mustfix_cuts = 0, mustfix_state_cuts = 0;
  bool mustfix_build(int k) {
    u64 R1 = G.req[k + 1], R2 = G.req[k];
    for (int i = 0; i < mf_nmarked; i++) mf_of[mf_marked[i]] = -1;
    mf_nmarked = 0;
    mf_n = 0;
    mf_nbad = 0;
    mf_edge = k;
    mf_nd0 = nd;
    mf_entered = 0;
    int vertex_only = 0, vertex_face = -1;
    for (int d1 = 0; d1 < nd; d1++) {
      if (org[d1] < G.nv) continue;
      int d2 = rin[d1 ^ 1], d3 = rin[d2 ^ 1];
      if (rin[d3 ^ 1] != d1 || d2 < d1 || d3 < d1) continue;
      if (tri_state(d1) != 2) continue;
      mf_nbad++;
      int ds[3] = {d1, d2, d3};
      bool closing_can = false;
      u64 pairs[3] = {0, 0, 0}, sides = 0;
      for (int j = 0; j < 3; j++) {
        int in = ds[(j + 2) % 3], out = ds[j];
        int x = lab[in], y = lab[out];
        if (R2 >> y & 1) sides |= 1ULL << y;
        bool bad = y < x ? fw[out] : !fw[in];
        if (bad) continue;
        if ((R1 >> x & 1) && (R1 >> y & 1)) closing_can = true;
        if ((R2 >> x & 1) && (R2 >> y & 1)) pairs[j] = 1ULL << x | 1ULL << y;
      }
      if (closing_can) continue;
      if (!(pairs[0] | pairs[1] | pairs[2])) {
        if (!sides) { mustfix_state_cuts++; return false; }      // nothing can repair it
        if (++vertex_only > 1) { mustfix_state_cuts++; return false; }
        vertex_face = d1;
      }
      if (mf_n == 16) continue;                                   // more than the list holds: follow the first 16
      for (int j = 0; j < 3; j++) { mf_pairs[mf_n][j] = pairs[j]; mf_of[ds[j]] = (signed char)mf_n; mf_marked[mf_nmarked++] = ds[j]; }
      mf_sides[mf_n] = sides;
      mf_n++;
    }
    if (vertex_face >= 0 && host_on && k >= G.first_cycle) {
      // the last vertex goes into that triangle, which lies in one host face
      hcur[k] &= 1ULL << hface[vertex_face];
      if (!hcur[k]) { mustfix_state_cuts++; return false; }
    }
    return true;
  }
  // after a step of edge k that leaves the labels in `mask` still to cross
  bool mustfix_ok(u64 mask) const {
    int need_vertex = 0;
    for (int i = 0; i < mf_n; i++) {
      if (mf_entered >> i & 1) continue;
      bool cut = false;
      for (int j = 0; j < 3; j++) if (mf_pairs[i][j] && (mf_pairs[i][j] & mask) == mf_pairs[i][j]) cut = true;
      if (cut) continue;
      if (!(mf_sides[i] & mask)) return false;
      if (++need_vertex > 1) return false;
    }
    return true;
  }
  bool riii_feasible(int k) {
    if (k < G.ne - 3) return true;
    int nb = 0;
    if (k == G.ne - 2 && !G.closing[k] && G.closing[k + 1]) {
      if (count_mf) {
        int nM, nW;
        riii_classify(k, nM, nW);
        mf_hist[std::min(nM, 3)][std::min(nW, 3)]++;
      }
      if (mustfix) {
        if (!mustfix_build(k)) return false;
        return mf_nbad <= G.tri_cap[k];              // the build has counted them: no second scan
      }
    }
    if (k == G.ne - 1) {
      if (G.closing[k]) { if (!bad_triangles_fixable(G.req[k], nb)) return false; }
      else nb = triangles(nullptr);
      cbad = nb;
    } else nb = triangles(nullptr);
    return nb <= G.tri_cap[k];
  }

  // ---- rooted reflection of the first cycle ----
  // Reading the first cycle backwards (edge i becomes edge len-1-i) is a symmetry
  // of the wedge, and so is the mirror image. The first cycle's drawing is kept
  // only if its mirror-invariant key is not larger than that of its reflection.
  int reflect = 0;            // 1 key from crossing orders, 2 key from crossing signs only
  u64 reflect_kept = 0, reflect_dropped = 0;
  void cycle_keys(int len, std::vector<int> key[2]) const {
    std::vector<std::vector<int>> seq(len);
    for (int e = 0; e < len; e++) {
      int f = edart[e];
      while (org[f ^ 1] >= G.nv) {
        int r = rot[f ^ 1];
        seq[e].push_back(lab[r] * 2 + (fw[r] ? 1 : 0));
        f = rot[r];
      }
    }
    for (int side = 0; side < 2; side++) {          // 0 as drawn, 1 reflected
      std::vector<int> v[2];                        // plain and mirrored signs
      for (int e2 = 0; e2 < len; e2++) {
        const std::vector<int> &src = seq[side ? len - 1 - e2 : e2];
        for (size_t i = 0; i < src.size(); i++) {
          int t = src[side ? src.size() - 1 - i : i];
          int l = side ? len - 1 - t / 2 : t / 2, sgn = t & 1;
          v[0].push_back(l * 2 + sgn);
          v[1].push_back(l * 2 + (1 - sgn));
        }
        v[0].push_back(-1);
        v[1].push_back(-1);
      }
      key[side] = std::min(v[0], v[1]);
    }
  }
  bool reflection_canonical(int len) {
    std::vector<int> key[2];
    cycle_keys(len, key);
    bool keep = key[0] <= key[1];
    (keep ? reflect_kept : reflect_dropped)++;
    return keep;
  }

  // ---- orbit rules that read crossing signs only ----
  // A Reidemeister-III move keeps the sign of every crossing, so a rule that
  // reads only signs holds or fails on a whole flip class at once and can be
  // combined with the descent above. sign(i, j) for i < j says from which side
  // edge j crosses edge i.
  //   mirror image             every sign changes
  //   reflection of a cycle    sign(i, j) becomes -sign(len-1-j, len-1-i) on that
  //                            cycle; signs between its edges and other edges
  //                            change and move; all other signs stay
  // First cycle (reflect = 2): compare the sign vector, taken up to an overall
  // change of sign, with that of the reflected drawing.
  // sign vector of the cycle on edges 0..len-1 and of its reflection, each up to
  // an overall change of sign (so both are unchanged by the mirror image)
  void cycle_sign_keys(int len, std::vector<signed char> &v, std::vector<signed char> &w) const {
    signed char S[MAXE][MAXE];
    memset(S, 0, sizeof S);
    for (int e = 0; e < len; e++) {
      int f = edart[e];
      while (org[f ^ 1] >= G.nv) {
        int r = rot[f ^ 1];
        if (lab[r] < len) S[e][(int)lab[r]] = fw[r] ? 1 : -1;
        f = rot[r];
      }
    }
    v.clear();
    w.clear();
    for (int i = 0; i < len; i++)
      for (int j = i + 1; j < len; j++)
        if (S[i][j]) { v.push_back(S[i][j]); w.push_back(S[len - 1 - j][len - 1 - i]); }
    if (!v.empty() && v[0] < 0) for (auto &t : v) t = -t;
    if (!w.empty() && w[0] < 0) for (auto &t : w) t = -t;
  }
  bool sign_reflection_canonical(int len) {
    std::vector<signed char> v, w;
    cycle_sign_keys(len, v, w);
    bool keep = v <= w;
    (keep ? reflect_kept : reflect_dropped)++;
    return keep;
  }
  // ---- exchange of two equal cycles ----
  // The class of a cycle drawing is the smaller of the two keys above; it is the
  // same for the drawing, its mirror image and its reflection, and no
  // Reidemeister-III move changes it. Exchanging the two cycles of C_p v C_p
  // exchanges their classes, so the second cycle may be required to have a class
  // that is not earlier than the first cycle's.
  typedef std::vector<signed char> ClassKey;
  std::set<ClassKey> *bclass_collect = nullptr;          // record mode, first pass: gather the classes
  const std::map<ClassKey, int> *bclass_rank = nullptr;  // rank of every class
  int brank_min = 0;                                     // record mode: skip drawings of earlier classes
  std::vector<LiveMap> *blive_by_rank = nullptr;         // check mode: one prefix set per rank
  int first_rank = -1;
  // The number of a cycle's domains that hold none of its own vertices is also
  // unchanged by flips, mirror image and reflections, and the exchange swaps the
  // two numbers. With bkey_free it is put in front of the class key, so the first
  // cycle is the one with fewer such domains: the demands they make are tested
  // much earlier on the second cycle than on the first.
  bool bkey_free = false;
  u64 brecorded = 0;                                     // record mode: drawings that passed the rank test
  // Second cycle: its reflection changes the sign of the crossing of the two
  // edges brefl_l < brefl_k that it exchanges, and nothing in the first cycle,
  // so that one sign can be fixed. The check sits in walk().
  int brefl_k = -1, brefl_l = -1;
  u64 brefl_cuts = 0;

  // ---- cycle catalogue as a prefix set ----
  // The second cycle of a wedge, taken alone, is a closed thrackle drawing of
  // C_q. Record mode runs on the bare cycle and stores a hash of every prefix of
  // every complete drawing's sequence of crossings; check mode follows the same
  // sequence inside a larger graph and stops as soon as the cycle's own part can
  // no longer be completed. A hash collision can only keep a dead branch alive.
  int btrie_mode = 0;         // 1 record, 2 check
  int bfirst = 0, blen = 0;   // the cycle's edges are bfirst .. bfirst + blen - 1
  static constexpr u64 binit = 0x243f6a8885a308d3ULL;
  u64 bhash = binit, btrie_cuts = 0;
  std::vector<u64> bstack;
  LiveMap *blive = nullptr;   // prefix -> the sets U of domains that some completion leaves room for
  // ---- catalogue-exact ear rule (the repository's rooted Woodall-ear blocker) ----
  // Each drawing of the cycle has a mask: the domains that hold none of its own
  // vertices. In a minimal counterexample such a domain must hold a vertex of
  // the rest of the graph, and whether it does is final once its three edges
  // are drawn. A state is dead when every catalogue completion of the cycle's
  // part leaves empty some drawn domain that holds no outside vertex.
  bool earmask = false;
  std::map<u64, std::array<u64, MW>> *bdown = nullptr;   // record mode: mask -> the sets U that avoid it
  u64 bvmask = 0;                          // vertices of the cycle
  uint32_t uprime[MAXE + 1];
  u64 earmask_cuts = 0;
  u64 retained[MAXE + 1];
  u64 nodes_by_edge[MAXE + 1];
  static u64 bmix(u64 h, u64 token) {
    u64 z = h ^ (token + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
  }
  bool in_cycle(int e) const { return e >= bfirst && e < bfirst + blen; }
  // edge k of the cycle crosses segment g of another cycle edge: which edge, how
  // many of the cycle's own crossings lie before the segment on it, and the side
  u64 btoken(int k, int g) const {
    int l = lab[g], gf = fw[g] ? g : (g ^ 1), f = edart[l], rank = 0;
    while (f != gf) {
      int r = rot[f ^ 1];
      if (in_cycle(lab[r])) rank++;
      f = rot[r];
    }
    return (u64)(k - bfirst) << 24 | (u64)(l - bfirst) << 16 | (u64)rank << 1 | (u64)fw[g];
  }

  // ---- chord test for the closing edge k (a sound necessary condition) ----
  // Let X be the placed edges sharing an endpoint with the closing edge f. f may
  // not cross X, so it lies in the region Omega of the complement of X around its
  // start vertex; Omega is a disk because the union of X is connected. Every
  // other edge meets Omega in arcs. f runs from the start to a corner of the
  // target on the boundary of Omega, so it crosses an arc with both ends on the
  // boundary an odd number of times exactly when the arc separates the two.
  // Crossing a required edge exactly once therefore needs one separating arc, or
  // none and an arc that ends at a vertex inside Omega.
  int cpos[MAXD];
  u64 chord_calls = 0, chord_rejects = 0, chord_odd = 0;
  bool chords_allow(int k) {
    chord_calls++;
    int z = G.eu[k], t = G.ev[k];
    u64 X = 0, R = G.req[k];
    for (int e = 0; e < k; e++) if (!(R >> e & 1)) X |= 1ULL << e;
    int c0 = vdart[z];
    if (rot[c0] != c0) return true;                 // only for a start vertex of degree one
    int ev[MAXD], nev = 0, cp[16], ncp = 0;
    // boundary of Omega, kept on the left: at each vertex turn clockwise from
    // the way back; edges outside X met on the way start an arc into Omega
    int d = c0, guard = 0;
    bool ok = true;
    do {
      int w = org[d ^ 1], nxt = rin[d ^ 1];
      while (!(X >> lab[nxt] & 1)) { ev[nev++] = nxt; cpos[nxt] = nev; nxt = rin[nxt]; }
      if (w == t && ncp < 16) cp[ncp++] = nev;        // a corner of the target, after nev arcs
      d = nxt;
      if (++guard > 2 * nd) { ok = false; break; }
    } while (d != c0);
    // follow every arc to its other end
    int ci[256], cj[256], cl[256], nch = 0;
    u64 free_end = 0, seen = 0;
    static thread_local std::vector<char> used;
    used.assign(nev + 1, 0);
    for (int a = 1; ok && a <= nev; a++) {
      if (used[a]) continue;
      int cur = ev[a - 1], b = -1, e = lab[cur];
      seen |= 1ULL << e;
      for (int hop = 0; hop <= nd; hop++) {
        int w = org[cur ^ 1];
        if (w >= G.nv) {
          int side = rot[cur ^ 1];                    // an arm of the crossing edge
          if (X >> lab[side] & 1) { b = cpos[cur ^ 1]; break; }
          cur = rot[side];                            // straight through the crossing
        } else { b = cpos[cur ^ 1]; break; }          // the edge ends at an original vertex
      }
      if (b < 0) { ok = false; break; }
      if (b == 0) {
        if (org[cur ^ 1] >= G.nv) { ok = false; break; }   // must not happen at a crossing with X
        free_end |= 1ULL << e;
      } else {
        used[b] = 1;
        if (nch >= 256) { ok = false; break; }
        ci[nch] = std::min(a, b); cj[nch] = std::max(a, b); cl[nch] = e; nch++;
      }
    }
    for (int a = 0; a < nev; a++) cpos[ev[a]] = 0;
    if (!ok) { chord_odd++; return true; }           // inconclusive: never prune
    // a required edge with no arc in Omega lies wholly outside it
    bool any = false;
    if ((seen & R) == R)
      for (int c = 0; c < ncp && !any; c++) {
        int sep[MAXE];
        memset(sep, 0, sizeof sep);
        for (int i = 0; i < nch; i++) if (ci[i] <= cp[c] && cp[c] < cj[i]) sep[cl[i]]++;
        bool good = true;
        for (u64 m = R; m && good; m &= m - 1) {
          int e = __builtin_ctzll(m);
          if (!(sep[e] == 1 || (sep[e] == 0 && (free_end >> e & 1)))) good = false;
        }
        any = good;
      }
    if (!any) chord_rejects++;
    return any;
  }

  // ---- closing defect of edge k on the current partial drawing ----
  // Largest number of required edges a route can cross (each at most once,
  // nothing else) before ending in a corner of the target. Also counts exact
  // closures. Branch and bound on the labels still reachable.
  void defect_walk(int k, int c, u64 mask, int crossed, int total) {
    if (defect_budget && ++defect_nodes > defect_budget) return;
    int target = G.ev[k];
    bool at_target = false;
    int d = c, cand[256], n = 0;
    do {
      if (org[d] == target) at_target = true;
      if (mask >> lab[d] & 1) { if (n >= 256) overflow(); cand[n++] = d; }
      d = rin[d ^ 1];
    } while (d != c);
    if (at_target) {
      if (crossed > best_cross) best_cross = crossed;
      if (crossed == total) closures++;
      if (want_skip && crossed == total - 1) {
        int skipped = __builtin_ctzll(mask);
        int e = c;
        do {
          if (org[e] == target) {
            // corner between e and rot[e]; alternating iff both bound the first cycle
            bool alt = lab[e] < G.first_cycle && lab[rot[e]] < G.first_cycle;
            skip_class |= 1 << ((skipped < G.first_cycle ? 0 : 2) + (alt ? 1 : 0));
          }
          e = rin[e ^ 1];
        } while (e != c);
      }
    }
    if (n == 0) return;
    int floor = want_skip ? std::min(best_cross, total - 2) : best_cross;
    if (crossed + __builtin_popcountll(mask) <= floor && floor < total) return;
    if (floor < total) {
      reachable(c, mask, target);
      if (!reach_hit || crossed + __builtin_popcountll(reach_labels) <= floor) return;
    } else if (!reachable(c, mask, target)) return;   // only exact closures still matter
    if (randomized)
      for (int i = n - 1; i > 0; i--) std::swap(cand[i], cand[rng() % (i + 1)]);
    for (int i = 0; i < n; i++) {
      int g = cand[i];
      u64 bit = 1ULL << lab[g];
      Split s = split(g);
      link(c, nd - 2, k);
      defect_walk(k, g ^ 1, mask & ~bit, crossed + 1, total);
      unlink();
      unsplit(s);
    }
  }
  // skipped-edge count of the best closing route, or -1 if no route reaches the target
  int closing_defect(int k, u64 budget) {
    skip_class = 0;
    best_cross = -1; defect_nodes = 0; defect_budget = budget; closures = 0;
    int total = __builtin_popcountll(G.req[k]);
    int a = G.eu[k], corners[16], nc = 0, d = vdart[a];
    do { corners[nc++] = d; d = rot[d]; } while (d != vdart[a]);
    for (int i = 0; i < nc; i++) defect_walk(k, corners[i], G.req[k], 0, total);
    return best_cross < 0 ? -1 : total - best_cross;
  }

  // ---- packed export for the GPU tail kernel ----
  // word = F | B << 10 | label << 20 | (origin == target) << 25, with F the
  // face successor rin[d ^ 1] and B its inverse.
  void pack(uint32_t *out, int anchor, int target) const {
    out[0] = (uint32_t)nd;
    out[1] = (uint32_t)anchor;
    uint32_t *w = out + 2;
    for (int d = 0; d < nd; d++) {
      int f = rin[d ^ 1];
      w[d] = (uint32_t)f | (uint32_t)lab[d] << 20 | (uint32_t)(org[d] == target) << 25;
    }
    for (int d = 0; d < nd; d++) {
      int f = rin[d ^ 1];
      w[f] |= (uint32_t)d << 10;
    }
  }
};
