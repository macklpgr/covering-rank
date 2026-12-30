# Source of the starting cover

These 87 Lean modules are the import closure of [ConvexCovers.Starting](ConvexCovers/Starting.lean) within [dilates-convex-covers](https://github.com/macklpgr/dilates-convex-covers), pinned at revision `c1c80212d0bcf99eabde9e68f27b6a48a77563b3`. The pin identifies the proof snapshot. All files required from that snapshot are included here, so no checkout of it is required. The source files are byte-for-byte copies of the paths under `lean/` at that revision.

Mack Grenfell, 2026. See [LICENSE](LICENSE). [WeakPFR.lean](ConvexCovers/WeakPFR.lean) records the adaptation from the [PFR contributors](https://github.com/teorth/pfr/tree/7d6404b79b11b1a89dd1b6f997a10b14c208c4ed). Their [Apache 2.0 licence](PFR-LICENSE) is included. The parent Lake manifest pins Mathlib and PFR.

From this directory, `shasum -a 256 -c sources.sha256` verifies the copies and licences.
