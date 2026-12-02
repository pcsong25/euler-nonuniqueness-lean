# Blueprint browser runtime license audit

Audit date: 2026-12-02. This audit concerns redistributed blueprint browser
assets. It does not certify Lean proofs or an independent binary rebuild.

## Finding and distribution requirement

The Graphviz browser assets are identified exactly as **`@hpcc-js/wasm` 0.3.13**.
The npm package's Apache-2.0 metadata covers the bindings; it does not replace
the licenses of Graphviz, Expat or compiler runtime code embedded in the
WebAssembly modules. Graphviz **2.44.0** has an **EPL-1.0** source LICENSE, and
its VPSC headers specify **CPL-1.0** for the Graphviz distribution. Calling all
these binaries Apache-2.0, or applying the current Graphviz website's newer
license to this older release, would be inaccurate.

The accompanying [`blueprint/third_party`](../blueprint/third_party/README.md)
contains the complete relevant license texts, copyright notices, a manifest,
the unchanged Graphviz source archive and the HPCC binding/build source archive.
Every distributed web artifact must contain that complete tree and a visible
notice/source link. This applies to a private artifact as well as a future
public website. The source archive is served from this distribution rather
than relying solely on an upstream source link.

No unidentified redistribution-license blocker was found for these matched
Graphviz/Expat assets. Their distribution is conditional on retaining those
licenses, notices and source availability. The remaining static browser assets
and icon attribution are documented below and in the manifest.

## Exact package identification

The generated assets were compared directly with decompressed official npm
tarball members. No filename, comment or analogous blueprint was used as the
version authority.

| Generated asset | Bytes | Official `@hpcc-js/wasm` 0.3.13 member | SHA-256 |
|---|---:|---|---|
| `js/hpcc.min.js` | 117436 | `package/dist/index.min.js` | `5b89eaba7e26acaf24e50279dde60ef33a1833e037ea18dd3b465ba49456c369` |
| `js/graphvizlib.wasm` | 1099314 | `package/dist/graphvizlib.wasm` | `d0b94b72100d77383de7e2f2afc344c3f613d1cd453e9cbf264759d7d2c62d86` |
| `js/expatlib.wasm` | 100896 | `package/dist/expatlib.wasm` | `3a97493daaa71c38c02f7b67b2d79a93845b0f8824403ae0c15dadb27cef1893` |

All three comparisons were exact. The
[official npm tarball](https://registry.npmjs.org/@hpcc-js/wasm/-/wasm-0.3.13.tgz)
has SHA-256
`86599d37638066c6409ee5806f7b2438e6348c0c27aca4df16f1180201337c80`.
The downloaded bytes also match the registry's SHA-1 and SHA-512 integrity
fields. The package LICENSE is Apache-2.0 (SHA-256
`c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`);
there is no separate npm NOTICE file. No package signature verification is
claimed.

The registry's published `gitHead` is
[`421e9a16f6f375ad88aadb18a10a8b2a9862e17c`](https://github.com/hpcc-systems/hpcc-js-wasm/tree/421e9a16f6f375ad88aadb18a10a8b2a9862e17c).
Its source recipes pin Graphviz `stable_release_2.44.0`, Expat `R_2_2_9` and
Emscripten `1.39.8-upstream`. The Graphviz WebAssembly bytes contain the version
string `2.44.0`. These facts identify the published package and its documented
build inputs; they do not establish a reproducible rebuild of those binaries.

## Native component licenses and source availability

| Component | Public source pin | Retained terms/evidence |
|---|---|---|
| Graphviz 2.44.0 | `6b0de802c895f86c75360cc67898a07b24f5b5ae` | The exact source `LICENSE` is EPL-1.0; the complete archive is distributed locally. |
| VPSC / PairingHeap | Same Graphviz source | Source headers choose CPL for this Graphviz version; full CPL-1.0 and original notices are retained. The alternate LGPL Adaptagrams release is not the selected distribution. |
| rbtree | Same Graphviz source | Exact permissive `lib/rbtree/LICENSE`, including the non-endorsement condition. |
| Randomkit | Same Graphviz source | Complete leading source notice: Jean-Sebastien Roy's MIT-style terms and Matsumoto/Nishimura's BSD terms. |
| Expat 2.2.9 | `a7bc26b69768f7fb24f0c7976fae24b157b85b13` | Exact MIT `expat/COPYING`; pinned public source URL and archive hash in manifest. |
| Emscripten 1.39.8 and runtime libraries | `3903f7babd29a5aa2f7fd60df0f8f2f2a950cab8` | Emscripten MIT/NCSA, musl COPYRIGHT, libc++/libc++abi licenses and credits, compiler-rt license with LLVM exception. |

The HPCC CMake source explicitly links Expat into Graphviz's `gvc` library and
links `vpsc`, `rbtree` and the native layout libraries into its Graphviz binding.
Its configuration overrides disable GTS, libz and dynamic plugin loading. The
retained runtime library notices are conservative: this audit does not identify
every linked function or claim every library function is present.

The Graphviz archive is the official immutable-commit archive, 34,708,772 bytes,
SHA-256 `e9263387b4d589bf6081cbcf187d5e22aa4c0de2cd24eef4701dab4ea80f8eab`.
The HPCC source archive is 89,646 bytes, SHA-256
`43872c7f52ef2f4985f1400b985cbbaf02e7773f258b9bdf7e89defbd483e105`.
The latter supplies the custom CMake files, bindings, configuration overrides and
download/build scripts. Original source notices remain inside both archives.
No runtime binary or upstream source was modified by this audit.

[EPL-1.0 section 3](https://www.eclipse.org/legal/epl/epl-v10.html) and
[CPL-1.0 section 3](https://www.eclipse.org/legal/cpl/cpl-v10.html) require source
availability information for object distribution and preservation of source
notices. The accompanying notice supplies the source, explains how to obtain it,
and retains warranty/liability disclaimers on behalf of upstream contributors.
It does not purport to relicense those components under this project's root
license.

## Remaining static assets

The manifest covers **all 16 static files** in generated `js/`, `styles/` and
`symbol-defs.svg`. The official PyPI wheels were downloaded and the actual
archive members compared with the generated files. The individual upstream npm
copies were also compared where available.

| Material | Identification | Retained license |
|---|---|---|
| D3 | 5.15.0; exact official npm `dist/d3.min.js` and supplier wheel match | BSD-3-Clause, Mike Bostock |
| jQuery | 1.11.1; exact official npm `dist/jquery.min.js` and supplier wheel match | MIT, jQuery Foundation and contributors |
| svgxuse | 1.1.20; exact official npm `svgxuse.js` and supplier wheel match | MIT, IcoMoon |
| d3-graphviz | Exact plastexdepgraph 0.0.5 wheel bundle; all 36 supplier source-map contents match official 3.0.4 source | BSD-3-Clause, Magnus Jacobsson |
| plasTeX theme CSS, `plastex.js`, sprite | Exact official plasTeX 3.1 wheel members | MIT theme, with separate IcoMoon attribution below |
| Theorem CSS | Generated by exact official plasTeX 3.1 `amsthm.py` module | MIT |
| `blueprint.css` | Exact installed LeanBlueprint source at pinned `56e066d...` | Apache-2.0 plus NOTICE |
| `dep_graph.css` | Exact plastexdepgraph 0.0.5 wheel member | Apache-2.0 plus NOTICE |
| `extra_styles.css` | Exact project-authored source | Project Apache-2.0 |

The official plasTeX wheel has SHA-256
`b2494c43923fb58d30de0f2576e7b5d2c2f92e15538a4f5e5e1f36972a0b4871`.
The official plastexdepgraph wheel has SHA-256
`19dd428444c06d68c52e251a512c1a81ce3f1b6825cb9b4200869c1286bdb13d`.
Full archive URLs, member paths, hashes and license fingerprints are in the
manifest and license provenance inventory.

The **d3-graphviz version is qualified**. The supplier's bundle has SHA-256
`e268e178923f808d8af3d3bb1c523a1ba6361e5bae5f80998382ee8bca2f755f`;
its source map has SHA-256
`1c5a7c103e7fb1a7f83031b9fb493c8f1ca22d5ed670f636c8d448d32c75af2f`.
All 36 source contents are unchanged among npm 3.0.4-alpha.1, 3.0.4 and 3.0.5.
The supplied build differs from their npm distribution bundles, so a unique
version among those releases is not asserted. Their BSD license and copyright
notice are identical. This ambiguity does not change the applicable notice.

### SVG icon attribution and qualification

Seventeen of the sprite's eighteen symbols geometrically match the
[pinned IcoMoon-Free collection](https://github.com/Keyamoon/IcoMoon-Free/tree/d006795ede82361e1bac1ee76f215cf1dc51e4ca).
The comparison expanded smooth cubic commands, made relative coordinates
absolute, scaled the source coordinates from 1024 to 32, and allowed
accumulated rounding below 0.002 in a 32-unit viewbox. An independent normalizer
reproduced the four matches first obscured by cubic-command shorthand. This
identifies the glyphs; it is not a byte-identity claim for the original paths.

The upstream license offers CC BY 4.0 or GPL. This distribution selects
**CC BY 4.0**, retains its full legal text and original license-choice notice,
attributes **IcoMoon-Free to Keyamoon / IcoMoon**, links the original source and
license, and states the upstream selection/rescaling/sprite changes. No
endorsement is implied. The sprite itself remains an exact plasTeX wheel copy.

The remaining `mindmap` symbol was added with the official plasTeX HTML5 theme
in [commit `8556e009ac50009aff48abc70e1fa0f246157e72`](https://github.com/plastex/plastex/commit/8556e009ac50009aff48abc70e1fa0f246157e72),
contributed by Patrick Massot on 2016-12-29. The whole sprite and root MIT license
at that commit are byte-identical to the supplied files. The theme selection
metadata marks it as an imported set without a separate artist/license notice;
the bounded source listing has no original standalone SVG or license metadata.
It is retained with the license supplied for the plasTeX theme. Its original
artist was not independently established. This audit does not attribute its
design to Patrick Massot or claim it belongs to IcoMoon-Free.

## Runtime provenance qualification

The binaries contain virtual filesystem and upstream build path strings. They
are preserved byte-for-byte, with their exact public package fingerprints. This
is not evidence that the Lean project used a private filesystem dependency.
The audit documentation does not reproduce personal filesystem prefixes.

The generated HTML additionally requests
`https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-chtml.js`. That externally served
major-version selector is not a vendored asset and is not byte-identified by
this audit. No externally served response bytes or fonts are redistributed in
the copied static asset tree. The manifest records this boundary.

## Dependency documentation

The [dependency documentation](../docs/DEPENDENCIES.md) records this browser runtime
separately from the nine Lean/Lake package pins:

| Dependency | Pin/provenance | License and source availability |
|---|---|---|
| Blueprint Graphviz browser runtime | `@hpcc-js/wasm` 0.3.13, exact official npm asset matches; Graphviz 2.44.0 source `6b0de802...`, HPCC source `421e9a16...` | Apache-2.0 bindings; EPL-1.0 Graphviz; CPL-1.0 VPSC; retained permissive component/runtime notices. Full notices, hashes and locally distributed source archives: `blueprint/third_party/`. |

The Python supplier `plastexdepgraph` 0.0.5 includes an Apache-2.0 LICENSE and
NOTICE `Copyright 2020-2024, Patrick Massot`; its metadata's MIT classifier is
inconsistent with that included LICENSE. LeanBlueprint's pinned source likewise
has Apache-2.0 LICENSE and NOTICE. Neither supplier license replaces the bundled
browser components' licenses.

Project-authored software and styling use the root Apache-2.0 license. The
manuscript PDF and extracted source are not bundled, and no manuscript
redistribution license is inferred. The native source archives and browser
assets in the third-party tree retain their actual component licenses.
