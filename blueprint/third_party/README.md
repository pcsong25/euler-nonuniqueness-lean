# Blueprint browser runtime notices and source

This directory accompanies the generated blueprint. Distribute it with the
generated HTML, JavaScript and WebAssembly files, including in a private build
artifact. The runtime components retain their individual licenses; the release's
root Apache-2.0 license does not replace them.

Project-authored software and styling are Apache-2.0. The manuscript PDF and
extracted manuscript source are not distributed here; no right to redistribute
the manuscript is inferred from a software license.

`ASSET_MANIFEST.json` identifies the browser assets, their exact SHA-256 hashes,
the upstream distribution members compared with them, and their licenses.
`LICENSE_FILE_PROVENANCE.json` identifies the origins and hashes of the retained
license and notice files.

## Graphviz and its JavaScript bindings

The unchanged `js/hpcc.min.js`, `js/graphvizlib.wasm` and `js/expatlib.wasm` are
byte-for-byte copies of `dist/index.min.js`, `dist/graphvizlib.wasm` and
`dist/expatlib.wasm` from **`@hpcc-js/wasm` 0.3.13**. The JavaScript file was
renamed by the upstream plastexdepgraph distribution. The HPCC bindings are
Apache-2.0; the package contains no separate upstream NOTICE file. See
[the HPCC license](licenses/hpcc-js-wasm-0.3.13-Apache-2.0.txt).

That package's published source commit is
[`421e9a16f6f375ad88aadb18a10a8b2a9862e17c`](https://github.com/hpcc-systems/hpcc-js-wasm/tree/421e9a16f6f375ad88aadb18a10a8b2a9862e17c).
Its build recipes select Graphviz 2.44.0, Expat 2.2.9 and Emscripten 1.39.8.
The WebAssembly binary also contains the Graphviz version string `2.44.0`.

Graphviz 2.44.0 is distributed under **EPL-1.0**, with component-specific notices.
The VPSC and PairingHeap source headers specify **CPL-1.0** for the version
distributed with Graphviz; the mentioned LGPL Adaptagrams distribution is an
alternative upstream distribution. The rbtree and Randomkit components retain
their permissive licenses. Relevant full license texts and notices are in
[`licenses/`](licenses/), including
[EPL-1.0](licenses/Graphviz-2.44.0-EPL-1.0.txt),
[CPL-1.0](licenses/CPL-1.0.txt),
[VPSC](licenses/Graphviz-VPSC-NOTICE.txt),
[PairingHeap](licenses/Graphviz-PairingHeap-NOTICE.txt),
[rbtree](licenses/Graphviz-rbtree-LICENSE.txt) and
[Randomkit](licenses/Graphviz-Randomkit-NOTICE.txt).
Graphviz's copyright holders include AT&T and the contributors identified in the
source archive. The VPSC notices identify Tim Dwyer and Mark Allen Weiss;
Randomkit identifies Jean-Sebastien Roy, Makoto Matsumoto and Takuji Nishimura.

### Source available from this distribution

The source for the Graphviz program, including its VPSC, PairingHeap, rbtree and
Randomkit components and all original source copyright notices, is available
directly in this distribution:

- [Graphviz 2.44.0 source](source/graphviz-2.44.0-6b0de802-source.tar.gz),
  commit `6b0de802c895f86c75360cc67898a07b24f5b5ae`, SHA-256
  `e9263387b4d589bf6081cbcf187d5e22aa4c0de2cd24eef4701dab4ea80f8eab`.
- [HPCC bindings and build recipes](source/hpcc-js-wasm-0.3.13-421e9a16-source.tar.gz),
  commit `421e9a16f6f375ad88aadb18a10a8b2a9862e17c`, SHA-256
  `43872c7f52ef2f4985f1400b985cbbaf02e7773f258b9bdf7e89defbd483e105`.

Download the archives through these links and unpack them with a standard
tar/gzip tool. The Graphviz archive is unchanged upstream source with its
original EPL/CPL and other notices. The HPCC archive includes the custom CMake
files, bindings, configuration overrides and dependency download/build scripts
used by that release. No modifications to the runtime binaries or Graphviz
source are contributed by this Lean release. This release's contribution is the
blueprint content and this accompanying redistribution documentation.

The same pinned public source locations, the official npm tarball and their
hashes are recorded in `ASSET_MANIFEST.json`. An independent reproducible binary
rebuild is not claimed.

On behalf of all upstream Contributors, these runtime components are provided
**AS IS**, without warranties or conditions of any kind, express or implied,
including title, non-infringement, merchantability or fitness for a particular
purpose. All liability of those Contributors for direct, indirect, special,
incidental or consequential damages, including lost profits, is excluded to the
extent permitted by the applicable licenses and law. Any different terms
offered by a distributor are offered by that distributor alone. The complete
upstream licenses govern; this notice does not remove or replace their terms.

## Expat and compiler runtime components

Expat 2.2.9 is used both in the standalone Expat WebAssembly module and by the
Graphviz binding. Its [MIT license](licenses/Expat-2.2.9-MIT.txt) retains the
copyrights of Thai Open Source Software Center Ltd, Clark Cooper and the Expat
maintainers.

The pinned build recipes use Emscripten 1.39.8. Its JavaScript glue and linked
runtime components have permissive licenses. The retained notices cover
[Emscripten](licenses/Emscripten-1.39.8-LICENSE.txt),
[its authors](licenses/Emscripten-1.39.8-AUTHORS.txt),
[musl libc](licenses/musl-COPYRIGHT.txt),
[libc++](licenses/libcxx-LICENSE.txt),
[libc++abi](licenses/libcxxabi-LICENSE.txt) and
[compiler-rt](licenses/compiler-rt-LICENSE.txt).
The source and license URLs and hashes are recorded in the manifest. Including
these runtime notices is conservative; it does not claim that every function
of those libraries is present in the WebAssembly binaries.

## Build package attribution

The asset supplier `plastexdepgraph` 0.0.5 includes an Apache-2.0 LICENSE and a
NOTICE, retained [here](licenses/plastexdepgraph-0.0.5-Apache-2.0.txt) and
[here](licenses/plastexdepgraph-0.0.5-NOTICE.txt). Its NOTICE reads:

> Copyright 2020-2024, Patrick Massot

Its metadata's MIT classifier does not describe the included LICENSE file.
The supplier's license does not replace the licenses of its bundled runtimes.

## Other browser libraries and templates

- D3 5.15.0 by Mike Bostock: [BSD-3-Clause](licenses/D3-5.15.0-BSD-3-Clause.txt).
  The minified asset exactly matches the official npm package.
- d3-graphviz by Magnus Jacobsson:
  [BSD-3-Clause](licenses/d3-graphviz-BSD-3-Clause.txt). The asset exactly matches
  the official plastexdepgraph 0.0.5 wheel. Its adjacent supplier source map has
  36 source contents matching the official d3-graphviz 3.0.4 sources, also
  unchanged in 3.0.4-alpha.1 and 3.0.5. The supplied bundle differs from the npm
  published build, so an exact version among those source-identical releases
  is not asserted. All candidates have the same license and copyright notice.
- jQuery 1.11.1 by the jQuery Foundation and contributors:
  [MIT](licenses/jQuery-1.11.1-MIT.txt). Exact official npm asset match.
- svgxuse 1.1.20 by IcoMoon: [MIT](licenses/svgxuse-1.1.20-MIT.txt).
  Exact official npm asset match.
- plasTeX 3.1 by Kevin D. Smith and contributors:
  [MIT](licenses/plasTeX-3.1-MIT.txt), subject to the separate notices for its
  included software. This covers its theme CSS, `plastex.js` and generated
  theorem CSS. Exact supplier wheel matches, or the exact supplying generator
  module, are recorded in the manifest.
- LeanBlueprint at commit `56e066d30fb7b608a63f4241fee80982d7eae3ef` by
  Patrick Massot: [Apache-2.0](licenses/LeanBlueprint-Apache-2.0.txt) and
  [NOTICE](licenses/LeanBlueprint-NOTICE.txt). This covers its templates and
  `blueprint.css`. The NOTICE is `Copyright 2020-2024, Patrick Massot`.

## IcoMoon-Free icon attribution

The identified icon work is **IcoMoon-Free by Keyamoon / IcoMoon**,
[source snapshot](https://github.com/Keyamoon/IcoMoon-Free/tree/d006795ede82361e1bac1ee76f215cf1dc51e4ca),
used under **Creative Commons Attribution 4.0 International**. The upstream
[dual-license choice](licenses/IcoMoon-Free-license-choice.txt) and the
[complete CC BY 4.0 license](licenses/CC-BY-4.0.txt) are retained. No endorsement
by Keyamoon or IcoMoon is implied.

plasTeX selected these glyphs, rescaled coordinates and combined them into
`symbol-defs.svg`; this release copies that supplied sprite unchanged.
Seventeen of its eighteen symbols match the pinned IcoMoon-Free collection
after expansion of smooth cubic path commands, scaling coordinates from 1024
to 32, and allowing the accumulated coordinate rounding (maximum below 0.002
in a 32-unit viewbox). The detailed comparison and the d3-graphviz source
comparison are in `SOURCE_COMPARISONS.json`. The separate `mindmap` symbol is
not identified as an IcoMoon-Free glyph by that comparison.
