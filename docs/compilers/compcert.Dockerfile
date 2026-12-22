# CompCert's reference interpreter (`ccomp -interp`), for `fuzz.py --printed --compcert`.
# CompCert is under the INRIA Non-Commercial License: see README.md before running it.
#
#   docker build -t cstyle-compcert -f docs/compilers/compcert.Dockerfile docs/compilers
FROM ocaml/opam:debian-12-ocaml-4.14@sha256:9ceb54941ff0e056914441bf26252915627b42549857c7e3d1e33b313270444c
RUN opam repo add coq-released https://coq.inria.fr/opam/released && opam update -y && \
    opam install -y -j 16 coq-compcert.3.18 rocq-core.9.2.1 rocq-stdlib.9.2.0 coq-flocq.4.2.2 \
      coq-menhirlib.20260209 menhir.20260209
