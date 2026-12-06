---
layout: post
title: "Who checks the model checkers? Hardened testing of TLA+ tools"
date: 2026-12-05
author: Igor Konnov
categories: tlaplus fuzzing testing
tlaplus: true
lean: false
math: true
shell: false
python: true
hidden: false
feed: true
---

In 2026, AI tools became much better at writing code. A lot of code.  When
people started prompting Claude to rewrite all kinds of systems, I began to
think about the day when people would generate new verification tools with AI.
It did not take long. I experimented with [Wunderspec][], a framework for
writing specifications and new model checkers in Python and Rust. Early
prototypes that wanted to take the place of [TLC][] (the state-enumerating model
checker for TLA<sup>+</sup>) appeared in January-February 2026. Now, in December
2026, **alternatives to TLC are popping up like mushrooms after rain**. Just to
name a few that I learned about recently: [Everystate][], [Manyan][], [TLX][],
and [Warpspec][].

The big question, obviously, was: **If we know that AI-generated code has bugs,
how do we make sure that the new AI-generated verification tools have as few
bugs as possible?** Fast forward, [George Pîrlea][Pirlea] and [Ilya
Sergey][Sergey] will recommend all of us to write these new tools directly in
Lean, as they did with [Veil][]. Intellectually, it's hard to disagree with
their approach. However, the alternatives to TLC are written in various
programming languages, e.g., C11 and Rust, not in Lean yet. Moreover,
[Warpspec][] runs on GPUs. This probably goes over the limits of Lean.

Back to Q1 2026, we were still findings bugs in [TLC][] and [Apalache][], and
these bugs were far from trivial. Since I used software fuzzers before and
looked into their internals, I proposed to the [TLA<sup>+</sup>
Foundation][tla-foundation] to develop a fuzzing framework to test TLC vs.
Apalache, with the potential of applying the same framework for testing
alternative model checkers. There was already a precedent in the form of the
[Validation Test Suite][vts], which was developed at NVIDIA for qualification in
the automotive industry. So the TLA<sup>+</sup> Foundation decided to support
the [FuzzTLA][fuzztla] project, and this is what this blog post is about.

Below, I only give the most important highlights of the FuzzTLA project. For
details, check the [detailed report][report].

*This text is artisanally typed on a keyboard, with occasional suggestions
from Copilot (most of them ignored anyway). The figures are generated with
MAI Code 2 (feeling adventurous).*

## 1. FuzzTLA design

FuzzTLA generates TLA<sup>+</sup> specifications, parses them with SANY and
runs both TLC and Apalache. It compares their verdicts and selects interesting
inputs to mutate for the next generation. It can also run TLC against itself,
e.g., one worker against multiple workers, as well as alternative model
checkers, which we call *generic checkers*. The overall workflow is illustrated
in Figure 1.

The IR generator produces TLA<sup>+</sup> specifications from random byte
arrays. From there, we have two independent paths: TLC and generics go via the
SANY parser, while Apalache consumes the IR directly. This allows us to
independently test the parser. Both model checkers run to verify state
invariants or temporal properties. Their agreement or disagreement is saved by
the aggregator stage, which is later used by the triager to look for findings.
Further, the high-quality inputs that pass the aggregator stage are mutated and
fed back into the corpus.

Once a fuzzing campaign is finished, the triager script filters out the known
findings and labels the unknown issues as *new*. The further triaging is done
with AI tools: Claude Code Opus 5.5, Codex GPT 6.1-Sol, and Kimi K3. In the
course, of the project, I used earlier versions of those tools as well.

<figure>
  <a href="{{ site.baseurl }}/img/fuzztla-design.svg"
    target="_blank" title="Click to open full-size"><picture>
    <img class="responsive-img"
    src="{{ site.baseurl }}/img/fuzztla-design.svg"
    alt="FuzzTLA fuzzing and differential testing pipeline">
  </picture></a>
  <figcaption>Figure 1: FuzzTLA generates specifications and compares the verdicts.</figcaption>
</figure>

FuzzTLA supports several techniques:

 - **PBT-like generation** of TLA<sup>+</sup> specifications. This is done by
 generating random byte arrays and decoding them with IR generators, inspired by
 [Hypothesis][].  Actually, the same approach as in Hypothesis did not work well
 for us, so we had to introduce several important modifications. See Sections
 2.2 and 3.1 in the [report][].
 
 - **Mutation of high-quality inputs.** In every generation (1000 inputs by
 default), the tool selects the best inputs, mutates them via byte-level
 mutations, and feeds them back as new inputs. See Section 3.2 in the [report][].
 
 - **Metamorphic testing.** This technique applies equivalent transformations to
 TLA<sup>+</sup> specifications and checks whether the model checkers produce
 consistent results. For example, we found a bug in TLC by turning $\Box (x \ge
 0)$ into $\Box(\neg(\neg(\Box(x \ge 0))))$.  See Section 3.3 in the [report][].

 - **Random graph generation.** To produce transition systems with rich
 behavior, we decode random inputs as graphs and use these graphs to produce
 TLA<sup>+</sup> specifications. Since the tool knows the graph structure, it
 can predict which invariants should fail. See Section 3.4 in the [report][].
 
## 2. Findings

Over the course of this project, I ran over 90 fuzzing campaigns against TLC and
Apalache, and a few against Manyan. In the course of those campaigns, FuzzTLA
generated and tried about 20 million of TLA+ specifications. The experiments
were run on a dedicated machine equipped with AMD Ryzen 9 5950X 16-Core
Processor and 128 GB memory. Due to availability of many CPU cores and large
memory capacity, multiple corpus entries were checked in parallel.

The findings as in the [report][] are summarized in Table 1. Since most of the
campaigs went into diff-testing TLC vs. Apalache, we have a number of
discrepancies between Apalache and TLC.

<figure markdown="1">

| Tool              | Total | Incorrect verdicts | Performance | Error codes | Other |
|:------------------|------:|-------------------:|------------:|------------:|------:|
| Apalache          |    57 |                 17 |           4 |           1 |    35 |
| TLC               |    26 |                  4 |           3 |          11 |     8 |
| Community Modules |     2 |                  0 |           0 |           0 |     2 |
| SANY              |     4 |                  0 |           0 |           0 |     4 |
| Manyan            |    21 |                  1 |           2 |           2 |    16 |
| **Total**         | **110** |             **22** |       **9** |     **14** | **65** |

<figcaption>Table 1: Findings by tool and category (as in the report)</figcaption>
</figure>

**Highlights.** Since there are a hundred of findings, we cannot list all of
them here. You can check all of them in the [issues][] section of the project. I
just want to highlight several amuzing ones here:

 - [apalache-optimizer-002](https://github.com/tlaplus/model-checker-hardening/issues/400):
 The Apalache preprocessor uses Scala/Java semantics when simplifying
 TLA<sup>+</sup> constant expressions like $(-100) \div 33$ and $(-100)\ \%\
 33$. SMT and TLC round down the quotient, whereas Scala/Java semantics round it
 towards zero. We have already triggered this footgun several times. This
 finding is not deep, but it is especially important in the age of AI-generated
 code, though the code in question was hand-written. I have seen announcements
 of various toolchains and verification frameworks that single-handedly combine
 different verification tools. It's crucial to understand the differences in
 semantics there.

 - [tlc-014](https://github.com/tlaplus/model-checker-hardening/issues/183) and
 [apalache-temporal-006](https://github.com/tlaplus/model-checker-hardening/issues/362):
 TLC treated $\Box(\neg(\neg(\Box(x \ge 0))))$ incorrectly, whereas Apalache had
 an issue with $\Box((P \land \diamond P) \Rightarrow P)$. Obviously, nobody
 would write such formulas by hand, but they could be produced as a result of
 automatic translation. If you are writing a new model checker for
 TLA<sup>+</sup>, pay special attention to temporal operators. This is where
 many bugs are hiding.

 - [tlc-022](https://github.com/tlaplus/model-checker-hardening/issues/370),
   [apalache-bmc-002](https://github.com/tlaplus/model-checker-hardening/issues/280),
   and
   [apalache-bmc-017](https://github.com/tlaplus/model-checker-hardening/issues/295):
 The set of functions $[\{\} \rightarrow T]$ contains exactly the empty
 function, whereas $[S \rightarrow \{\}]$ is empty when $S$ is non-empty. (If
 you find this counterintuitive, you are not alone.) These edge cases exposed
 distinct defects in both checkers.  TLC compared domains and co-domains
 pairwise, so it considered such function sets to be unequal, even though their
 fingerprints agreed. Apalache considered $[\{\} \rightarrow \{\}]$ as empty,
 which eliminated certain initial states and produced false negatives. To our
 luck, TLAPS got the semantics right. These findings also highlight how tricky
 semantic cases can creep into the tools.

 - [tlc-020](https://github.com/tlaplus/model-checker-hardening/issues/277):
 Multiple workers in TLC could corrupt a shared set. This issue was
 [reported](https://github.com/tlaplus/tlaplus/issues/1445) several weeks before
 FuzzTLA found it. Our campaign of running a single worker TLC against
 multiple-worker TLC found 25 instances of this issue.

**Latest experiments.**
A few days after publishing the report, the figures in Table 1 are outdated
already. I have also run FuzzTLA campaigns on [Everystate][], [Warpspec][], and
[TLX][]. In every single campaign, FuzzTLA and AI tools came back with findings.
Check the latest list of [issues][] in the project.  Warpspec is an interesting
case, since it also uses a GPU for model checking.  Luckily, my workstation has
an NVidia GPU as well, though a bit older model.

## 3. Conclusions

When I started FuzzTLA, I did not expect to find this number of issues in the
tools. The issue with $[\{\} \rightarrow \{\}]$ is especially striking, as it
requires only shallow data structures, which looks exactly like a bug that could
be discovered with property-based testing. Actually, we have PBT tests in
Apalache, but these tests do not capture the exact semantics of TLA<sup>+</sup>.
The hard part about property-based testing is about writing the properties, not
surprisingly.

Another surprise are the alternative model checkers, which are all AI-generated.
Yes, there are bugs in them as well. But they are not slop! Apart from real
bugs, these tools deviate from TLC in interesting ways, like not reporting bugs
on division by zero, or not reporting errors on application outside of a
function's domain. Interestingly, this is consistent with the semantics of
TLA<sup>+</sup>, and Apalache has similar behavior, as it translates the
specifications to SMT.

When it comes to AI-generated model checkers, we have a new challenge. It is
insufficient to give the AI tools a static test suite, as they will quickly find
workarounds for the static tests. Hence, we need an adversarial approach, like
fuzzing. I am curious to see, whether the AI tools would be able to quickly
adapt to the testing strategies of FuzzTLA.

At this point, compute becomes a bottleneck. It usually takes 6-10h to run a
small campaign of 100k inputs against two model checkers, and it takes several
days to run larger campaigns with a million of inputs. To run several campaigns
against 5-10 model checkers will require much more than a single workstation.
If someone wants to donate compute, please get in touch via [contact][].

Finally, we have not fuzzed TLAPS with FuzzTLA yet. Most likely, it requires a
slightly different approach, as TLAPS is a proof system rather than a model
checker. I am curious about finding bugs there as well!

<!-- post-cta-here -->

<!-- References -->

[contact]: https://konnov.phd?pmf=20260427&utm_source=protocols_made_fun&utm_medium=referral&utm_campaign=pmf_site
[Igor Konnov]: https://konnov.phd?utm_source=protocols_made_fun&utm_medium=referral&utm_campaign=pmf_site
[Apalache]: https://apalache-mc.org
[LI]: https://www.linkedin.com/in/igor-konnov-at/
[Wunderspec]: https://github.com/wunderspec/wunderspec
[Manyan]: https://github.com/soasme/manyan/
[Everystate]: https://github.com/mattzcarey/everystate
[Warpspec]: https://github.com/praveenperera/warpspec
[Pirlea]: https://pirlea.net/
[Sergey]: https://ilyasergey.net/
[Veil]: https://veil.dev/
[TLC]: https://github.com/tlaplus/tlaplus
[TLX]: https://github.com/tlaplus-x/tlx
[tla-foundation]: https://foundation.tlapl.us/
[vts]: https://github.com/tlaplus/ValidationTestSuite 
[FuzzTLA]: https://github.com/tlaplus/model-checker-hardening
[report]: https://arxiv.org/abs/2612.06013
[Hypothesis]: https://hypothesis.works/
[issues]: https://github.com/tlaplus/model-checker-hardening/issues?q=is%3Aissue
