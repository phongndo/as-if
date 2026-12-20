# as-if

**How much faster can a program run and still give exactly the same answer?**

**as-if** is a research project on numerical optimization. We use formal
proofs and experiments on real hardware to study when faster arithmetic
preserves a program’s results.

The name comes from the *as-if rule*. A program can change how it computes
a result as long as it preserves the behavior that matters to the caller.

## Explore the research

- [Why can batching change a model’s next token?](docs/matrix.md) See why
  processing a prompt all at once can change what the model predicts.
- [When can a compiler skip a square root?](docs/root.md) See how rounding
  can change a decision that looks obvious on paper.
- [How do you check the code that actually runs?](docs/x86.md) Trace a
  correctness claim from a proof to an executable.

## Get started

[Run the checks](docs/running.md) · [Browse the research](docs/README.md) · [How we benchmark](benchmarks/README.md)

[Contribute](CONTRIBUTING.md) · [Cite this work](CITATION.cff) · [Licensing](LICENSING.md)

## Inspiration

[Verified Garbage](https://verified-garbage.dev/) inspired this project’s
approach to combining automated optimization with formal verification.
