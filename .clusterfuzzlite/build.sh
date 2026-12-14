#!/bin/bash -eu

cd "$SRC/jpeg2000_rs"

# Override the repo's stable rust-toolchain.toml with the container's nightly toolchain
# required by cargo-fuzz / libfuzzer-sys sanitizer instrumentation.
export RUSTUP_TOOLCHAIN=nightly

cargo fuzz build -O

cargo fuzz list | while read -r target; do
  cp "fuzz/target/x86_64-unknown-linux-gnu/release/$target" "$OUT/$target"
done

if [ -d fuzz/corpus/structured_framing ]; then
  zip -j "$OUT/structured_framing_seed_corpus.zip" fuzz/corpus/structured_framing/*
fi
