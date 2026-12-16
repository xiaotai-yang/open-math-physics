FROM ubuntu:24.04
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git zstd libatomic1 \
    && rm -rf /var/lib/apt/lists/* && mkdir /proof && chown ubuntu:ubuntu /proof
WORKDIR /proof
COPY lean-toolchain ./
RUN test "$(cat lean-toolchain)" = leanprover/lean4:v4.29.1 \
    && curl -fsSL --retry 4 https://github.com/leanprover/lean4/releases/download/v4.29.1/lean-4.29.1-linux.tar.zst -o /tmp/lean.zst \
    && echo 'bf062d29556d655685fb287563c249ad6a8fde34352c18b5e32568a595c1aec1  /tmp/lean.zst' | sha256sum -c \
    && tar --zstd -xf /tmp/lean.zst -C /opt && rm /tmp/lean.zst
ENV PATH="/opt/lean-4.29.1-linux/bin:${PATH}" LEAN_NUM_THREADS=4
USER ubuntu
COPY lake-manifest.json lakefile.toml Audit.lean imports ./
RUN mkdir -p .lake/build && touch .lake/build/.keep && xargs -a imports lake exe cache get && rm -rf /home/ubuntu/.cache/mathlib
