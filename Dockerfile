# The whole proof on a clean Ubuntu, everything from public downloads with checksums:
#   docker build -t blood-z . && docker run --rm --memory 40g blood-z
# The optimised compiler: docker run --rm --memory 44g -e FLAGS= blood-z
FROM ubuntu:24.04@sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391
RUN apt-get update -qq && DEBIAN_FRONTEND=noninteractive apt-get install -yqq --no-install-recommends \
    clang-19 lld-19 libc6-dev libgcc-13-dev strace git curl ca-certificates xz-utils > /dev/null
RUN curl -fsSLo /zig.tar.xz https://ziglang.org/download/0.17.1/zig-x86_64-linux-0.17.1.tar.xz \
 && echo "3581863e3cbcfd0fce0efc682ce7e9e93da96668a977791d356a26d2a7e9b17a  /zig.tar.xz" | sha256sum -c \
 && mkdir /zig && tar -xJf /zig.tar.xz -C /zig --strip-components 1 && rm /zig.tar.xz
RUN git -c advice.detachedHead=false clone -q --depth 1 --branch v0.0.19 https://github.com/anomalyco/blood /blood \
 && test "$(git -C /blood rev-parse HEAD)" = 2d107f137191b2c89b36998034017627a48fbf34
# the official compiler, used only after our own result is finished
RUN curl -fsSLo /official.tar.gz https://github.com/anomalyco/blood/releases/download/v0.0.19/blood-0.0.19-linux-x86_64.tar.gz \
 && echo "1ed9c1a22f26a5de04901a0cd2ac4e5dc86fc74dc1151231d30cc01f88a1b9c8  /official.tar.gz" | sha256sum -c \
 && mkdir /official && tar -xzf /official.tar.gz -C /official blood && rm /official.tar.gz
COPY . /blood-z
ENV ZIG=/zig/zig BLOOD_SRC=/blood OFFICIAL=/official/blood
CMD ["/blood-z/prove.sh", "/proof"]
