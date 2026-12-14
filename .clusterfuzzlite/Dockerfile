FROM gcr.io/oss-fuzz-base/base-builder-rust@sha256:728df31ce4865904cf5a222e2744af838873cf4bb5f30d6931a5614788d25261

COPY . $SRC/jpeg2000_rs
WORKDIR $SRC/jpeg2000_rs
COPY .clusterfuzzlite/build.sh $SRC/
RUN chmod +x $SRC/build.sh
