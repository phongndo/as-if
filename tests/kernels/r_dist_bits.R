# Every bit of dist() inside R: the arm named on the command line prints one checksum per group.
# usage: R --file=r_dist_bits.R --args STATS.so ; two arms agree if their output is equal
file <- commandArgs(TRUE)[1]
e <- new.env(parent = asNamespace("stats")); e$C_Cdist <- getNativeSymbolInfo("Cdist", dyn.load(file))
D <- stats::dist; environment(D) <- e
set.seed(42); warned <- 0L
sum5 <- function(v) { f <- tempfile(); on.exit(unlink(f)); writeBin(serialize(v, NULL, xdr = FALSE), f); unname(tools::md5sum(f)) }
some <- function(n, p, values) { x <- rnorm(n); i <- runif(n) < p; x[i] <- sample(values, sum(i), TRUE); x }
kinds <- list(normal = rnorm, ties = function(n) sample(-3:3, n, TRUE) / 2, huge = function(n) rnorm(n) * 1e307,
  tiny = function(n) rnorm(n) * 2^-1060, inf = function(n) some(n, .05, c(Inf, -Inf)), na = function(n) some(n, .1, NA_real_),
  nan = function(n) some(n, .1, c(NA, NaN)), few = function(n) some(n, .001, NA_real_), most = function(n) some(n, .8, NA_real_),
  words = function(n) readBin(as.raw(sample.int(256L, 8 * n, TRUE) - 1L), "double", n), zeros = function(n) sample(c(0, -0, 1), n, TRUE))
shapes <- c(lapply(1:60, function(i) c(sample(0:100, 1), sample(0:60, 1))),
  list(c(1, 1), c(2, 1), c(100, 3), c(257, 33), c(300, 400), c(1500, 7), c(7, 1500)))
for (k in names(kinds)) {
  xs <- lapply(shapes, function(s) matrix(as.double(kinds[[k]](prod(s))), s[1], s[2]))
  for (m in c("euclidean", "maximum", "manhattan", "canberra", "binary", "minkowski")) {
    # R warns once for each infinite value in binary, and a million warnings take half a minute
    few <- if (m == "binary") Filter(function(x) length(x) < 1000 || !any(is.infinite(x)), xs) else xs
    r <- withCallingHandlers(lapply(few, function(x) D(x, m)), warning = function(w) { warned <<- warned + 1L; invokeRestart("muffleWarning") })
    cat(k, m, sum5(lapply(r, unclass)), warned, "\n") }
}
# a pair on its own: two rows are too few for a block, so R's own loop computes them
x <- matrix(some(120 * 30, .05, NA_real_), 120); d <- as.matrix(D(x))
ok <- all(vapply(1:300, function(i) { p <- sample(120, 2); identical(c(D(x[p, ])), d[p[1], p[2]]) }, NA))
cat("pairs on their own", ok, "\n")
i <- matrix(sample(c(NA, -5:5), 5000, TRUE), 100, dimnames = list(1:100, NULL)); cat("integers, names, data frame", sum5(list(D(i), D(iris[1:4]), D(i, diag = TRUE, upper = TRUE))), "\n")
