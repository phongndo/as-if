// Runs XLA's own passes over HLO text for a named card, without a device.
//   opt DEVICE.txtpb MODE PASSES IN OUT [IN OUT ...]
// MODE is auto (the pass decides) or always. PASSES is a comma list of sort and scatter.
// For each module: "IN changed=0|1 same_text=0|1 same_proto=0|1 verified=0|1", after a check by XLA's verifier before and after.
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

#include "absl/strings/str_split.h"
#include "google/protobuf/io/coded_stream.h"
#include "google/protobuf/io/zero_copy_stream_impl_lite.h"
#include "google/protobuf/text_format.h"
#include "xla/backends/gpu/hlo/transforms/scatter_determinism_expander.h"
#include "xla/backends/gpu/hlo/transforms/sort_rewriter.h"
#include "xla/hlo/ir/hlo_module.h"
#include "xla/hlo/ir/hlo_print_options.h"
#include "xla/hlo/parser/hlo_parser.h"
#include "xla/hlo/transforms/hlo_verifier.h"
#include "xla/stream_executor/device_description.h"
#include "xla/stream_executor/device_description.pb.h"

namespace {
std::string Read(const char* path) {
  std::ifstream f(path);
  std::stringstream s;
  s << f.rdbuf();
  return s.str();
}
std::string Text(const xla::HloModule& m) {
  xla::HloPrintOptions o;
  o.set_print_large_constants(true);
  return m.ToString(o);
}
std::string Bytes(const xla::HloModule& m) {
  std::string s;
  {
    google::protobuf::io::StringOutputStream z(&s);
    google::protobuf::io::CodedOutputStream c(&z);
    c.SetSerializationDeterministic(true);
    m.ToProto().SerializeToCodedStream(&c);
  }
  return s;
}
absl::Status Verify(xla::HloModule* m) {
  xla::HloVerifier v(/*layout_sensitive=*/false, /*allow_mixed_precision=*/false);
  return v.Run(m, {}).status();
}
}  // namespace

int main(int argc, char** argv) {
  if (argc < 6 || argc % 2 != 0) return std::cerr << "usage: opt DEVICE MODE PASSES IN OUT ...\n", 2;
  stream_executor::GpuTargetConfigProto config;
  if (!google::protobuf::TextFormat::ParseFromString(Read(argv[1]), &config)) return std::cerr << "bad device file\n", 2;
  auto device = stream_executor::DeviceDescription::FromProto(config.gpu_device_info());
  if (!device.ok()) return std::cerr << device.status() << "\n", 2;
  std::string mode = argv[2];
  if (mode != "auto" && mode != "always") return std::cerr << "bad mode\n", 2;
  if (mode == "always") xla::gpu::SortRewriter::SetSortModeForTestingOnly(xla::gpu::SortRewriter::Mode::kAlways);
  int failed = 0;
  for (int i = 4; i < argc; i += 2) {
    auto module = xla::ParseAndReturnUnverifiedModule(Read(argv[i]));
    if (!module.ok()) { std::cout << argv[i] << " PARSE " << module.status() << "\n"; ++failed; continue; }
    xla::HloModule* m = module->get();
    if (auto s = Verify(m); !s.ok()) { std::cout << argv[i] << " INPUT NOT VALID " << s << "\n"; ++failed; continue; }
    const std::string text = Text(*m), bytes = Bytes(*m);
    bool changed = false;
    absl::Status status;
    for (absl::string_view pass : absl::StrSplit(argv[3], ',')) {
      absl::StatusOr<bool> r = absl::InvalidArgumentError("no such pass");
      if (pass == "sort") r = xla::gpu::SortRewriter(*device, /*is_deviceless=*/true).Run(m, {});
      if (pass == "scatter") r = xla::ScatterDeterminismExpander().Run(m, {});
      if (!r.ok()) { status = r.status(); break; }
      changed |= *r;
    }
    if (status.ok()) status = Verify(m);
    std::cout << argv[i] << " changed=" << changed << " same_text=" << (text == Text(*m)) << " same_proto=" << (bytes == Bytes(*m)) << " verified=" << status.ok() << "\n";
    if (!status.ok()) { std::cout << "  " << status << "\n"; ++failed; continue; }
    std::ofstream(argv[i + 1]) << Text(*m);
  }
  return failed ? 1 : 0;
}
