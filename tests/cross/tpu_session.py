"""Create a Colab TPU session under a notebook hash that is known before the request, or release it.

  python tests/cross/tpu_session.py new NAME KIND HASH
  python tests/cross/tpu_session.py release HASH KIND

A request for a TPU can succeed on the server after `colab new` has given up. The runtime is then
without a name and costs units. The hash belongs to one request, so `release` finds that runtime and
no other one. It has to run with the Python of the Colab CLI.
"""

import sys
import time
import uuid

from colab_cli.client import Assignment, Variant
from colab_cli.commands import session
from colab_cli.common import state


def release(key, kind):
    """Stop the runtime of this request, also if it comes late."""
    accelerator = session.resolve_runtime_options(tpu=kind)[1]
    for wait in (0, 15, 30, 60):
        time.sleep(wait)
        found = state.client._get_assignment(key, Variant.TPU, accelerator)
        if isinstance(found, Assignment):
            state.client.unassign(found.endpoint)
            print(f"released {found.endpoint}")
            return
        if wait == 0 and "--late" not in sys.argv:
            break
    print("no runtime belongs to this request")


def main():
    if sys.argv[1] == "release":
        release(uuid.UUID(sys.argv[2]), sys.argv[3])
        return
    name, kind, key = sys.argv[2], sys.argv[3], uuid.UUID(sys.argv[4])
    fresh = uuid.uuid4
    # `colab new` takes its hash from the first call.
    keys = iter([key])
    setattr(session.uuid, "uuid4", lambda: next(keys, None) or fresh())  # noqa: B010
    session.new(session=name, tpu=kind)


if __name__ == "__main__":
    main()
