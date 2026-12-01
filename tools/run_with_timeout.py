#!/usr/bin/env python3
"""Run a command with a timeout, including on macOS without GNU coreutils."""

import os
import signal
import subprocess
import sys


def signal_process(proc: subprocess.Popen[bytes], sig: int) -> None:
    try:
        if os.name == "posix":
            os.killpg(proc.pid, sig)
        else:
            proc.send_signal(sig)
    except ProcessLookupError:
        pass


def main() -> int:
    if len(sys.argv) < 3:
        print("usage: run_with_timeout.py SECONDS COMMAND [ARG ...]", file=sys.stderr)
        return 2

    try:
        seconds = float(sys.argv[1])
    except ValueError:
        print(f"invalid timeout: {sys.argv[1]}", file=sys.stderr)
        return 2

    try:
        proc = subprocess.Popen(
            sys.argv[2:],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            start_new_session=(os.name == "posix"),
        )
    except OSError as exc:
        print(exc, file=sys.stderr)
        return 127

    try:
        output, _ = proc.communicate(timeout=seconds)
    except subprocess.TimeoutExpired:
        signal_process(proc, signal.SIGTERM)
        try:
            output, _ = proc.communicate(timeout=5)
        except subprocess.TimeoutExpired:
            signal_process(proc, signal.SIGKILL)
            output, _ = proc.communicate()
        if output:
            sys.stdout.buffer.write(output)
        return 124

    if output:
        sys.stdout.buffer.write(output)
    if proc.returncode is not None and proc.returncode < 0:
        return 128 - proc.returncode
    return proc.returncode or 0


if __name__ == "__main__":
    sys.exit(main())
