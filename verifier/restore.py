"""Restore the 18 reference gzip archives, checking the original byte digests."""
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parent
records = (root / "CERTIFICATES_SHA256.txt").read_text().splitlines()
if len(records) != 18:
    raise SystemExit("Incomplete certificate list")
for row in records:
    expected, name = row.split()
    target = root / "certificates" / Path(name).name
    if target.is_symlink() or target.parent.is_symlink():
        raise SystemExit("Refusing a symbolic link")
    encoded = (root / "encoded" / (target.name + ".hex")).read_bytes()
    data = bytes.fromhex(encoded.decode("ascii"))
    if sha256(data).hexdigest() != expected:
        raise SystemExit(f"Damaged certificate {name}")
    target.parent.mkdir(exist_ok=True)
    if target.exists():
        if target.read_bytes() != data:
            raise SystemExit(f"Existing certificate differs: {name}")
    else:
        with target.open("xb") as dest:
            dest.write(data)
print("Verified 18 reference certificates")
