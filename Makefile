.PHONY: unpack verify-c11 test verify-lean all

all: unpack verify-c11 test verify-lean

unpack:
	tar -xJf certs/all_10_exact_certs.tar.xz -C certs

src/verify_exact_c99: src/verify_exact_c99.c src/exact_z5_check.h src/exact_phi_data.h
	gcc -O3 -std=c11 -Wall -Wextra -Werror src/verify_exact_c99.c -o src/verify_exact_c99

verify-c11: unpack src/verify_exact_c99
	./src/verify_exact_c99

test: unpack src/verify_exact_c99
	pytest -v -W error tests/test_cube_transference.py

verify-lean:
	cd lean && lake build CubeTransferenceExact && lake env lean -DwarningAsError=true AuditAxioms.lean
