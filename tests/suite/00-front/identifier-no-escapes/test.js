import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.no-escapes","notation.identifier.error-expected"],
	description: "A Unicode escape sequence does not start an identifier",
	kind: 'compile-error',
	error: { code: "expected_identifier" }
});
