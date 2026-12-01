import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.no-escapes","notation.identifier.error-expected"],
	description: "A braced Unicode escape sequence does not start an identifier",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "expected_identifier" }
});
