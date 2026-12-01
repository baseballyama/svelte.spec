import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.error-expected"],
	description: "An identifier is required after the comma of an each block",
	kind: 'compile-error',
	error: { code: "expected_identifier" }
});
