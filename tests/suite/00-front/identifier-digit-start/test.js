import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.error-expected"],
	description: "A digit does not start an identifier",
	kind: 'compile-error',
	error: { code: "expected_identifier" }
});
