import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.index-identifier"],
	description: "A comma must be followed by an identifier: expected_identifier",
	kind: 'compile-error',
	error: { code: 'expected_identifier' }
});
