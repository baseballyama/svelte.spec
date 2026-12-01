import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.index-identifier"],
	description: "The index must be an identifier: expected_identifier",
	kind: 'compile-error',
	error: { code: 'expected_identifier' }
});
