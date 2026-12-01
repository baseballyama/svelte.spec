import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.continuation-invalid"],
	description: "{:else if} is not allowed in an each block",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
