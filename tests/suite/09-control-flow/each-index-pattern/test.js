import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.syntax"],
	description: "Only one index identifier is allowed",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
