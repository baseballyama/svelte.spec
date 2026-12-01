import { defineTest } from '#harness';

export default defineTest({
	spec: ["if.continuation-invalid"],
	description: "A {:then} clause inside an if block is rejected with expected_token",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
