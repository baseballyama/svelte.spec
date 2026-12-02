import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.const"],
	description: "An update expression on a const state variable is rejected with constant_assignment",
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
