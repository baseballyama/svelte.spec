import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.const"],
	description: "A const state variable cannot be reassigned",
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
