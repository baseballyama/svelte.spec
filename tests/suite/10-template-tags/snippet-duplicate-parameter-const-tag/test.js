import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.duplicate"],
	description: "A const tag at the top level of the body that declares a parameter name is rejected",
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
