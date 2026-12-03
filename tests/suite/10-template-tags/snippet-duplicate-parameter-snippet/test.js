import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.duplicate"],
	description: "A snippet block at the top level of the body with the name of a parameter is rejected",
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
