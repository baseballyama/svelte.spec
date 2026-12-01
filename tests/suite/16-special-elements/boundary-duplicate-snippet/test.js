import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-boundary.snippet-props"],
	description: "Two failed snippets in one boundary are rejected",
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
