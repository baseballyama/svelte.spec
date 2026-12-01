import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.classify.special"],
	description: "An unknown svelte: name is rejected",
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_tag' }
});
