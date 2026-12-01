import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.classify.special"],
	description: "svelte: names are case-sensitive",
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_tag' }
});
