import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.classify.special"],
	description: "A name that only starts with a special element name is rejected",
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_tag' }
});
