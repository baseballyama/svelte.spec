import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.parse-warnings"],
	description: "svelte-ignore does not suppress svelte_element_invalid_this, which is emitted while parsing",
	kind: 'compile-warning',
	warnings: ['svelte_element_invalid_this']
});
