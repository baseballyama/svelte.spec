import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.missing-this'],
	description: 'this without a value, on a svelte:element with content',
	kind: 'compile-error',
	error: { code: 'svelte_element_missing_this' }
});
