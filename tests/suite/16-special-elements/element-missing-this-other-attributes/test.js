import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.missing-this'],
	description: 'A svelte:element with attributes but none named this',
	kind: 'compile-error',
	error: { code: 'svelte_element_missing_this' }
});
