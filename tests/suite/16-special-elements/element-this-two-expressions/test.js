import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.invalid-this-warning'],
	description: 'A this value of two expression chunks warns',
	kind: 'compile-warning',
	warnings: ['svelte_element_invalid_this']
});
