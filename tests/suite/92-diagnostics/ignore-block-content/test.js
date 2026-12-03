import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'A svelte-ignore comment before a block or a component applies to the elements inside it, not to later siblings',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
