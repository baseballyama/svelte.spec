import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'svelte-ignore suppresses only the listed code (ported from validator/ignore-warning)',
	kind: 'compile-warning',
	warnings: ['a11y_distracting_elements', 'a11y_missing_attribute']
});
