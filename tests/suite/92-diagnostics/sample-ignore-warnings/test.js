import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'One svelte-ignore comment listing two codes suppresses both for the element and its descendants only (ported from validator/ignore-warnings)',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
