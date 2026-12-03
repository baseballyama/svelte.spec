import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'Two consecutive svelte-ignore comments both apply to the next element (ported from validator/ignore-warnings-stacked)',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
