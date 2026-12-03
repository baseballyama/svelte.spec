import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'Nested svelte-ignore comments accumulate; codes not ignored at a nested element are still reported (ported from validator/ignore-warnings-cumulative)',
	kind: 'compile-warning',
	warnings: ['a11y_distracting_elements']
});
