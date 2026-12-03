import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'A svelte-ignore code list may span lines (ported from validator/ignore-warnings-newline)',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
