import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.misplaced-scope'],
	description: 'scope on elements other than th is reported (ported from validator/a11y-scope)',
	kind: 'compile-warning',
	warnings: ['a11y_misplaced_scope']
});
