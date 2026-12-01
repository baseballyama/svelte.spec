import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.misplaced-scope'],
	description: 'scope is only for th',
	kind: 'compile-warning',
	warnings: ['a11y_misplaced_scope']
});
