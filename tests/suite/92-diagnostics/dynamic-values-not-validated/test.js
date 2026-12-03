import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.hidden', 'a11y.misplaced-scope'],
	description: 'a11y_hidden and a11y_misplaced_scope do not depend on the value: a dynamic aria-hidden on a heading and a dynamic scope on a div are reported, and so is scope on td',
	kind: 'compile-warning',
	warnings: ['a11y_hidden', 'a11y_misplaced_scope', 'a11y_misplaced_scope']
});
