import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.not-components', 'a11y.autofocus'],
	description: 'Attributes of components are not checked; their children are (ported from validator/a11y-not-on-components)',
	kind: 'compile-warning',
	warnings: ['a11y_autofocus']
});
