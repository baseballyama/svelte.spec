import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.not-components'],
	description: 'Attributes of components are not checked; their children are',
	kind: 'compile-warning',
	warnings: ['a11y_autofocus']
});
