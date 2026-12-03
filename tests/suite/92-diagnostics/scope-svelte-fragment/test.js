import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.not-components'],
	description: 'The attributes of svelte:fragment are not checked, but its children are (legacy mode)',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
