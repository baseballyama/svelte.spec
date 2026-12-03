import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.not-components'],
	description: 'The attributes of svelte:boundary are not checked (an onerror handler is not an event attribute of a checked element), but its children are',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
