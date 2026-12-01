import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.elements'],
	description: 'Elements inside blocks, snippets, svelte:boundary, svelte:head and component children are checked',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute', 'a11y_missing_attribute', 'a11y_missing_attribute', 'a11y_aria_attributes', 'a11y_missing_attribute']
});
