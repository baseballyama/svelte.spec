import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.elements'],
	description: 'Elements in every branch of each, await, key and if blocks, and MathML elements, are checked',
	kind: 'compile-warning',
	warnings: [...Array(8).fill('a11y_missing_attribute'), 'a11y_accesskey']
});
