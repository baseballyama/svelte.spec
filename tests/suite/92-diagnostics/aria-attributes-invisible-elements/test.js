import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-attributes'],
	description: 'script and style elements in the template must not have aria-* attributes',
	kind: 'compile-warning',
	warnings: ['a11y_aria_attributes']
});
