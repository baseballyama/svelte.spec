import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-attributes'],
	description: 'aria-* attributes on visible elements are fine',
	kind: 'compile',
	warnings: []
});
