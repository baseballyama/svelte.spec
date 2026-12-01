import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.attr.exact-name'],
	description: 'ARIA-REQUIRED is not checked against the implicit role of li',
	kind: 'compile',
	warnings: []
});
