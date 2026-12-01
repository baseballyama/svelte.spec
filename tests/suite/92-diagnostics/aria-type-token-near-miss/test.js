import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.token'],
	description: 'Tokens are compared after lowercasing; true/false and undefined are tokens where listed',
	kind: 'compile',
	warnings: []
});
