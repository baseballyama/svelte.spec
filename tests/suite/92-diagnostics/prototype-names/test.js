import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.prototype-names'],
	description: 'An element named like an Object.prototype property has no required attributes (reference bug: the compiler crashes)',
	kind: 'compile',
	warnings: []
});
