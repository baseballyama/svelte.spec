import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.prototype-names'],
	description: 'Control: lower-case names that are not Object.prototype properties compile without accessibility warnings',
	kind: 'compile',
	warnings: []
});
