import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.role.tokens'],
	description: 'ASCII white space separates role tokens; empty tokens are ignored',
	kind: 'compile',
	warnings: []
});
