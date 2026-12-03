import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.warning.component-name-lowercase'],
	description: 'A regular element named like a binding that is not an import is not reported (near miss)',
	kind: 'compile',
	warnings: []
});
