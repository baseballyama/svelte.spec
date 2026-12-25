import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.export.snippet'],
	description: 'A snippet that references an import of the instance script can be exported',
	kind: 'compile',
	warnings: []
});
