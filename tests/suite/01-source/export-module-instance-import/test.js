import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.export.undefined'],
	description: 'An export specifier of the module script can name an import of the instance script, which is a binding of the module scope',
	kind: 'compile',
	warnings: []
});
