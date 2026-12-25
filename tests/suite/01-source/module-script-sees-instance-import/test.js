import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.module-script.scope'],
	description: 'The names that an import declaration of the instance script declares are visible in the module script',
	kind: 'runtime',
	html: '<p>imported</p>'
});
