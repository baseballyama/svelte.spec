import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.warning.component-name-lowercase'],
	description: 'The warning also applies to an unreferenced import of the module script',
	kind: 'compile-warning',
	warnings: ['component_name_lowercase']
});
