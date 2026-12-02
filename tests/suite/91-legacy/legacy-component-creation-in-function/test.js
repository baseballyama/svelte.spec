import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.creation-warning'],
	description: 'new on a component import with a target option is warned about inside a function body of the instance script',
	kind: 'compile-warning',
	warnings: ['legacy_component_creation']
});
