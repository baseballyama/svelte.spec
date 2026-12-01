import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.creation-warning'],
	description: 'No warning for a namespace import, an import from a non-.svelte module, or an options object without target',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
