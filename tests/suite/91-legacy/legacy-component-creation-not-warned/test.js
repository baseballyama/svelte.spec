import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.creation-warning'],
	description: 'A string-literal target key, a second argument, a named import, an import from a module not ending in .svelte, or a missing options object is not warned about',
	kind: 'compile',
	warnings: []
});
