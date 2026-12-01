import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.profile.custom-renderers'],
	description: 'With experimental.customRenderer, customRenderer is accepted in <svelte:options>',
	kind: 'compile',
	compileOptions: { runes: true, experimental: { customRenderer: true } },
	warnings: []
});
