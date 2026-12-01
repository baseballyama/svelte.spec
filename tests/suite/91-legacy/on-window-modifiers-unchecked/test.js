import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.modifier'],
	description: 'Modifiers of on: directives on svelte:window are not validated',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
