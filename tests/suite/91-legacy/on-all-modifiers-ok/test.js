import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.modifier', 'legacy.on.early.passive'],
	description: 'All valid modifiers may be combined, except passive with preventDefault or nonpassive',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
