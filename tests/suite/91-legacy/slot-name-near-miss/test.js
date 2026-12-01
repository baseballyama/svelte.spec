import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.name', 'legacy.slot.early.name-default'],
	description: 'Any text other than default is a valid slot name',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
