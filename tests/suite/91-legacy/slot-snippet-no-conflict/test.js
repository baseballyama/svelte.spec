import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.snippet-conflict'],
	description: 'Slot elements together with snippet blocks (but no render tags) are allowed',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
