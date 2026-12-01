import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.attribute'],
	description: 'Attributes, spread attributes and let: directives are accepted on a slot element',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
