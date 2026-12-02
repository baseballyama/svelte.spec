import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.deprecated'],
	description: 'Slot elements of a custom element component in runes mode are not warned about',
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
