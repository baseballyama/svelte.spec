import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.slot-no-deprecation'],
	description: 'In a runes-mode custom element component, slot elements do not cause slot_element_deprecated',
	kind: 'compile',
	compileOptions: { customElement: true, runes: true },
	warnings: []
});
