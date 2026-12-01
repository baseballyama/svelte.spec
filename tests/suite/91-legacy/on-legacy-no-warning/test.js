import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.deprecated'],
	description: 'event_directive_deprecated is not emitted in legacy mode',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
