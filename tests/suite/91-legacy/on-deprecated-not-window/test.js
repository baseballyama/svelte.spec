import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.deprecated'],
	description: 'event_directive_deprecated is not emitted for on: directives on svelte:window and similar elements',
	kind: 'compile',
	warnings: []
});
