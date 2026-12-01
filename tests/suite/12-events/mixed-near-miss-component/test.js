import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.mixed'],
	description: 'on: directives on components do not count for mixed_event_handler_syntaxes',
	kind: 'compile',
	warnings: []
});
