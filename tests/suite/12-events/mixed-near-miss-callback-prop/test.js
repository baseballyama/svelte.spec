import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.mixed'],
	description: 'An on-prefixed attribute of a component together with an on: directive on an element is not mixed_event_handler_syntaxes',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
