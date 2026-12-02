import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.invalid-handler', 'event.custom-element'],
	description: 'An event attribute of a custom element must also have an expression value',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'attribute_invalid_event_handler' }
});
