import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.modifier'],
	description: 'An unknown modifier on an element on: directive is rejected',
	kind: 'compile-error',
	error: { code: 'event_handler_invalid_modifier' }
});
