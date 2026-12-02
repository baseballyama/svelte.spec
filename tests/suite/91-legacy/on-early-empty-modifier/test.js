import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.modifier'],
	description: 'An empty modifier is not a valid modifier',
	kind: 'compile-error',
	error: { code: 'event_handler_invalid_modifier' }
});
