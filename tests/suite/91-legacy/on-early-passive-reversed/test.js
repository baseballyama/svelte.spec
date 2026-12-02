import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.passive'],
	description: 'nonpassive before passive is rejected as well',
	kind: 'compile-error',
	error: { code: 'event_handler_invalid_modifier_combination' }
});
