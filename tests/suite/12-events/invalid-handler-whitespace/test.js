import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.invalid-handler'],
	description: 'White space around the expression inside the quotation marks is text, so onclick=" {handler} " is rejected',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_event_handler' }
});
