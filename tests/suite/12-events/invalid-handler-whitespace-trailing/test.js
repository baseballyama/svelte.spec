import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.invalid-handler'],
	description: 'a single trailing space (onclick="{handler} ") is enough to reject the attribute',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_event_handler' }
});
