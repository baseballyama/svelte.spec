import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.invalid-handler'],
	description: 'A capture-suffixed event attribute with a text value is rejected',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'attribute_invalid_event_handler' }
});
