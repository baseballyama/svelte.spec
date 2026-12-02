import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.invalid-handler'],
	description: 'The early error applies to elements nested inside snippet, each and if blocks',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'attribute_invalid_event_handler' }
});
