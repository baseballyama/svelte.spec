import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.invalid-handler'],
	description: 'In legacy mode an unquoted event attribute value with two expressions is attribute_invalid_event_handler',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'attribute_invalid_event_handler' }
});
