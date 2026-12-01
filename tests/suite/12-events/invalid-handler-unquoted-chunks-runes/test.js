import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.invalid-handler', 'attr.unquoted-sequence'],
	description: 'In runes mode attribute_unquoted_sequence takes precedence over attribute_invalid_event_handler',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'attribute_unquoted_sequence' }
});
