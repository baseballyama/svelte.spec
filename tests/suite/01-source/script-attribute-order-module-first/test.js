import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.script.attribute-check-order'],
	description: 'A module attribute with a value before an invalid context attribute is reported first (which error is reported for several error conditions is pinned only at the reference level)',
	kind: 'compile-error',
	level: 'reference',
	error: { code: 'script_invalid_attribute_value' }
});
