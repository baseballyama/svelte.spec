import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.script.attribute-check-order'],
	description: 'A reserved attribute before an invalid context attribute is reported first (which error is reported for several error conditions is pinned only at the reference level)',
	kind: 'compile-error',
	level: 'reference',
	error: { code: 'script_reserved_attribute' }
});
