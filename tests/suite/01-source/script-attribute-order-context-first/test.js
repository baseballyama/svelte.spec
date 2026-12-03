import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.script.attribute-check-order'],
	description: 'An invalid context attribute before a reserved attribute is reported first (which error is reported for several error conditions is pinned only at the reference level)',
	kind: 'compile-error',
	level: 'reference',
	error: { code: 'script_invalid_context' }
});
