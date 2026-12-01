import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.name.missing'],
	description: 'An empty animate directive name is directive_missing_name',
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
