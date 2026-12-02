import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.name.missing'],
	description: 'An animate directive whose name is empty because a modifier follows the colon is rejected with directive_missing_name',
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
