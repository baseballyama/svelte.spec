import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.name.missing'],
	description: 'An out: directive with an empty name is rejected with directive_missing_name',
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
