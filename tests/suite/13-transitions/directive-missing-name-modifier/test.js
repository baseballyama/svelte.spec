import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.name.missing'],
	description: 'A transition directive whose name is empty but has a modifier is directive_missing_name',
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
