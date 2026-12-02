import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.value'],
	description: 'An on: directive with an unquoted text value is rejected',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
