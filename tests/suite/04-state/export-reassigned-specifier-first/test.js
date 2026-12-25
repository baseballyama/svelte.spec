import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.export.reassigned-specifier'],
	description: 'An export specifier before the declaration of a reassigned state variable',
	kind: 'compile-error',
	error: { code: 'state_invalid_export' }
});
