import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.export.module-script'],
	description: 'An export specifier of the module script before the declaration of a reassigned state variable',
	kind: 'compile-error',
	error: { code: 'state_invalid_export' }
});
