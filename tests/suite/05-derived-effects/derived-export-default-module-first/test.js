import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.export'],
	description: 'A default export before the declaration of the derived',
	kind: 'compile-error',
	error: { code: 'derived_invalid_export' }
});
