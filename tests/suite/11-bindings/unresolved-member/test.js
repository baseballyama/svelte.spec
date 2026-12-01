import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.unresolved'],
	description: 'A member expression whose object is unresolved is not rejected',
	kind: 'compile',
	warnings: []
});
