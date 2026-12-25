import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.export.instance-script', 'state.export.not-reassigned'],
	description: 'An export specifier before the exported declaration of the same state variable does not reassign it',
	kind: 'compile',
	warnings: []
});
