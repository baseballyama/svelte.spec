import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.name.invalid'],
	description: 'The attribute name check does not apply to components (near miss)',
	kind: 'compile',
	warnings: []
});
