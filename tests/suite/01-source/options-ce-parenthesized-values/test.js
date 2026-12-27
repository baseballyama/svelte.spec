import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.ce.valid-object'],
	description: 'Parentheses around the object and around the values of its properties do not matter',
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
