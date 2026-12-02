import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.invalid-handler'],
	description: 'A String literal or template literal written as an expression is an expression value, so the early error does not apply (the value is checked only at runtime)',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
