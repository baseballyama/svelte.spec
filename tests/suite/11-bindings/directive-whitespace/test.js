import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.syntax.value'],
	description: 'White space is allowed around = and inside the braces',
	kind: 'compile',
	warnings: []
});
