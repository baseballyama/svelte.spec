import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.cycle'],
	description: 'An update expression assigns its operand for the dependency graph: a statement that updates b and reads a, with another that assigns a from b, is a cycle',
	kind: 'compile-error',
	error: { code: 'reactive_declaration_cycle' }
});
