import { defineTest } from '#harness';

export default defineTest({
	spec: ['render.invalid-expression', 'ts.erase.expressions'],
	description: 'A TypeScript-only wrapper around the expression of a render tag is removed before the expression is checked (expected to fail on the reference, which checks the expression with its wrapper)',
	kind: 'runtime',
	html: '<p>1</p> <p>1</p> <p>1</p>'
});
