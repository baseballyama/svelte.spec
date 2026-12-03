import { defineTest } from '#harness';

export default defineTest({
	spec: ['render.syntax', 'render.invalid-expression'],
	description: 'Redundant parentheses around the call or the callee of a render tag are allowed',
	kind: 'runtime',
	html: '<p><b>a</b><b>b</b></p>'
});
