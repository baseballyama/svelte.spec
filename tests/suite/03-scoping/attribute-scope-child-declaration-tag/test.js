import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.fragment', 'scope.shadowing', 'scope.expr.scope'],
	description: 'An attribute does not see a declaration tag in the children of its element',
	kind: 'runtime',
	html: '<div title="outer">inner</div>'
});
