import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.expr.scope', 'scope.shadowing', 'snippet.scope.not-outside'],
	description: 'An attribute in the start tag of a component does not see the snippets in the content of the component: the name denotes the outer binding (expected to fail on the reference)',
	kind: 'runtime',
	html: '<p title="string"><b>snippet</b></p>'
});
