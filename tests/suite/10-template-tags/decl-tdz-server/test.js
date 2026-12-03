import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.tdz'],
	description: 'On the server, in an unmarked legacy component, a declaration tag that reads a later declaration tag of the same fragment throws a ReferenceError',
	kind: 'ssr',
	html: '<p>ReferenceError</p>'
});
