import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.tdz'],
	description: 'In runes mode, on the server, a declaration tag that reads a later declaration tag of the same fragment throws a ReferenceError',
	kind: 'ssr',
	html: '<p>ReferenceError</p>'
});
