import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.params.defaults-tdz'],
	description: 'On the server, a default value that reads a later parameter throws a ReferenceError',
	kind: 'ssr',
	html: '<p>ReferenceError</p>'
});
