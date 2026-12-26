import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.params.defaults-tdz'],
	description: 'On the server, a default value that reads a name of its own pattern that is not initialized yet throws a ReferenceError',
	kind: 'ssr',
	html: '<p>ReferenceError</p><p>ReferenceError</p>'
});
