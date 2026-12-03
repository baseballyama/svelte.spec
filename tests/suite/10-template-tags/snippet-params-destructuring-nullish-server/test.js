import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.params.destructuring-nullish', 'snippet.server'],
	description: 'On the server, reading a name of a destructuring parameter whose argument is missing throws a TypeError out of render',
	kind: 'ssr',
	html: '<p>TypeError</p>'
});
