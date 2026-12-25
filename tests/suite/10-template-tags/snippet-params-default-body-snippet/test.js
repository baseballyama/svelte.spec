import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.snippet', 'snippet.scope.not-outside', 'snippet.params.defaults'],
	description: 'A default value of a snippet parameter does not see a snippet block of the body with that name (expected to fail on the client on the reference)',
	kind: 'runtime',
	html: '<p>undefined</p> <b>inner</b>'
});
