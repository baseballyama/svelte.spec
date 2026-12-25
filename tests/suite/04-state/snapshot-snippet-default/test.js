import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.snapshot.anywhere', 'snippet.params.defaults'],
	description:
		'$state.snapshot in the default value of a snippet parameter (expected failure of the server: the reference does not transform the parameters)',
	kind: 'runtime',
	html: '<p>1</p>'
});
