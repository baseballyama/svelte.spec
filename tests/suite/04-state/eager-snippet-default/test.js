import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.eager.anywhere', 'snippet.params.defaults'],
	description:
		'$state.eager in the default value of a snippet parameter (expected failure of the server: the reference does not transform the parameters)',
	kind: 'runtime',
	html: '<p>1</p>'
});
