import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.declared-store', 'store.sub.server', 'snippet.params.defaults'],
	description:
		'A store subscription in the default value of a snippet parameter (expected failure of the server: the reference does not transform the parameters)',
	kind: 'runtime',
	html: '<p>H</p><p>a</p>'
});
