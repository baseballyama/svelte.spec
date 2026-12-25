import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.declared-store', 'store.sub.server'],
	description:
		'A store subscription in a default value of the context pattern of an each block (expected failure of the server: the reference does not transform the pattern)',
	kind: 'runtime',
	html: '<p>H</p><p>a</p>'
});
