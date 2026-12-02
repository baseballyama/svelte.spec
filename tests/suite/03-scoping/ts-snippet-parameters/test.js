import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.lang', 'ts.erase.annotations'],
	description: 'Type annotations, optional markers and defaults of snippet parameters are erased; defaults still apply',
	kind: 'runtime',
	html: '<p>1 2 3 4 5 6a</p>'
});
