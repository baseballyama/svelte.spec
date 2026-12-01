import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.pending'],
	description: '$effect.pending() used as the initializer of a declaration evaluates to the pending count (0 here). The reference compiler drops such declarations (proposed expected failure)',
	kind: 'runtime',
	html: '<p>0</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [['effect', 0]]);
	}
});
