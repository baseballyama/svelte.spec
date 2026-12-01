import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.pending'],
	description: '$effect.pending() can be called in $effect, $effect.pre and deriveds',
	kind: 'runtime',
	html: '<p>0</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [['pre', 0], ['effect', 0]]);
	}
});
