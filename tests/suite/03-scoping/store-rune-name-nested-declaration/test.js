import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.rune-name-undeclared'],
	description: 'Declarations of state, derived or effect that are not at the top level do not turn the runes into store subscriptions',
	kind: 'runtime',
	html: '<p>2</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, [['effect', 2, 0]]);
	}
});
