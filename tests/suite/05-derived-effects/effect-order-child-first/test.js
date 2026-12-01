import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.order.component"],
	description: "The top-level effects of a component run after the effects of the components it renders, both on mount and on update",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['first 0', 'second 0', 'parent 0', 'first 1', 'second 1', 'parent 1']);
	}
});
