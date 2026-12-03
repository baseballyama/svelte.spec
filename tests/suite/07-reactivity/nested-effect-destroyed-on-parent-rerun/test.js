import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.children', 'reactivity.effect.children-destroyed-first', 'reactivity.inv.teardown-once'],
	description: 'Effects created while an effect runs are its children: they re-run independently, and are destroyed (child teardown first) before the parent re-runs',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [outer, inner] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['outer 0', 'inner 0 0']);
		inner.click();
		flushSync();
		assert.deepEqual(logs.slice(2), ['inner teardown 0', 'inner 0 1']);
		outer.click();
		flushSync();
		assert.deepEqual(logs.slice(4), ['inner teardown 0', 'outer teardown 0', 'outer 1', 'inner 1 1']);
	}
});
