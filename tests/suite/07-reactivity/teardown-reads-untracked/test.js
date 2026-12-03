import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.teardown-untracked', 'untrack.inv.untracked'],
	description: 'Reads made by a teardown function record no dependency, also when the teardown runs while a reaction is active (here an effect owned by a derived, torn down while the derived is re-evaluated for an effect that reads it)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [a, b, x, s] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['effect 0', 'E d=0']);
		logs.length = 0;
		a.click();
		flushSync();
		b.click();
		flushSync();
		assert.deepEqual(logs, ['teardown 0', 'effect 1']);
		logs.length = 0;
		x.click();
		flushSync();
		assert.deepEqual(logs, ['U teardown s=0', 'E d=1']);
		logs.length = 0;
		s.click();
		flushSync();
		assert.deepEqual(logs, []);
	}
});
