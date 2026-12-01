import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.disconnect-owned-effects'],
	description: 'When a derived disconnects during a flush, its owned effects that have a teardown are suspended: the teardown runs and sees the current values, and the effect runs again when the derived is connected again; reads made by the teardown record no dependency; an owned effect without teardown or abort signal is not suspended',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [hide, show, y] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['E show=true', 'U run', 'V y=0']);
		logs.length = 0;
		hide.click();
		flushSync();
		assert.deepEqual(logs, ['E show=false', 'U teardown show=false y=0']);
		logs.length = 0;
		y.click();
		flushSync();
		assert.deepEqual(logs, ['V y=1']);
		logs.length = 0;
		show.click();
		flushSync();
		assert.deepEqual(logs, ['E show=true', 'U run']);
	}
});
