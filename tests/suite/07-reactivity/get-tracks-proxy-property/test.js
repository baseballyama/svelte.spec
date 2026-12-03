import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.tracks'],
	description: 'Reading a property of a state proxy makes that property a dependency; writing another property of the same object does not invalidate the reaction',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [b, a] = target.querySelectorAll('button');
		b.click();
		flushSync();
		assert.deepEqual(logs, ['a 0']);
		a.click();
		flushSync();
		assert.deepEqual(logs, ['a 0', 'a 1']);
	}
});
