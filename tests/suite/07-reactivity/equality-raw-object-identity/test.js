import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.equality.object-identity'],
	description: 'A $state.raw object written again after a mutation is not a change; a new object with the same contents is',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [same, copy] = target.querySelectorAll('button');
		same.click();
		flushSync();
		assert.deepEqual(logs, ['effect 1']);
		copy.click();
		flushSync();
		assert.deepEqual(logs, ['effect 1', 'effect 2']);
	}
});
