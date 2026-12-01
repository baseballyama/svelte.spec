import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.equality'],
	description: 'Assigning the same object to a variable invalidates it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [same] = target.querySelectorAll('button');
		same.click();
		flushSync();
		assert.deepEqual(logs, [['obj', 1], ['obj', 1]]);
	}
});
