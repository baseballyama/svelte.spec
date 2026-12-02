import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.immutable.equality'],
	description: 'In an immutable component, an implicitly declared reactive binding uses strict equality too: setting it to the same object does not invalidate it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [same, fresh] = target.querySelectorAll('button');
		same.click();
		flushSync();
		assert.deepEqual(logs, [['view', 1]]);
		fresh.click();
		flushSync();
		assert.deepEqual(logs, [['view', 1], ['view', 3]]);
	}
});
