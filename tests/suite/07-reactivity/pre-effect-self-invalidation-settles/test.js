import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation'],
	description: 'A $effect.pre that writes a source it reads runs again in the same flush until it stops changing it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['pre 0', 'pre 1', 'pre 2', 'pre 3']);
		assert.htmlEqual(target.querySelector('p').innerHTML, '3');
	}
});
