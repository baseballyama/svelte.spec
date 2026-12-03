import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.equality.object-identity', 'reactivity.inv.no-spurious-reruns'],
	description: 'Writing the same object reference is not a change even if the object was mutated; a new reference is a change',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [same, fresh] = target.querySelectorAll('button');
		same.click();
		flushSync();
		assert.deepEqual(logs, ['value 1']);
		fresh.click();
		flushSync();
		assert.deepEqual(logs, ['value 1', 'value 2']);
	}
});
