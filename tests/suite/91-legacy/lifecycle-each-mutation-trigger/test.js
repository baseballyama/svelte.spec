import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.triggers'],
	description: 'Mutating an each item (which invalidates the legacy state of the collection) runs afterUpdate; assigning a variable that is not legacy state does not',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [item, plain] = target.querySelectorAll('button');
		item.click();
		flushSync();
		plain.click();
		flushSync();
		assert.deepEqual(logs, [['after', 0], ['after', 1]]);
	}
});
