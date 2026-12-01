import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.self-write'],
	description: 'A write made by a beforeUpdate or afterUpdate callback does not run the same callbacks again; a write in afterUpdate runs beforeUpdate once more and updates the DOM',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [['before', 'a', undefined], ['after', 'a', undefined], ['before', 'a', 'a']]);
		assert.equal(target.querySelector('p').textContent, 'a a a');
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['before', 'b', 'a'], ['after', 'b', 'a'], ['before', 'b', 'b']]);
		assert.equal(target.querySelector('p').textContent, 'b b b');
	}
});
