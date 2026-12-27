import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.self-write'],
	description: 'When a write of an afterUpdate callback makes a reactive statement change another update signal, the callbacks run again in the same flush (until the statement changes nothing)',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['after 0 0 0', 'after 0 1 2', 'after 0 2 4']);
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['after 1 1 2', 'after 1 2 4']);
		assert.equal(target.querySelector('p').textContent, '1 2 4');
	}
});
