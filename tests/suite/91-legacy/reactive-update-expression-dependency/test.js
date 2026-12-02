import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dependencies'],
	description: 'The operand of an update expression in a reactive statement is a dependency of the statement that reads it, and the target of an update expression is a dependency too',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [['runs', 1]]);
		const [go, set] = target.querySelectorAll('button');
		go.click();
		flushSync();
		assert.deepEqual(logs, [['runs', 1], ['runs', 2]]);
		set.click();
		flushSync();
		assert.deepEqual(logs, [['runs', 1], ['runs', 2], ['runs', 101]]);
	}
});
