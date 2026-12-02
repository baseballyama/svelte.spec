import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.with.update', 'inspect.with.callback-evaluation'],
	description: 'State read by the callback is not tracked: changing it does not call the callback (ported from runtime-runes/inspect-with-untracked; no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('button');
		assert.deepEqual(logs, [['init', 0]]);
		b.click();
		flushSync();
		assert.deepEqual(logs, [['init', 0]]);
		a.click();
		flushSync();
		assert.deepEqual(logs, [['init', 0], ['update', 1]]);
	}
});
