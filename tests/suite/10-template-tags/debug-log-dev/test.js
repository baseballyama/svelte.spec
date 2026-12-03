import { defineTest } from '#harness';

export default defineTest({
	spec: ['debug.log', 'debug.rerun'],
	description: 'In development mode a debug tag logs a snapshot of its argument once and again after each deep change (ported from runtime-runes/debug-tag-object)',
	kind: 'runtime',
	compileOptions: { dev: true },

	test({ target, assert, logs, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.deepEqual(logs, [{ count: { current: 0 } }, { count: { current: 1 } }, { count: { current: 2 } }]);
	}
});
