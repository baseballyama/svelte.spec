import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.effect', 'async.abort.rerun'],
	description: 'Within one evaluation of a reaction getAbortSignal() returns the same signal; a new evaluation gets a new signal (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.deepEqual(logs, ['same true new true aborted false', 'same true new true aborted false']);
	}
});
