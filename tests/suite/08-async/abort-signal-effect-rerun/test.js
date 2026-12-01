import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.rerun', 'async.abort.effect'],
	description: 'getAbortSignal() also works in effects and synchronous deriveds: the signal is aborted when the reaction re-runs (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		await tick();
		const [button] = target.querySelectorAll('button');

		button.click();
		flushSync();
		assert.deepEqual(logs.sort(), ['aborted 0', 'derived aborted 0']);
		assert.htmlEqual(button.innerHTML, '2');
	}
});
