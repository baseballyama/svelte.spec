import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.destroy', 'async.abort.effect'],
	description: 'The signal of an effect that has no dependencies is aborted when the effect is destroyed with its component',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		assert.deepEqual(logs, []);
		button.click();
		flushSync();
		assert.deepEqual(logs, ['abort']);
	}
});
