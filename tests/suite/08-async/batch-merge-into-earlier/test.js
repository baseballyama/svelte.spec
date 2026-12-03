import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.merge', 'async.batch.wait', 'async.batch.effects'],
	description: 'A batch without async work of its own that writes a source written by an earlier pending batch is not committed before that batch: its changes and effects wait for the earlier batch and are applied together with it (client only: updates do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		await tick();
		const [first, second, resolve] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		assert.deepEqual(logs.splice(0), ['x 0']);

		first.click();
		await tick();
		second.click();
		flushSync();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '0 0 0');
		assert.deepEqual(logs, []);

		resolve.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '2 1 1');
		assert.deepEqual(logs, ['x 2']);
	}
});
