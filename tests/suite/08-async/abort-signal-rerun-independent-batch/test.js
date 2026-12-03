import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.rerun', 'async.batch.independent'],
	description: 'A run of a later batch that writes no source written by an earlier pending batch does not abort the run of the same expression in the earlier batch; that run is aborted when the earlier batch evaluates the expression again after the later batch is committed, together with the committed run (client only: updates do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		await tick();
		const [first, second, f01, f11] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		assert.deepEqual(logs.splice(0), ['start f(0,0)']);

		first.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['abort f(0,0)', 'start f(1,0)']);

		second.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['start f(0,1)']);

		f01.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '0 1 f(0,1)');
		assert.deepEqual(logs.splice(0).sort(), ['abort f(0,1)', 'abort f(1,0)', 'start f(1,1)']);

		f11.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '1 1 f(1,1)');
		assert.deepEqual(logs, []);
	}
});
