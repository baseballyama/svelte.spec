import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.discard-outcome', 'async.abort.rerun', 'async.batch.supersede'],
	description: 'When a later batch aborts the run of an earlier pending batch by evaluating the expression again, the earlier batch waits for the run that replaced it: it is not committed when the aborted run fulfills, and both changes are committed together (client only: updates do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		await tick();
		const [increment, f1, f2] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');

		increment.click();
		flushSync();
		increment.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['abort 0', 'abort 1']);

		f1.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '0 0');

		f2.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '2 2');
	}
});
