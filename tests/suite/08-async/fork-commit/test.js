import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.speculative', 'async.fork.reverted', 'async.fork.commit', 'async.fork.commit-promise'],
	description: 'fork(fn) evaluates the effect of the state changes made by fn, starting their async work, without applying them; commit() applies them and its promise resolves once the work is done (client only: fork is unavailable on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [fork, shift, commit] = target.querySelectorAll('button');
		const p = () => target.querySelector('p')?.innerHTML;
		assert.deepEqual(logs.splice(0), ['load 0']);

		fork.click();
		await tick();
		assert.deepEqual(logs.splice(0), ['load 1', 'after fork 0']);
		assert.equal(p(), '0 0');

		shift.click();
		await tick();
		assert.equal(p(), '0 0');

		commit.click();
		await tick();
		assert.equal(p(), '1 1');
		assert.deepEqual(logs.splice(0), ['committed']);
	}
});
