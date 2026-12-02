import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.speculative', 'async.fork.discard', 'async.fork.commit'],
	description: 'Discarding a fork and creating another that makes the same change runs no effect; the effect runs once when the second fork is committed (client only: fork is unavailable on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		assert.deepEqual(logs, [0]);
		const [fork, commit] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');

		fork.click();
		await tick();
		fork.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '0');
		assert.deepEqual(logs, [0]);

		commit.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '1');
		assert.deepEqual(logs, [0, 1]);
	}
});
