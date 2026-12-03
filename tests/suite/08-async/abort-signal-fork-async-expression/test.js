import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.fork-speculative', 'async.abort.fork-discard', 'async.abort.fork-commit', 'async.fork.commit'],
	description: 'For an async expression whose new run is started in a fork (preloading): the run in the fork does not abort the signal of the current run; discarding the fork aborts the signal of the run made in the fork; committing a fork whose run has settled aborts the signal of the run it replaces and shows its value (client only: forks do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [fork, commit, discard, resolve] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		assert.htmlEqual(p.innerHTML, '0');
		assert.deepEqual(logs.splice(0), ['started 0']);

		fork.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '0');
		assert.deepEqual(logs.splice(0), ['started 1']);

		discard.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '0');
		assert.deepEqual(logs.splice(0), ['aborted 1']);

		fork.click();
		await tick();
		assert.deepEqual(logs.splice(0), ['started 1']);

		resolve.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '0');
		assert.deepEqual(logs.splice(0), []);

		commit.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '1');
		assert.deepEqual(logs.splice(0), ['aborted 0']);
	}
});
