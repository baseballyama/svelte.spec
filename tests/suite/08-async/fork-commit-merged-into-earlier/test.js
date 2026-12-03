import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.commit', 'async.fork.commit-promise', 'async.batch.merge'],
	description: 'A committed fork that writes a source written by an earlier pending batch is merged into that batch: even though its own work has settled, the DOM is not updated when commit() returns, and its changes appear with those of the earlier batch once that batch has no pending work (client only: fork is unavailable on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [update, fork, f5, commit, f1, g1] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');

		update.click();
		await tick();
		fork.click();
		await tick();
		f5.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '0 0 f0 g0');

		commit.click();
		assert.deepEqual(logs.splice(0), ['returned 0 0 f0 g0']);
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '0 0 f0 g0');

		f1.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '0 0 f0 g0');

		g1.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '5 1 f5 g1');
		assert.deepEqual(logs, ['committed 5 1 f5 g1']);
	}
});
